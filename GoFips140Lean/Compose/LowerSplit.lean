/-
  Compose/LowerSplit.lean — a long function's translation, one piece at a
  time.

  A whole function `<prefix>Fn` of more than `FN_DECIDE_MAX_STMTS`
  statements is built by `lowerFnOrEmpty` (Go/Lower.lean), and only a
  `#guard` checks that `lowerFn` accepts it: reducing its translation in the
  kernel costs too much at once (NOTES, and `FN_DECIDE_MAX_STMTS` in
  tools/normalize-go.py). Two things make it costly. The parsed body is a
  left-nested chain of `Surface.seq`, so reaching each statement descends
  the whole chain; and the scope grows by one local per declaration, so a
  name is looked up in a list as long as the body so far. This file splits
  both, so that each piece of the translation is a small kernel check of
  its own and the pieces are joined by theorems.

  * `seq_split`, a tactic: the parsed body equals the parses of its pieces
    put end to end. The proof it builds has one step per statement, and
    every step names the parsed body's own subterms, so the kernel checks it
    without reducing the chain. The equation is propositional (the appends
    reassociate), not definitional.
  * `fstmts_chain`: translating `A ++ B` in a scope is translating `A`, then
    `B` in the scope `A` leaves.
  * `lowerFn_of`: a function with no results, whose parameters translate to
    `ps` and `pts` and whose body translates to `b` from the empty scope,
    translates to `{ params := ps, body := promoteArrays b }`, given the
    checks `lowerFnCore` makes on the whole body.

  Nothing here names a curve.
-/
import Lean
import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.StmtBuilders

namespace Go.Compose

open Go.Surface

/-! ## The parsed body in pieces -/

/-- The sequencing rule's target, with a list on the left that is itself a
    list followed by more: the first list can be taken out. -/
theorem seq_append_left (X Y : List SStmt) {β : Type} [ToStmts β] (z : β) :
    seq (X ++ Y) z = X ++ seq Y z := by
  show (X ++ Y) ++ ToStmts.toStmts z = X ++ (Y ++ ToStmts.toStmts z)
  exact List.append_assoc _ _ _

open Lean Meta Elab Tactic

/-- The prefixes of a left-nested `seq` chain: element `i` is the chain of
    the first `i + 1` statements (element 0 is the first statement itself). -/
private partial def seqPrefixes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``Go.Surface.seq 6 then
    seqPrefixes (e.getArg! 4) (acc.push e)
  else (acc.push e).reverse

/-- The proof of `P_b = X ++ Y` for the statements `a..b` of the chain `ps`
    (with `X = ps[a-1]`, `a ≥ 1`), and `Y`: one `congrArg` and one
    `seq_append_left` per statement. `app` builds `x ++ y`. -/
private def segmentProof (ps : Array Expr) (app : Expr → Expr → Expr) (a b : Nat) :
    MetaM (Expr × Expr) := do
  let L := mkApp (mkConst ``List [0]) (mkConst ``Go.Surface.SStmt)
  let X := ps[a - 1]!
  let pa := ps[a]!
  let la := pa.getArg! 5
  unless (← isDefEq (pa.getArg! 1) L) do
    throwError "seq_split: a piece starts with a statement that is not a statement list"
  -- `P_a = X ++ l_a` holds by unfolding `seq` once.
  let mut Y := la
  let mut pf := mkApp2 (mkConst ``id [0]) (← mkEq pa (app X la)) (← mkEqRefl (app X la))
  for i in [a + 1 : b + 1] do
    let pi := ps[i]!
    let β := pi.getArg! 1
    let ib := pi.getArg! 3
    let li := pi.getArg! 5
    let ia := pi.getArg! 2
    let f := Expr.lam `t L (mkAppN (mkConst ``Go.Surface.seq) #[L, β, ia, ib, .bvar 0, li]) .default
    let step := mkAppN (mkConst ``congrArg [1, 1]) #[L, L, ps[i - 1]!, app X Y, f, pf]
    let sal := mkAppN (mkConst ``seq_append_left) #[X, Y, β, ib, li]
    let Y' := mkAppN (mkConst ``Go.Surface.seq) #[L, β, ia, ib, Y, li]
    let mid := mkAppN (mkConst ``Go.Surface.seq) #[L, β, ia, ib, app X Y, li]
    pf := mkAppN (mkConst ``Eq.trans [1]) #[L, pi, mid, app X Y', step, sal]
    Y := Y'
  return (pf, Y)

/-- `seq_split [n₀, n₁, …]` proves `c = s₀ ++ s₁ ++ …` where `c` is a
    definition whose value is a left-nested `Surface.seq` chain and each `sᵢ`
    is the chain of the next `nᵢ` statements (a definition reducing to it,
    such as a `fromExternal` parse of those statements). The proof is built
    from the chain's own subterms and assigned without elaboration-time
    checking; the kernel checks it when the theorem is added. -/
elab "seq_split " "[" ns:num,* "]" : tactic => do
  let ns : List Nat := ns.getElems.toList.map (·.getNat)
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | throwError "seq_split: the goal is not an equation"
  let .const c _ := lhs | throwError "seq_split: the left side is not a constant"
  let some v := (← getConstInfo c).value? | throwError "seq_split: no value"
  let ps := seqPrefixes v
  unless ns.foldl (· + ·) 0 == ps.size do
    throwError "seq_split: the pieces have {ns.foldl (· + ·) 0} statements, the chain {ps.size}"
  let appF ← Term.TermElabM.run' do
    let f ← Term.elabTerm (← `(fun (x y : List Go.Surface.SStmt) => x ++ y)) none
    instantiateMVars f
  let app := fun x y => appF.beta #[x, y]
  let n0 := ns[0]!
  -- `P_{n₀-1} = P_{n₀-1}`, then one segment at a time.
  let mut pf ← mkEqRefl ps[n0 - 1]!
  let mut S := ps[n0 - 1]!
  let mut e := n0
  for n in ns.drop 1 do
    let (fpf, Y) ← segmentProof ps app e (e + n - 1)
    let L := mkApp (mkConst ``List [0]) (mkConst ``Go.Surface.SStmt)
    let f := Expr.lam `t L (app (.bvar 0) Y) .default
    let step := mkAppN (mkConst ``congrArg [1, 1]) #[L, L, ps[e - 1]!, S, f, pf]
    pf := mkAppN (mkConst ``Eq.trans [1]) #[L, ps[e + n - 1]!, app ps[e - 1]! Y, app S Y, fpf, step]
    S := app S Y
    e := e + n
  g.assign pf
  replaceMainGoal []

/-! ## The translation in pieces -/

/-- Translating `A ++ B` from scope `sc` is translating `A` from `sc`, then
    `B` from the scope `A` leaves. -/
theorem fstmts_chain (tt : TypeTable) (st : SigTable) (rt : Option GoType) :
    ∀ (A : List SStmt) {B : List SStmt} {sc sc1 sc2 : Lower.Scope} {ga gb : List GoStmt},
      Lower.fstmts tt st rt sc A = .ok (ga, sc1) →
      Lower.fstmts tt st rt sc1 B = .ok (gb, sc2) →
      Lower.fstmts tt st rt sc (A ++ B) = .ok (ga ++ gb, sc2)
  | [], B, sc, sc1, sc2, ga, gb, h1, h2 => by
    rw [Lower.fstmts] at h1
    cases h1
    simpa using h2
  | s :: ss, B, sc, sc1, sc2, ga, gb, h1, h2 => by
    cases s with
    | constDecl x e =>
      rw [List.cons_append, Lower.fstmts]
      rw [Lower.fstmts] at h1
      cases hc : Lower.constStep tt sc x e with
      | error r => rw [hc] at h1; cases h1
      | ok sc' =>
        rw [hc] at h1
        exact fstmts_chain tt st rt ss h1 h2
    | typedConst x t e =>
      rw [List.cons_append, Lower.fstmts]
      rw [Lower.fstmts] at h1
      cases hc : Lower.typedConstStep tt sc x t e with
      | error r => rw [hc] at h1; cases h1
      | ok sc' =>
        rw [hc] at h1
        exact fstmts_chain tt st rt ss h1 h2
    | _ =>
      rw [List.cons_append, Lower.fstmts]
      rw [Lower.fstmts] at h1
      all_goals first
        | (try simp only [bind, Except.bind] at h1 ⊢
           split at h1
           · cases h1
           · split at h1
             · cases h1
             · rename_i r hr
               obtain ⟨rest, sc2'⟩ := r
               simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
               obtain ⟨rfl, rfl⟩ := h1
               rw [fstmts_chain tt st rt ss hr h2, List.append_assoc]
               rfl)
        | (intros; contradiction)
termination_by A => A.length

/-- **A function translated from its pieces.** A function without results,
    whose parameters translate to `ps` (evaluated) and `pts` (as the scope
    keeps them), and whose body translates to `b` from the scope holding
    only the parameters, leaving no operand read late, translates to
    `{ params := ps, body := promoteArrays b }` when `lowerFnCore`'s checks
    on the whole body hold (`hd`). -/
theorem lowerFn_of {tt : TypeTable} {st : SigTable} {sig : SSig} {body : List SStmt}
    {ps : List (String × GoType)} {pts : List (String × SType)} {b : List GoStmt}
    {sc' : Lower.Scope}
    (hp : Lower.params tt (Lower.sigParams sig) = .ok (ps, pts))
    (hr : sig.results = []) (hn : sig.namedResults = [])
    (hf : Lower.fstmts tt st none { params := pts, locals := [] } body = .ok (b, sc'))
    (hd : (Lower.distinct (ps.map Prod.fst) && addrShadowFree (ps.map Prod.fst) b) = true)
    (hl : sc'.late = []) :
    lowerFn tt st sig body = .ok { params := ps, body := Lower.promoteArrays b } := by
  unfold lowerFn lowerFnCore
  have hrn : resultNames sig = [] := by simp [resultNames, hn]
  simp only [hp, hr, hn, hrn, bind, Except.bind]
  simp [Lower.namesOk, Lower.distinct, Lower.resultDecls, Lower.declaredResults, Lower.resultNamesOf,
    List.mapM, List.mapM.loop, pure, Except.pure]
  simp only [hf]
  simp only [Bool.and_eq_true] at hd
  simp [hd.1, hd.2, hl]

/-- `lowerFnOrEmpty` is the translation, when `lowerFn` succeeds. Stated for
    any arguments, so that no concrete body meets the elaborator's `match`
    reduction, which would reduce the translation itself. -/
theorem lowerFnOrEmpty_of {tt : TypeTable} {st : SigTable} {sig : SSig}
    {body : List SStmt} {f : GoFunc} (h : lowerFn tt st sig body = .ok f) :
    lowerFnOrEmpty tt st sig body = f := by
  unfold lowerFnOrEmpty
  rw [h]

/-- A function's body, as an ordinary definition.

    WHY NOT `F.body`. `GoFunc.body` is a structure projection, which the
    kernel unfolds before any ordinary definition. A definition
    `B := F.body` of a function `F` built by `lowerFnOrEmpty` is then
    compared with `F.body` by reducing the projection, which reduces `F`,
    that is, the whole translation (measured: past 3.5 GB in 7 s for
    `p521Mul`). With `B := bodyOf F` the kernel unfolds `B` first, the
    definition of greater height, and the two sides meet at once. -/
def bodyOf (F : GoFunc) : List GoStmt := F.body

end Go.Compose
