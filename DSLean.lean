/-
  TWISTED / PWND², the DSLean library.

  This library is the core of DSLean (Rowney, Ahuja, Avigad, Welleck,
  "DSLean: A Framework for Type-Correct Interoperability Between Lean 4
  and External DSLs", FMCAD 2026; https://github.com/taterowney/DSLean),
  vendored from the artifact (doi:10.5281/zenodo.22145618) and carried
  from Lean 4.27.0 to the toolchain of this project. The three solver
  tactics of the paper (gappa, desolve, lean_m2) are not included. The
  original is licensed CC BY 4.0; see `DSLean/LICENSE.md`. Local changes
  are confined to what the toolchain requires and are marked `-- TWISTED`.

  The `external` command declares equivalences between an external syntax
  and Lean terms; `fromExternal` parses and elaborates external text into
  a type-correct term, and `toExternal` prints a term in the external
  syntax by matching the equivalences up to definitional equality.

  The library is used by the import of expression tables and formulas
  from the Haskell bridge; see `DSLean/Examples.lean` for the usage.
-/
import DSLean.Command
