import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecFiatSrc
import GoFips140Lean.Phase1.P256MulRef
import GoFips140Lean.Arith.Curves

/-! # Measuring evaluation of fiat's `p256Mul`

Runs the evaluator on fiat's `p256Mul` (p256_fiat64.go lines 88-374), which
calls `p256CmovznzU64` with a pointer to its own locals, and compares the
result with Montgomery multiplication on concrete inputs and with the
generated shallow reference `p256MulRef` on symbolic inputs. The timings and
the decision they support are recorded in NOTES.md.

## How the symbolic theorem is checked

`p256Mul_eval` is a definitional equality: the evaluator, run on two
arbitrary limb vectors, reduces to the reference. It is added by
`kernel_rfl` (Go/KernelRfl.lean), which elaborates the statement, builds
the proof `fun a b => Eq.refl lhs` and hands it to the kernel. The kernel
alone checks that `lhs` and the right-hand side are definitionally equal;
nothing is
assumed and no native code runs. The elaborator's own `rfl`, which tries the
same definitional equality with its unifier before the kernel sees it, does
not finish: on the first 14 statements of the body it passed 8 GB in 34 s
and was stopped (NOTES.md).

## What is independent of what

Both sides of `p256Mul_eval` come from tools/shallow-go.py: the lowered
bodies below (`--lower`) and the reference `p256MulRef` (`--emit`), each
translated from `p256MulSrc`. A mistake in the script's reading of the Go
source could therefore appear on both sides and cancel. The checks that do
not share that dependence are `p256Mul_concrete`, against piece 4's
`montMul`, and the known answers from Go itself that come with the Element
methods. -/

open Go Go.Arith Go.Phase1.NistecFiat.Ref

namespace Tests.MeasureP256Mul

/-! ## Test scaffolding: the two bodies, lowered

  TEST SCAFFOLDING, to be replaced by the bodies the lowering from the
  surface tree produces once it covers pointers, arrays, calls and
  `math/bits`. Until then these are the output of `tools/shallow-go.py
  --lower`, which translates `p256CmovznzU64Src` and `p256MulSrc` from
  GoFips140Lean/Phase1/NistecFiatSrc.lean statement by statement, refusing
  any form it does not know. `arg1[k]` is a load through the pointer `arg1`,
  `out1[k] = x` a store through `out1`, and `p256Uint1(e)` is lowered as
  `uint64(e)`, the conversion to its underlying type. -/

-- BEGIN output of tools/shallow-go.py --lower
/-- `p256CmovznzU64`'s body, lowered by `tools/shallow-go.py --lower`. -/
def p256CmovznzU64Body : List GoStmt :=
  [ .define "x1" (.bin .mul (.conv .uint64 (.var "arg1")) (.lit 0xffffffffffffffff))
  , .define "x2" (.bin .or (.bin .and (.var "x1") (.var "arg3")) (.bin .and (.bnot (.var "x1")) (.var "arg2")))
  , .store (.deref (.var "out1")) (.var "x2") ]

set_option maxRecDepth 100000 in
/-- `p256Mul`'s body, lowered by `tools/shallow-go.py --lower`. -/
def p256MulBody : List GoStmt :=
  [ .define "x1" (.load (.idx (.deref (.var "arg1")) (.lit 1)))
  , .define "x2" (.load (.idx (.deref (.var "arg1")) (.lit 2)))
  , .define "x3" (.load (.idx (.deref (.var "arg1")) (.lit 3)))
  , .define "x4" (.load (.idx (.deref (.var "arg1")) (.lit 0)))
  , .varDecl "x5" .uint64
  , .varDecl "x6" .uint64
  , .tuple [some (.var "x6"), some (.var "x5")] .mul64 [(.var "x4"), (.load (.idx (.deref (.var "arg2")) (.lit 3)))]
  , .varDecl "x7" .uint64
  , .varDecl "x8" .uint64
  , .tuple [some (.var "x8"), some (.var "x7")] .mul64 [(.var "x4"), (.load (.idx (.deref (.var "arg2")) (.lit 2)))]
  , .varDecl "x9" .uint64
  , .varDecl "x10" .uint64
  , .tuple [some (.var "x10"), some (.var "x9")] .mul64 [(.var "x4"), (.load (.idx (.deref (.var "arg2")) (.lit 1)))]
  , .varDecl "x11" .uint64
  , .varDecl "x12" .uint64
  , .tuple [some (.var "x12"), some (.var "x11")] .mul64 [(.var "x4"), (.load (.idx (.deref (.var "arg2")) (.lit 0)))]
  , .varDecl "x13" .uint64
  , .varDecl "x14" .uint64
  , .tuple [some (.var "x13"), some (.var "x14")] .add64 [(.var "x12"), (.var "x9"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x15" .uint64
  , .varDecl "x16" .uint64
  , .tuple [some (.var "x15"), some (.var "x16")] .add64 [(.var "x10"), (.var "x7"), (.conv .uint64 (.conv .uint64 (.var "x14")))]
  , .varDecl "x17" .uint64
  , .varDecl "x18" .uint64
  , .tuple [some (.var "x17"), some (.var "x18")] .add64 [(.var "x8"), (.var "x5"), (.conv .uint64 (.conv .uint64 (.var "x16")))]
  , .define "x19" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x18"))) (.var "x6"))
  , .varDecl "x20" .uint64
  , .varDecl "x21" .uint64
  , .tuple [some (.var "x21"), some (.var "x20")] .mul64 [(.var "x11"), (.lit 0xffffffff00000001)]
  , .varDecl "x22" .uint64
  , .varDecl "x23" .uint64
  , .tuple [some (.var "x23"), some (.var "x22")] .mul64 [(.var "x11"), (.lit 0xffffffff)]
  , .varDecl "x24" .uint64
  , .varDecl "x25" .uint64
  , .tuple [some (.var "x25"), some (.var "x24")] .mul64 [(.var "x11"), (.lit 0xffffffffffffffff)]
  , .varDecl "x26" .uint64
  , .varDecl "x27" .uint64
  , .tuple [some (.var "x26"), some (.var "x27")] .add64 [(.var "x25"), (.var "x22"), (.conv .uint64 (.lit 0x0))]
  , .define "x28" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x27"))) (.var "x23"))
  , .varDecl "x30" .uint64
  , .tuple [none, some (.var "x30")] .add64 [(.var "x11"), (.var "x24"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x31" .uint64
  , .varDecl "x32" .uint64
  , .tuple [some (.var "x31"), some (.var "x32")] .add64 [(.var "x13"), (.var "x26"), (.conv .uint64 (.conv .uint64 (.var "x30")))]
  , .varDecl "x33" .uint64
  , .varDecl "x34" .uint64
  , .tuple [some (.var "x33"), some (.var "x34")] .add64 [(.var "x15"), (.var "x28"), (.conv .uint64 (.conv .uint64 (.var "x32")))]
  , .varDecl "x35" .uint64
  , .varDecl "x36" .uint64
  , .tuple [some (.var "x35"), some (.var "x36")] .add64 [(.var "x17"), (.var "x20"), (.conv .uint64 (.conv .uint64 (.var "x34")))]
  , .varDecl "x37" .uint64
  , .varDecl "x38" .uint64
  , .tuple [some (.var "x37"), some (.var "x38")] .add64 [(.var "x19"), (.var "x21"), (.conv .uint64 (.conv .uint64 (.var "x36")))]
  , .varDecl "x39" .uint64
  , .varDecl "x40" .uint64
  , .tuple [some (.var "x40"), some (.var "x39")] .mul64 [(.var "x1"), (.load (.idx (.deref (.var "arg2")) (.lit 3)))]
  , .varDecl "x41" .uint64
  , .varDecl "x42" .uint64
  , .tuple [some (.var "x42"), some (.var "x41")] .mul64 [(.var "x1"), (.load (.idx (.deref (.var "arg2")) (.lit 2)))]
  , .varDecl "x43" .uint64
  , .varDecl "x44" .uint64
  , .tuple [some (.var "x44"), some (.var "x43")] .mul64 [(.var "x1"), (.load (.idx (.deref (.var "arg2")) (.lit 1)))]
  , .varDecl "x45" .uint64
  , .varDecl "x46" .uint64
  , .tuple [some (.var "x46"), some (.var "x45")] .mul64 [(.var "x1"), (.load (.idx (.deref (.var "arg2")) (.lit 0)))]
  , .varDecl "x47" .uint64
  , .varDecl "x48" .uint64
  , .tuple [some (.var "x47"), some (.var "x48")] .add64 [(.var "x46"), (.var "x43"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x49" .uint64
  , .varDecl "x50" .uint64
  , .tuple [some (.var "x49"), some (.var "x50")] .add64 [(.var "x44"), (.var "x41"), (.conv .uint64 (.conv .uint64 (.var "x48")))]
  , .varDecl "x51" .uint64
  , .varDecl "x52" .uint64
  , .tuple [some (.var "x51"), some (.var "x52")] .add64 [(.var "x42"), (.var "x39"), (.conv .uint64 (.conv .uint64 (.var "x50")))]
  , .define "x53" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x52"))) (.var "x40"))
  , .varDecl "x54" .uint64
  , .varDecl "x55" .uint64
  , .tuple [some (.var "x54"), some (.var "x55")] .add64 [(.var "x31"), (.var "x45"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x56" .uint64
  , .varDecl "x57" .uint64
  , .tuple [some (.var "x56"), some (.var "x57")] .add64 [(.var "x33"), (.var "x47"), (.conv .uint64 (.conv .uint64 (.var "x55")))]
  , .varDecl "x58" .uint64
  , .varDecl "x59" .uint64
  , .tuple [some (.var "x58"), some (.var "x59")] .add64 [(.var "x35"), (.var "x49"), (.conv .uint64 (.conv .uint64 (.var "x57")))]
  , .varDecl "x60" .uint64
  , .varDecl "x61" .uint64
  , .tuple [some (.var "x60"), some (.var "x61")] .add64 [(.var "x37"), (.var "x51"), (.conv .uint64 (.conv .uint64 (.var "x59")))]
  , .varDecl "x62" .uint64
  , .varDecl "x63" .uint64
  , .tuple [some (.var "x62"), some (.var "x63")] .add64 [(.conv .uint64 (.conv .uint64 (.var "x38"))), (.var "x53"), (.conv .uint64 (.conv .uint64 (.var "x61")))]
  , .varDecl "x64" .uint64
  , .varDecl "x65" .uint64
  , .tuple [some (.var "x65"), some (.var "x64")] .mul64 [(.var "x54"), (.lit 0xffffffff00000001)]
  , .varDecl "x66" .uint64
  , .varDecl "x67" .uint64
  , .tuple [some (.var "x67"), some (.var "x66")] .mul64 [(.var "x54"), (.lit 0xffffffff)]
  , .varDecl "x68" .uint64
  , .varDecl "x69" .uint64
  , .tuple [some (.var "x69"), some (.var "x68")] .mul64 [(.var "x54"), (.lit 0xffffffffffffffff)]
  , .varDecl "x70" .uint64
  , .varDecl "x71" .uint64
  , .tuple [some (.var "x70"), some (.var "x71")] .add64 [(.var "x69"), (.var "x66"), (.conv .uint64 (.lit 0x0))]
  , .define "x72" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x71"))) (.var "x67"))
  , .varDecl "x74" .uint64
  , .tuple [none, some (.var "x74")] .add64 [(.var "x54"), (.var "x68"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x75" .uint64
  , .varDecl "x76" .uint64
  , .tuple [some (.var "x75"), some (.var "x76")] .add64 [(.var "x56"), (.var "x70"), (.conv .uint64 (.conv .uint64 (.var "x74")))]
  , .varDecl "x77" .uint64
  , .varDecl "x78" .uint64
  , .tuple [some (.var "x77"), some (.var "x78")] .add64 [(.var "x58"), (.var "x72"), (.conv .uint64 (.conv .uint64 (.var "x76")))]
  , .varDecl "x79" .uint64
  , .varDecl "x80" .uint64
  , .tuple [some (.var "x79"), some (.var "x80")] .add64 [(.var "x60"), (.var "x64"), (.conv .uint64 (.conv .uint64 (.var "x78")))]
  , .varDecl "x81" .uint64
  , .varDecl "x82" .uint64
  , .tuple [some (.var "x81"), some (.var "x82")] .add64 [(.var "x62"), (.var "x65"), (.conv .uint64 (.conv .uint64 (.var "x80")))]
  , .define "x83" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x82"))) (.conv .uint64 (.conv .uint64 (.var "x63"))))
  , .varDecl "x84" .uint64
  , .varDecl "x85" .uint64
  , .tuple [some (.var "x85"), some (.var "x84")] .mul64 [(.var "x2"), (.load (.idx (.deref (.var "arg2")) (.lit 3)))]
  , .varDecl "x86" .uint64
  , .varDecl "x87" .uint64
  , .tuple [some (.var "x87"), some (.var "x86")] .mul64 [(.var "x2"), (.load (.idx (.deref (.var "arg2")) (.lit 2)))]
  , .varDecl "x88" .uint64
  , .varDecl "x89" .uint64
  , .tuple [some (.var "x89"), some (.var "x88")] .mul64 [(.var "x2"), (.load (.idx (.deref (.var "arg2")) (.lit 1)))]
  , .varDecl "x90" .uint64
  , .varDecl "x91" .uint64
  , .tuple [some (.var "x91"), some (.var "x90")] .mul64 [(.var "x2"), (.load (.idx (.deref (.var "arg2")) (.lit 0)))]
  , .varDecl "x92" .uint64
  , .varDecl "x93" .uint64
  , .tuple [some (.var "x92"), some (.var "x93")] .add64 [(.var "x91"), (.var "x88"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x94" .uint64
  , .varDecl "x95" .uint64
  , .tuple [some (.var "x94"), some (.var "x95")] .add64 [(.var "x89"), (.var "x86"), (.conv .uint64 (.conv .uint64 (.var "x93")))]
  , .varDecl "x96" .uint64
  , .varDecl "x97" .uint64
  , .tuple [some (.var "x96"), some (.var "x97")] .add64 [(.var "x87"), (.var "x84"), (.conv .uint64 (.conv .uint64 (.var "x95")))]
  , .define "x98" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x97"))) (.var "x85"))
  , .varDecl "x99" .uint64
  , .varDecl "x100" .uint64
  , .tuple [some (.var "x99"), some (.var "x100")] .add64 [(.var "x75"), (.var "x90"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x101" .uint64
  , .varDecl "x102" .uint64
  , .tuple [some (.var "x101"), some (.var "x102")] .add64 [(.var "x77"), (.var "x92"), (.conv .uint64 (.conv .uint64 (.var "x100")))]
  , .varDecl "x103" .uint64
  , .varDecl "x104" .uint64
  , .tuple [some (.var "x103"), some (.var "x104")] .add64 [(.var "x79"), (.var "x94"), (.conv .uint64 (.conv .uint64 (.var "x102")))]
  , .varDecl "x105" .uint64
  , .varDecl "x106" .uint64
  , .tuple [some (.var "x105"), some (.var "x106")] .add64 [(.var "x81"), (.var "x96"), (.conv .uint64 (.conv .uint64 (.var "x104")))]
  , .varDecl "x107" .uint64
  , .varDecl "x108" .uint64
  , .tuple [some (.var "x107"), some (.var "x108")] .add64 [(.var "x83"), (.var "x98"), (.conv .uint64 (.conv .uint64 (.var "x106")))]
  , .varDecl "x109" .uint64
  , .varDecl "x110" .uint64
  , .tuple [some (.var "x110"), some (.var "x109")] .mul64 [(.var "x99"), (.lit 0xffffffff00000001)]
  , .varDecl "x111" .uint64
  , .varDecl "x112" .uint64
  , .tuple [some (.var "x112"), some (.var "x111")] .mul64 [(.var "x99"), (.lit 0xffffffff)]
  , .varDecl "x113" .uint64
  , .varDecl "x114" .uint64
  , .tuple [some (.var "x114"), some (.var "x113")] .mul64 [(.var "x99"), (.lit 0xffffffffffffffff)]
  , .varDecl "x115" .uint64
  , .varDecl "x116" .uint64
  , .tuple [some (.var "x115"), some (.var "x116")] .add64 [(.var "x114"), (.var "x111"), (.conv .uint64 (.lit 0x0))]
  , .define "x117" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x116"))) (.var "x112"))
  , .varDecl "x119" .uint64
  , .tuple [none, some (.var "x119")] .add64 [(.var "x99"), (.var "x113"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x120" .uint64
  , .varDecl "x121" .uint64
  , .tuple [some (.var "x120"), some (.var "x121")] .add64 [(.var "x101"), (.var "x115"), (.conv .uint64 (.conv .uint64 (.var "x119")))]
  , .varDecl "x122" .uint64
  , .varDecl "x123" .uint64
  , .tuple [some (.var "x122"), some (.var "x123")] .add64 [(.var "x103"), (.var "x117"), (.conv .uint64 (.conv .uint64 (.var "x121")))]
  , .varDecl "x124" .uint64
  , .varDecl "x125" .uint64
  , .tuple [some (.var "x124"), some (.var "x125")] .add64 [(.var "x105"), (.var "x109"), (.conv .uint64 (.conv .uint64 (.var "x123")))]
  , .varDecl "x126" .uint64
  , .varDecl "x127" .uint64
  , .tuple [some (.var "x126"), some (.var "x127")] .add64 [(.var "x107"), (.var "x110"), (.conv .uint64 (.conv .uint64 (.var "x125")))]
  , .define "x128" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x127"))) (.conv .uint64 (.conv .uint64 (.var "x108"))))
  , .varDecl "x129" .uint64
  , .varDecl "x130" .uint64
  , .tuple [some (.var "x130"), some (.var "x129")] .mul64 [(.var "x3"), (.load (.idx (.deref (.var "arg2")) (.lit 3)))]
  , .varDecl "x131" .uint64
  , .varDecl "x132" .uint64
  , .tuple [some (.var "x132"), some (.var "x131")] .mul64 [(.var "x3"), (.load (.idx (.deref (.var "arg2")) (.lit 2)))]
  , .varDecl "x133" .uint64
  , .varDecl "x134" .uint64
  , .tuple [some (.var "x134"), some (.var "x133")] .mul64 [(.var "x3"), (.load (.idx (.deref (.var "arg2")) (.lit 1)))]
  , .varDecl "x135" .uint64
  , .varDecl "x136" .uint64
  , .tuple [some (.var "x136"), some (.var "x135")] .mul64 [(.var "x3"), (.load (.idx (.deref (.var "arg2")) (.lit 0)))]
  , .varDecl "x137" .uint64
  , .varDecl "x138" .uint64
  , .tuple [some (.var "x137"), some (.var "x138")] .add64 [(.var "x136"), (.var "x133"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x139" .uint64
  , .varDecl "x140" .uint64
  , .tuple [some (.var "x139"), some (.var "x140")] .add64 [(.var "x134"), (.var "x131"), (.conv .uint64 (.conv .uint64 (.var "x138")))]
  , .varDecl "x141" .uint64
  , .varDecl "x142" .uint64
  , .tuple [some (.var "x141"), some (.var "x142")] .add64 [(.var "x132"), (.var "x129"), (.conv .uint64 (.conv .uint64 (.var "x140")))]
  , .define "x143" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x142"))) (.var "x130"))
  , .varDecl "x144" .uint64
  , .varDecl "x145" .uint64
  , .tuple [some (.var "x144"), some (.var "x145")] .add64 [(.var "x120"), (.var "x135"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x146" .uint64
  , .varDecl "x147" .uint64
  , .tuple [some (.var "x146"), some (.var "x147")] .add64 [(.var "x122"), (.var "x137"), (.conv .uint64 (.conv .uint64 (.var "x145")))]
  , .varDecl "x148" .uint64
  , .varDecl "x149" .uint64
  , .tuple [some (.var "x148"), some (.var "x149")] .add64 [(.var "x124"), (.var "x139"), (.conv .uint64 (.conv .uint64 (.var "x147")))]
  , .varDecl "x150" .uint64
  , .varDecl "x151" .uint64
  , .tuple [some (.var "x150"), some (.var "x151")] .add64 [(.var "x126"), (.var "x141"), (.conv .uint64 (.conv .uint64 (.var "x149")))]
  , .varDecl "x152" .uint64
  , .varDecl "x153" .uint64
  , .tuple [some (.var "x152"), some (.var "x153")] .add64 [(.var "x128"), (.var "x143"), (.conv .uint64 (.conv .uint64 (.var "x151")))]
  , .varDecl "x154" .uint64
  , .varDecl "x155" .uint64
  , .tuple [some (.var "x155"), some (.var "x154")] .mul64 [(.var "x144"), (.lit 0xffffffff00000001)]
  , .varDecl "x156" .uint64
  , .varDecl "x157" .uint64
  , .tuple [some (.var "x157"), some (.var "x156")] .mul64 [(.var "x144"), (.lit 0xffffffff)]
  , .varDecl "x158" .uint64
  , .varDecl "x159" .uint64
  , .tuple [some (.var "x159"), some (.var "x158")] .mul64 [(.var "x144"), (.lit 0xffffffffffffffff)]
  , .varDecl "x160" .uint64
  , .varDecl "x161" .uint64
  , .tuple [some (.var "x160"), some (.var "x161")] .add64 [(.var "x159"), (.var "x156"), (.conv .uint64 (.lit 0x0))]
  , .define "x162" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x161"))) (.var "x157"))
  , .varDecl "x164" .uint64
  , .tuple [none, some (.var "x164")] .add64 [(.var "x144"), (.var "x158"), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x165" .uint64
  , .varDecl "x166" .uint64
  , .tuple [some (.var "x165"), some (.var "x166")] .add64 [(.var "x146"), (.var "x160"), (.conv .uint64 (.conv .uint64 (.var "x164")))]
  , .varDecl "x167" .uint64
  , .varDecl "x168" .uint64
  , .tuple [some (.var "x167"), some (.var "x168")] .add64 [(.var "x148"), (.var "x162"), (.conv .uint64 (.conv .uint64 (.var "x166")))]
  , .varDecl "x169" .uint64
  , .varDecl "x170" .uint64
  , .tuple [some (.var "x169"), some (.var "x170")] .add64 [(.var "x150"), (.var "x154"), (.conv .uint64 (.conv .uint64 (.var "x168")))]
  , .varDecl "x171" .uint64
  , .varDecl "x172" .uint64
  , .tuple [some (.var "x171"), some (.var "x172")] .add64 [(.var "x152"), (.var "x155"), (.conv .uint64 (.conv .uint64 (.var "x170")))]
  , .define "x173" (.bin .add (.conv .uint64 (.conv .uint64 (.var "x172"))) (.conv .uint64 (.conv .uint64 (.var "x153"))))
  , .varDecl "x174" .uint64
  , .varDecl "x175" .uint64
  , .tuple [some (.var "x174"), some (.var "x175")] .sub64 [(.var "x165"), (.lit 0xffffffffffffffff), (.conv .uint64 (.lit 0x0))]
  , .varDecl "x176" .uint64
  , .varDecl "x177" .uint64
  , .tuple [some (.var "x176"), some (.var "x177")] .sub64 [(.var "x167"), (.lit 0xffffffff), (.conv .uint64 (.conv .uint64 (.var "x175")))]
  , .varDecl "x178" .uint64
  , .varDecl "x179" .uint64
  , .tuple [some (.var "x178"), some (.var "x179")] .sub64 [(.var "x169"), (.conv .uint64 (.lit 0x0)), (.conv .uint64 (.conv .uint64 (.var "x177")))]
  , .varDecl "x180" .uint64
  , .varDecl "x181" .uint64
  , .tuple [some (.var "x180"), some (.var "x181")] .sub64 [(.var "x171"), (.lit 0xffffffff00000001), (.conv .uint64 (.conv .uint64 (.var "x179")))]
  , .varDecl "x183" .uint64
  , .tuple [none, some (.var "x183")] .sub64 [(.var "x173"), (.conv .uint64 (.lit 0x0)), (.conv .uint64 (.conv .uint64 (.var "x181")))]
  , .varDecl "x184" .uint64
  , .call "p256CmovznzU64" [.addr (.var "x184"), (.conv .uint64 (.var "x183")), (.var "x174"), (.var "x165")]
  , .varDecl "x185" .uint64
  , .call "p256CmovznzU64" [.addr (.var "x185"), (.conv .uint64 (.var "x183")), (.var "x176"), (.var "x167")]
  , .varDecl "x186" .uint64
  , .call "p256CmovznzU64" [.addr (.var "x186"), (.conv .uint64 (.var "x183")), (.var "x178"), (.var "x169")]
  , .varDecl "x187" .uint64
  , .call "p256CmovznzU64" [.addr (.var "x187"), (.conv .uint64 (.var "x183")), (.var "x180"), (.var "x171")]
  , .store (.idx (.deref (.var "out1")) (.lit 0)) (.var "x184")
  , .store (.idx (.deref (.var "out1")) (.lit 1)) (.var "x185")
  , .store (.idx (.deref (.var "out1")) (.lit 2)) (.var "x186")
  , .store (.idx (.deref (.var "out1")) (.lit 3)) (.var "x187") ]
-- END output of tools/shallow-go.py --lower

/-- The two functions, with their parameter lists from p256_fiat64.go
    (lines 71 and 88). `p256MontgomeryDomainFieldElement` is `[4]uint64`. -/
def p256MulProg : Program :=
  [ ("p256CmovznzU64",
      { params := [("out1", .ptr .uint64), ("arg1", .uint64), ("arg2", .uint64),
                   ("arg3", .uint64)]
      , body := p256CmovznzU64Body })
  , ("p256Mul",
      { params := [("out1", .ptr (.array 4 .uint64)), ("arg1", .ptr (.array 4 .uint64)),
                   ("arg2", .ptr (.array 4 .uint64))]
      , body := p256MulBody }) ]

/-! The translation of the surface tree with the signature (`Go.lowerFn`,
  which gives `p256MulFn` and `p256CmovznzU64Fn` in
  GoFips140Lean/Phase1/NistecFiatSrc.lean) agrees with this scaffolding,
  constructor for constructor, and with `p256MulProg`'s parameter lists. -/

#guard Go.Phase1.NistecFiat.Src.p256MulFn.body = p256MulBody
#guard Go.Phase1.NistecFiat.Src.p256CmovznzU64Fn.body = p256CmovznzU64Body
#guard Go.Phase1.NistecFiat.Src.p256MulFn.params =
  [("out1", .ptr (.array 4 .uint64)), ("arg1", .ptr (.array 4 .uint64)),
   ("arg2", .ptr (.array 4 .uint64))]
#guard Go.Phase1.NistecFiat.Src.p256CmovznzU64Fn.params =
  [("out1", .ptr .uint64), ("arg1", .uint64), ("arg2", .uint64), ("arg3", .uint64)]

/-! The same agreement as theorems, checked by the kernel alone
  (`kernel_rfl`), so that a proof can move from this scaffolding to the
  generated functions by rewriting with them. -/

kernel_rfl p256MulFn_eq : Go.Phase1.NistecFiat.Src.p256MulFn =
  { params := [("out1", .ptr (.array 4 .uint64)), ("arg1", .ptr (.array 4 .uint64)),
               ("arg2", .ptr (.array 4 .uint64))]
    body := p256MulBody }

kernel_rfl p256CmovznzU64Fn_eq : Go.Phase1.NistecFiat.Src.p256CmovznzU64Fn =
  { params := [("out1", .ptr .uint64), ("arg1", .uint64), ("arg2", .uint64), ("arg3", .uint64)]
    body := p256CmovznzU64Body }

/-- The caller's frame: the output and the two inputs as `[4]uint64` locals. -/
def initSt (a b : Vector UInt64 4) : State :=
  { env := [ ("out", .arr [.u64 0, .u64 0, .u64 0, .u64 0])
           , ("a", .arr [.u64 a[0], .u64 a[1], .u64 a[2], .u64 a[3]])
           , ("b", .arr [.u64 b[0], .u64 b[1], .u64 b[2], .u64 b[3]]) ]
  , store := { arrays := fun _ => #[] } }

/-- `p256Mul(&out, &a, &b)`: pointers into the caller's frame, number 0. -/
def mulArgs : List GoValue := [.ptr ⟨0, "out", []⟩, .ptr ⟨0, "a", []⟩, .ptr ⟨0, "b", []⟩]

/-- The caller's `out` after the call, as limbs, or `none` if the call did
    not finish normally or `out` is not four `uint64`s. -/
def outArray (r : Except GoPanic (Option GoValue × State)) : Option (Vector UInt64 4) :=
  match r with
  | .ok (_, st) =>
      match st.env.lookup "out" with
      | some (.arr [.u64 x0, .u64 x1, .u64 x2, .u64 x3]) => some #v[x0, x1, x2, x3]
      | _ => none
  | .error _ => none

/-- Run `p256Mul(&out, &a, &b)` with fuel 4 (it calls one level down). -/
def runMul (a b : Vector UInt64 4) : Except GoPanic (Option GoValue × State) :=
  runProg p256MulProg 4 "p256Mul" mulArgs (initSt a b)

/-! ## Concrete inputs

  `R mod p` (the Montgomery form of 1), `p - 1`, and two values with the top
  limb set, all reduced mod p. The expected value is piece 4's `montMul`
  at the P-256 instance of Arith/Curves.lean, whose `m'` is 1. -/

def rModP : Vector UInt64 4 := #v[0x1, 0xffffffff00000000, 0xffffffffffffffff, 0xfffffffe]
def pMinus1 : Vector UInt64 4 :=
  #v[0xfffffffffffffffe, 0xffffffff, 0x0, 0xffffffff00000001]
def opB : Vector UInt64 4 :=
  #v[0x0123456789abcdef, 0xfedcba9876543210, 0x8000000000000000, 0x7fffffffffffffff]
def opC : Vector UInt64 4 :=
  #v[0xdeadbeefdeadbeef, 0x0, 0xffffffffffffffff, 0xfffffffe00000000]

/-- `R mod p` is `2^256 mod p`, and `p - 1` is what it says. -/
example : Arith.val rModP = 2 ^ 256 % Arith.val Curves.p256.p := by decide
example : Arith.val pMinus1 = Arith.val Curves.p256.p - 1 := by decide

def mm (a b : Vector UInt64 4) : Vector UInt64 4 :=
  montMul Curves.p256.p Curves.p256.m' a b

-- Checked by evaluation before the kernel is asked.
#guard outArray (runMul rModP rModP) == some (mm rModP rModP)
#guard outArray (runMul pMinus1 pMinus1) == some (mm pMinus1 pMinus1)
#guard outArray (runMul opB opC) == some (mm opB opC)
#guard outArray (runMul rModP opB) == some (mm rModP opB)

set_option maxRecDepth 100000 in
/-- `p256Mul` through the evaluator agrees with piece 4's `montMul` on four
    concrete operand pairs, checked by the kernel. -/
theorem p256Mul_concrete :
    outArray (runMul rModP rModP) = some (mm rModP rModP)
    ∧ outArray (runMul pMinus1 pMinus1) = some (mm pMinus1 pMinus1)
    ∧ outArray (runMul opB opC) = some (mm opB opC)
    ∧ outArray (runMul rModP opB) = some (mm rModP opB) := by
  decide +kernel

/-! ## Symbolic inputs -/

/- `p256Mul` through the evaluator, on any inputs, IS the generated shallow
   reference with fiat's own masked conditional move: a definitional
   equality, checked by the kernel. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl p256Mul_eval : ∀ a b : Vector UInt64 4,
    outArray (runMul a b) = some (p256MulRefWith p256CmovznzU64Ref a b)

/-- `0xffffffffffffffff &&& z = z`. -/
theorem allOnes_and (z : UInt64) : (0xffffffffffffffff : UInt64) &&& z = z := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  rw [show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 by decide]
  exact BitVec.allOnes_and

/-- fiat's masked conditional move is piece 4's `cmov` for a condition of 0
    or 1. -/
theorem p256CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p256CmovznzU64Ref c x y = cmov c x y := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
  · rw [uint64_eq_zero_of_toNat_eq_zero h]
    simp [p256CmovznzU64Ref, cmov]
  · rw [uint64_eq_one_of_toNat_eq_one h]
    have h1 : ~~~(0xffffffffffffffff : UInt64) = 0 := by decide
    simp [p256CmovznzU64Ref, cmov, h1, allOnes_and]

/-- The tail of `p256Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`, which is 0 or 1 whatever its inputs. -/
theorem p256MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x173 x181 x174 x165 x176 x167 x178 x169 x180 x171 : UInt64) :
    p256MulTail f x173 x181 x174 x165 x176 x167 x178 x169 x180 x171
      = p256MulTail g x173 x181 x174 x165 x176 x167 x178 x169 x180 x171 := by
  unfold p256MulTail
  have hc := sub64_borrow_le (a := x173) (b := 0) (c := x181)
  revert hc
  cases sub64 x173 0 x181 with
  | mk d c =>
    intro hc
    show #v[f c x174 x165, f c x176 x167, f c x178 x169, f c x180 x171]
      = #v[g c x174 x165, g c x176 x167, g c x178 x169, g c x180 x171]
    rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. The head is never unfolded. -/
theorem p256MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) :
    p256MulRefWith f a b = p256MulRefWith g a b := by
  unfold p256MulRefWith
  cases p256MulHead a b with
  | mk x173 r =>
    obtain ⟨x181, x174, x165, x176, x167, x178, x169, x180, x171⟩ := r
    exact p256MulTail_congr f g hfg _ _ _ _ _ _ _ _ _ _

/-- The reference with fiat's masked move is `p256MulRef`. -/
theorem p256MulRefWith_cmov (a b : Vector UInt64 4) :
    p256MulRefWith p256CmovznzU64Ref a b = p256MulRef a b :=
  p256MulRefWith_congr _ _ (fun _ hc x y => p256CmovznzU64Ref_eq_cmov hc x y) a b

/-- **`p256Mul` through the evaluator, on any inputs, is `p256MulRef`.** -/
theorem p256Mul_symbolic (a b : Vector UInt64 4) :
    outArray (runMul a b) = some (p256MulRef a b) :=
  (p256Mul_eval a b).trans (congrArg some (p256MulRefWith_cmov a b))

end Tests.MeasureP256Mul
