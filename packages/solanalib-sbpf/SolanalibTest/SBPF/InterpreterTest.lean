/-
Copyright (c) 2026 Solana Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Solanalib Contributors
-/
import Solanalib.SBPF.Interpreter

/-!
# Regression tests for `Solanalib.SBPF.Interpreter`

End-to-end execution of small hand-assembled sBPF programs through `bpfInterp`,
pinning the final `BPF_Success` return value. Exercises 64-bit move/add, the
32-bit sign-extending add quirk, and a taken conditional branch.
-/

namespace SolanalibTest.SBPF.Interpreter

open Solanalib.SBPF

/-- Run a byte program from the initial state and project the success value. -/
def run (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v2) true 0x100000000 with
  | .success v => some v
  | _ => none

/-! ## Basic arithmetic -/

/-- `mov64 r0, 5; exit` returns `5`. -/
example : run [0xb7, 0x00, 0, 0, 5, 0, 0, 0,
               0x95, 0, 0, 0, 0, 0, 0, 0] = some 5 := by native_decide

/-- `mov64 r0, 5; add64 r0, 3; exit` returns `8`. -/
example :
    run [0xb7, 0x00, 0, 0, 5, 0, 0, 0,
         0x07, 0x00, 0, 0, 3, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 8 := by native_decide

/-- `mov64 r0, 7; mov64 r1, 2; sub64 r0, r1; exit` returns `5` (register
subtraction is `dst - src` in both versions). -/
example :
    run [0xb7, 0x00, 0, 0, 7, 0, 0, 0,
         0xb7, 0x01, 0, 0, 2, 0, 0, 0,
         0x1f, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 5 := by native_decide

/-- sBPF `v2` quirk: `sub` with an *immediate* computes `imm - dst`, not
`dst - imm`. `mov64 r0, 10; sub64 r0, 3; exit` yields `3 - 10` (wrapped), not
`7`. -/
example :
    run [0xb7, 0x00, 0, 0, 10, 0, 0, 0,
         0x17, 0x00, 0, 0, 3, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some ((3 : U64) - 10) := by native_decide

/-! ## Control flow -/

/-- `mov64 r0,1; mov64 r1,1; jeq r0,r1,+1; mov64 r0,99; exit` takes the branch,
skipping the `mov r0, 99`, so it returns `1`. -/
example :
    run [0xb7, 0x00, 0, 0, 1, 0, 0, 0,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x1d, 0x10, 1, 0, 0, 0, 0, 0,
         0xb7, 0x00, 0, 0, 99, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 1 := by native_decide

/-- The same program with `r1 = 2` does not branch, so it returns `99`. -/
example :
    run [0xb7, 0x00, 0, 0, 1, 0, 0, 0,
         0xb7, 0x01, 0, 0, 2, 0, 0, 0,
         0x1d, 0x10, 1, 0, 0, 0, 0, 0,
         0xb7, 0x00, 0, 0, 99, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 99 := by native_decide

/-! ## 32-bit sign extension

`add32 r0, 0x80000000` lands a value with bit 31 set, which is sign-extended
into the upper word — so `r0 = 0xFFFFFFFF80000000`. -/
example :
    run [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
         0x04, 0x00, 0, 0, 0x00, 0x00, 0x00, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF80000000 := by native_decide

/-! ## Big-endian byte swap

`be16`, `be32` and `be64` run in both versions: SIMD-0173 removes `le` in `v2`
but keeps `be`. The `v2` programs build `r0 = 0x0123456789abcdef` with
`mov32 r0, 0x89abcdef; hor64 r0, 0x01234567`, the `v1` programs with `lddw`. -/

/-- Run a byte program under `v1` and project the success value. -/
def runBeV1 (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v1) true 0x100000000 with
  | .success v => some v
  | _ => none

/-- `v2`: `be16 r0` swaps the low two bytes and clears the rest. -/
example :
    run [0xb4, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0xdc, 0x00, 0, 0, 16, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xefcd := by native_decide

/-- `v2`: `be32 r0` swaps the low four bytes and clears the rest. -/
example :
    run [0xb4, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0xdc, 0x00, 0, 0, 32, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xefcdab89 := by native_decide

/-- `v2`: `be64 r0` reverses all eight bytes. -/
example :
    run [0xb4, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0xdc, 0x00, 0, 0, 64, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xefcdab8967452301 := by native_decide

/-- `v2`: `le16 r0` still faults, since `v2` removes `le`. -/
example :
    run [0xb4, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xd4, 0x00, 0, 0, 16, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = none := by native_decide

/-- `v2`: `be` with a width other than 16, 32 or 64 faults. -/
example :
    run [0xb4, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xdc, 0x00, 0, 0, 8, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = none := by native_decide

/-- `v1`: `be64 r0` reverses all eight bytes, as before. -/
example :
    runBeV1 [0x18, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
             0x00, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
             0xdc, 0x00, 0, 0, 64, 0, 0, 0,
             0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xefcdab8967452301 := by native_decide

/-- `v1`: `be16 r0` swaps the low two bytes, as before. -/
example :
    runBeV1 [0x18, 0x00, 0, 0, 0xef, 0xcd, 0xab, 0x89,
             0x00, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
             0xdc, 0x00, 0, 0, 16, 0, 0, 0,
             0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xefcd := by native_decide

end SolanalibTest.SBPF.Interpreter
