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

In `v1`, `add32 r0, 0x80000000` lands a value with bit 31 set, which is
sign-extended into the upper word — so `r0 = 0xFFFFFFFF80000000`. `v2` zero-extends
every 32-bit result and sign-extends the source of a register `mov32` instead
(SIMD-0174), as the `ADD32`, `SUB32` and `MOV32_REG` arms of `Interpreter::step`
in `anza-xyz/sbpf` do. -/

/-- `run`, for a `v1` program. -/
def runV1 (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v1) true 0x100000000 with
  | .success v => some v
  | _ => none

/-- `v1`: `mov64 r0, 0; add32 r0, 0x80000000; exit` sign-extends the result. -/
example :
    runV1 [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
           0x04, 0x00, 0, 0, 0x00, 0x00, 0x00, 0x80,
           0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF80000000 := by native_decide

/-- `v1`: `mov64 r0, 0; sub32 r0, 1; exit` gives `-1` sign-extended. -/
example :
    runV1 [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
           0x14, 0x00, 0, 0, 1, 0, 0, 0,
           0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFFFFFFFFFF := by native_decide

/-- `v1`: `mov32 r1, 0x80000000; mov32 r0, r1; exit` zero-extends the source. -/
example :
    runV1 [0xb4, 0x01, 0, 0, 0x00, 0x00, 0x00, 0x80,
           0xbc, 0x10, 0, 0, 0, 0, 0, 0,
           0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x80000000 := by native_decide

/-- `v2`: `mov64 r0, 0; add32 r0, 0x80000000; exit` zero-extends the result. -/
example :
    run [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
         0x04, 0x00, 0, 0, 0x00, 0x00, 0x00, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x80000000 := by native_decide

/-- `v2`: `mov64 r0, 0x7fffffff; mov64 r1, 1; add32 r0, r1; exit` zero-extends the
result. -/
example :
    run [0xb7, 0x00, 0, 0, 0xff, 0xff, 0xff, 0x7f,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x0c, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x80000000 := by native_decide

/-- `v2`: `mov64 r0, 1; sub32 r0, 0; exit` computes `0 - 1` (the `v2` operand
order) and zero-extends it. -/
example :
    run [0xb7, 0x00, 0, 0, 1, 0, 0, 0,
         0x14, 0x00, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF := by native_decide

/-- `v2`: `mov64 r0, 0; mov64 r1, 1; sub32 r0, r1; exit` zero-extends the result. -/
example :
    run [0xb7, 0x00, 0, 0, 0, 0, 0, 0,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x1c, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF := by native_decide

/-- `v2`: `mov32 r1, 0x80000000; mov32 r0, r1; exit` sign-extends the source. -/
example :
    run [0xb4, 0x01, 0, 0, 0x00, 0x00, 0x00, 0x80,
         0xbc, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xFFFFFFFF80000000 := by native_decide

/-- `v2`: `mov32 r0, 0x80000000; exit` still zero-extends an immediate. -/
example :
    run [0xb4, 0x00, 0, 0, 0x00, 0x00, 0x00, 0x80,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x80000000 := by native_decide

/-- `v2`: `mov64 r0, -1; add32 r0, 1; exit` clears the upper word. -/
example :
    run [0xb7, 0x00, 0, 0, 0xff, 0xff, 0xff, 0xff,
         0x04, 0x00, 0, 0, 1, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0 := by native_decide

end SolanalibTest.SBPF.Interpreter
