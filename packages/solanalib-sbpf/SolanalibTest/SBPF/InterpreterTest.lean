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


/-! ## `v2` load and store opcodes

`v2` moves loads to `0x2c`, `0x3c`, `0x8c` and `0x9c` and stores to `0x27`,
`0x37`, `0x87` and `0x97` (immediate) and `0x2f`, `0x3f`, `0x8f` and `0x9f`
(register), and drops the `v1` load and store opcodes (SIMD-0173,
`move_memory_instruction_classes`). The programs build
`r1 = 0x0123456789abcdef` with `mov32 r1, 0x89abcdef; hor64 r1, 0x01234567`
and use the stack slot at `r10 - 8`. -/

/-- Run a byte program under `v1` and project the success value. -/
def runMemV1 (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 .v1) true 0x100000000 with
  | .success v => some v
  | _ => none

/-- `v2` decodes `0x9c` as the 8-byte load that `v1` writes as `0x79`. -/
example :
    findInstr 0 [0x9c, 0xa0, 0xf8, 0xff, 0, 0, 0, 0] .v2 =
      findInstr 0 [0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0] := by decide

/-- `v2` decodes `0x97` as the 8-byte immediate store that `v1` writes as
`0x7a`. -/
example :
    findInstr 0 [0x97, 0x0a, 0xf8, 0xff, 0xfe, 0xff, 0xff, 0xff] .v2 =
      findInstr 0 [0x7a, 0x0a, 0xf8, 0xff, 0xfe, 0xff, 0xff, 0xff] := by decide

/-- `v2` rejects the `v1` 8-byte load opcode `0x79`. -/
example : (findInstr 0 [0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0] .v2).isNone := by decide

/-- `v2`: `stxdw [r10-8], r1; ldxdw r0, [r10-8]` (`0x9f`, `0x9c`) reads back
`r1`. -/
example :
    run [0xb4, 0x01, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x01, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0x9f, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
         0x9c, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x0123456789abcdef := by native_decide

/-- `v2`: `stxdw [r10-8], r1; ldxb r0, [r10-8]` (`0x9f`, `0x2c`) reads the low
byte. -/
example :
    run [0xb4, 0x01, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x01, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0x9f, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
         0x2c, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xef := by native_decide

/-- `v2`: `stdw [r10-8], 0; stw [r10-8], -2; ldxdw r0, [r10-8]` (`0x97`,
`0x87`, `0x9c`) writes four bytes of the immediate. -/
example :
    run [0x97, 0x0a, 0xf8, 0xff, 0, 0, 0, 0,
         0x87, 0x0a, 0xf8, 0xff, 0xfe, 0xff, 0xff, 0xff,
         0x9c, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xfffffffe := by native_decide

/-- `v2`: `stdw [r10-8], 0; stxh [r10-8], r1; ldxh r0, [r10-8]` (`0x97`,
`0x3f`, `0x3c`) moves two bytes of `r1`. -/
example :
    run [0xb4, 0x01, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x01, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0x97, 0x0a, 0xf8, 0xff, 0, 0, 0, 0,
         0x3f, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
         0x3c, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0xcdef := by native_decide

/-- `v2`: the `v1` pair `stxdw [r10-8], r1; ldxdw r0, [r10-8]` (`0x7b`,
`0x79`) faults instead of reading back `r1`. -/
example :
    run [0xb4, 0x01, 0, 0, 0xef, 0xcd, 0xab, 0x89,
         0xf7, 0x01, 0, 0, 0x67, 0x45, 0x23, 0x01,
         0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
         0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = none := by native_decide

/-- `v2`: the `v1` store `stxdw [r10-8], r1` (`0x7b`) faults. -/
example :
    run [0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
         0xb7, 0x00, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = none := by native_decide

/-- `v1`: `0x27` is still `mul64` with an immediate, so `6 * 7 = 42`. -/
example :
    runMemV1 [0xb7, 0x00, 0, 0, 6, 0, 0, 0,
              0x27, 0x00, 0, 0, 7, 0, 0, 0,
              0x95, 0, 0, 0, 0, 0, 0, 0] = some 42 := by native_decide

/-- `v1`: `stxdw [r10-8], r1; ldxdw r0, [r10-8]` (`0x7b`, `0x79`) still reads
back `r1`. -/
example :
    runMemV1 [0x18, 0x01, 0, 0, 0xef, 0xcd, 0xab, 0x89,
              0x00, 0x00, 0, 0, 0x67, 0x45, 0x23, 0x01,
              0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
              0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
              0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x0123456789abcdef := by native_decide

end SolanalibTest.SBPF.Interpreter
