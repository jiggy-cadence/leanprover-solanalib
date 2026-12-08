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

/-! ## Frame pointer across calls

In `v2` (SIMD-0166) a program moves its own frame with `add64 r10, imm`, and a
call leaves `r10` as it is, so the callee starts at the frame pointer of the
caller. `exit` restores `r10` of the caller. In `v1` a call moves `r10`
to the next fixed frame. The programs below reach the callee with `callx`
through an address built in `r1`; the stack top is
`mmStackStart + stackFrameSize * maxCallDepth = 0x200040000`. -/

/-- Run a byte program under version `v` with stack frame gaps off, and project
the success value. -/
def runNoGaps (v : SBPFV) (prog : BpfBin) : Option U64 :=
  match bpfInterp 64 prog (initBpfState initRegMap initMem 64 v) false 0x100000000 with
  | .success v => some v
  | _ => none

/-- `v2`: `add64 r10, -64; mov64 r6, r10; callx` to a callee that returns `r10`,
then `sub64 r0, r6; exit`. The callee and the caller share one frame pointer,
so the difference is `0`. -/
example :
    run [0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff,
         0xbf, 0xa6, 0, 0, 0, 0, 0, 0,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 64, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0x1f, 0x60, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0 := by native_decide

/-- `v2`: after `add64 r10, -64` the callee sees the bumped frame pointer in
`r10`, 64 bytes below the stack top. -/
example :
    run [0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 48, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x20003FFC0 := by native_decide

/-- `v2`: nested calls. The caller bumps by 64, the first callee by another 128
and calls a second callee, which returns `r10`: 192 bytes below the top. -/
example :
    run [0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 48, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0x07, 0x0a, 0, 0, 0x80, 0xff, 0xff, 0xff,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 96, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x20003FF40 := by native_decide

/-- `v2`: with no bump the callee sees the stack top in `r10`. -/
example :
    run [0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 40, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x200040000 := by native_decide

/-- `v2`: a bump inside the callee does not reach the caller, because `exit`
restores `r10` of the caller. -/
example :
    run [0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 48, 0, 0, 0,
         0x8d, 0x10, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 0x200040000 := by native_decide

/-- `v1`: `mov64 r6, r10; callx` (register in the immediate) to a callee that
returns `r10`, then `sub64 r0, r6; exit`. The call moves `r10` up one frame. -/
example :
    runNoGaps .v1
        [0xbf, 0xa6, 0, 0, 0, 0, 0, 0,
         0xb7, 0x01, 0, 0, 1, 0, 0, 0,
         0x67, 0x01, 0, 0, 32, 0, 0, 0,
         0x07, 0x01, 0, 0, 56, 0, 0, 0,
         0x8d, 0x00, 0, 0, 1, 0, 0, 0,
         0x1f, 0x60, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0,
         0xbf, 0xa0, 0, 0, 0, 0, 0, 0,
         0x95, 0, 0, 0, 0, 0, 0, 0] = some 4096 := by native_decide

end SolanalibTest.SBPF.Interpreter
