import Bound27.Marked
import Bound27.D27.S145

/-! System 145 of the 27-input bound with its assumptions (c4_3 r20, minimum 6). -/

namespace Bound27.O27.S145
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 5)], 6, []⟩, D27.S145.sys, D27.S145.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S145.chk
end Bound27.O27.S145
