import Bound27.Marked
import Bound27.D27.S165

/-! System 165 of the 27-input bound with its assumptions (c44_23 r8 d8, minimum 6). -/

namespace Bound27.O27.S165
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 2), (.blk (.d 4))], 6, []⟩, D27.S165.sys, D27.S165.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S165.chk
end Bound27.O27.S165
