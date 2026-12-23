import Bound27.Marked
import Bound27.D27.S53

/-! System 53 of the 27-input bound with its assumptions (e5 r8, minimum 4). -/

namespace Bound27.O27.S53
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.merged (.d 2) 2)], 4, (some 1), []⟩, D27.S53.sys, D27.S53.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S53.chk
end Bound27.O27.S53
