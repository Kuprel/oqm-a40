import Bound27.Marked
import Bound27.D25.S69

/-! System 69 of the 25-input bound with its assumptions (e5 e5 e5, minimum 4). -/

namespace Bound27.O25.S69
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.blk .e5), (.blk .e5)], 4, none, []⟩, D25.S69.sys, D25.S69.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S69.chk
end Bound27.O25.S69
