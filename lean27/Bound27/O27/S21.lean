import Bound27.Marked
import Bound27.D27.S21

/-! System 21 of the 27-input bound with its assumptions (d4 d22, minimum 4). -/

namespace Bound27.O27.S21
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 2)), (.blk (.d 11))], 4, none, []⟩, D27.S21.sys, D27.S21.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S21.chk
end Bound27.O27.S21
