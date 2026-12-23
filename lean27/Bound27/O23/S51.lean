import Bound27.Marked
import Bound27.D23.S51

/-! System 51 of the 23-input bound with its assumptions (d14, minimum 4). -/

namespace Bound27.O23.S51
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 7))], 4, none, []⟩, D23.S51.sys, D23.S51.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 20 := rfl
theorem chk : checkSys itab20 entry.sys entry.certs = true := D23.S51.chk
end Bound27.O23.S51
