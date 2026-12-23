import Bound27.Marked
import Bound27.D23.S65

/-! System 65 of the 23-input bound with its assumptions (s1 e5 e5, minimum 4). -/

namespace Bound27.O23.S65
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk .e5), (.blk .e5)], 4, (some 6), []⟩, D23.S65.sys, D23.S65.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 20 := rfl
theorem chk : checkSys itab20 entry.sys entry.certs = true := D23.S65.chk
end Bound27.O23.S65
