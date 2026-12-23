import Bound27.Marked
import Bound27.D23.S58

/-! System 58 of the 23-input bound with its assumptions (s1 d12, minimum 4). -/

namespace Bound27.O23.S58
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 6))], 4, none, []⟩, D23.S58.sys, D23.S58.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 20 := rfl
theorem chk : checkSys itab20 entry.sys entry.certs = true := D23.S58.chk
end Bound27.O23.S58
