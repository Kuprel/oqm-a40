import Bound27.Marked
import Bound27.D23.S147

/-! System 147 of the 23-input bound with its assumptions (s1 r16, minimum 4). -/

namespace Bound27.O23.S147
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 2) 4)], 4, (some 0), []⟩, D23.S147.sys, D23.S147.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S147.chk
end Bound27.O23.S147
