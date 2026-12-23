import Bound27.Design
import Bound27.DDes.S27_z83982e02122a_C0
import Bound27.DDes.S27_z83982e02122a_C1
import Bound27.DDes.S27_z83982e02122a_C2
import Bound27.DDes.S27_z83982e02122a_C3
import Bound27.DDes.S27_z83982e02122a_C4
import Bound27.DDes.S27_z83982e02122a_C5
import Bound27.DDes.S27_z83982e02122a_C6
import Bound27.DDes.S27_z83982e02122a_C7
import Bound27.DDes.S27_z83982e02122a_C8
import Bound27.DDes.S27_z83982e02122a_C9
import Bound27.DDes.S27_z83982e02122a_C10
import Bound27.DDes.S27_z83982e02122a_C11
import Bound27.DDes.S27_z83982e02122a_C12
import Bound27.DDes.S27_z83982e02122a_C13
import Bound27.DDes.S27_z83982e02122a_C14
import Bound27.DDes.S27_z83982e02122a_C15
import Bound27.DDes.S27_z83982e02122a_C16
import Bound27.DDes.S27_z83982e02122a_C17
import Bound27.DDes.S27_z83982e02122a_C18
import Bound27.DDes.S27_z83982e02122a_C19
import Bound27.DDes.S27_z83982e02122a_C20
import Bound27.DDes.S27_z83982e02122a_C21
import Bound27.DDes.S27_z83982e02122a_C22
import Bound27.DDes.S27_z83982e02122a_C23
import Bound27.DDes.S27_z83982e02122a_C24
import Bound27.DDes.S27_z83982e02122a_C25
import Bound27.DDes.S27_z83982e02122a_C26
import Bound27.DDes.S27_z83982e02122a_C27
import Bound27.DDes.S27_z83982e02122a_C28
import Bound27.DDes.S27_z83982e02122a_C29
import Bound27.DDes.S27_z83982e02122a_C30
import Bound27.DDes.S27_z83982e02122a_C31

namespace Bound27.DDes.S27_z83982e02122a
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all : shapeOK dd pp = true ∧ repsOK dd pp 0 (4 ^ dd.reps.length) = true :=
  ⟨shape, repsOK_chunks dd pp chunks chunkSize (fun i hi => by
    simp only [chunks] at hi
    interval_cases i
    exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31]) (by decide +kernel)⟩
end Bound27.DDes.S27_z83982e02122a
