import Bound27.Design
import Bound27.DDes.S27_z9c4a37032d6b_C0
import Bound27.DDes.S27_z9c4a37032d6b_C1
import Bound27.DDes.S27_z9c4a37032d6b_C2
import Bound27.DDes.S27_z9c4a37032d6b_C3
import Bound27.DDes.S27_z9c4a37032d6b_C4
import Bound27.DDes.S27_z9c4a37032d6b_C5
import Bound27.DDes.S27_z9c4a37032d6b_C6
import Bound27.DDes.S27_z9c4a37032d6b_C7

namespace Bound27.DDes.S27_z9c4a37032d6b
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all : shapeOK dd pp = true ∧ repsOK dd pp 0 (4 ^ dd.reps.length) = true :=
  ⟨shape, repsOK_chunks dd pp chunks chunkSize (fun i hi => by
    simp only [chunks] at hi
    interval_cases i
    exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7]) (by decide +kernel)⟩
end Bound27.DDes.S27_z9c4a37032d6b
