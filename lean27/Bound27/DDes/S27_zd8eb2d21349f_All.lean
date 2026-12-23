import Bound27.Design
import Bound27.DDes.S27_zd8eb2d21349f_C0
import Bound27.DDes.S27_zd8eb2d21349f_C1

namespace Bound27.DDes.S27_zd8eb2d21349f
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all : shapeOK dd pp = true ∧ repsOK dd pp 0 (4 ^ dd.reps.length) = true :=
  ⟨shape, repsOK_chunks dd pp chunks chunkSize (fun i hi => by
    simp only [chunks] at hi
    interval_cases i
    exacts [chunk0, chunk1]) (by decide +kernel)⟩
end Bound27.DDes.S27_zd8eb2d21349f
