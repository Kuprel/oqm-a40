import Bound27.Design
import Bound27.DDes.S27_z8d3778174617_C0
import Bound27.DDes.S27_z8d3778174617_C1
import Bound27.DDes.S27_z8d3778174617_C2
import Bound27.DDes.S27_z8d3778174617_C3
import Bound27.DDes.S27_z8d3778174617_C4
import Bound27.DDes.S27_z8d3778174617_C5
import Bound27.DDes.S27_z8d3778174617_C6
import Bound27.DDes.S27_z8d3778174617_C7
import Bound27.DDes.S27_z8d3778174617_C8
import Bound27.DDes.S27_z8d3778174617_C9
import Bound27.DDes.S27_z8d3778174617_C10
import Bound27.DDes.S27_z8d3778174617_C11
import Bound27.DDes.S27_z8d3778174617_C12
import Bound27.DDes.S27_z8d3778174617_C13
import Bound27.DDes.S27_z8d3778174617_C14
import Bound27.DDes.S27_z8d3778174617_C15
import Bound27.DDes.S27_z8d3778174617_C16
import Bound27.DDes.S27_z8d3778174617_C17
import Bound27.DDes.S27_z8d3778174617_C18
import Bound27.DDes.S27_z8d3778174617_C19
import Bound27.DDes.S27_z8d3778174617_C20
import Bound27.DDes.S27_z8d3778174617_C21
import Bound27.DDes.S27_z8d3778174617_C22
import Bound27.DDes.S27_z8d3778174617_C23
import Bound27.DDes.S27_z8d3778174617_C24
import Bound27.DDes.S27_z8d3778174617_C25
import Bound27.DDes.S27_z8d3778174617_C26
import Bound27.DDes.S27_z8d3778174617_C27
import Bound27.DDes.S27_z8d3778174617_C28
import Bound27.DDes.S27_z8d3778174617_C29
import Bound27.DDes.S27_z8d3778174617_C30
import Bound27.DDes.S27_z8d3778174617_C31

namespace Bound27.DDes.S27_z8d3778174617
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all : shapeOK dd pp = true ∧ repsOK dd pp 0 (4 ^ dd.reps.length) = true :=
  ⟨shape, repsOK_chunks dd pp chunks chunkSize (fun i hi => by
    simp only [chunks] at hi
    interval_cases i
    exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31]) (by decide +kernel)⟩
end Bound27.DDes.S27_z8d3778174617
