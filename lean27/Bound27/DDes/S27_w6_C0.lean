import Bound27.DDes.S27_w6

namespace Bound27.DDes.S27_w6
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunk0 : repsOK dd pp 0 8192 = true := by decide +kernel
end Bound27.DDes.S27_w6
