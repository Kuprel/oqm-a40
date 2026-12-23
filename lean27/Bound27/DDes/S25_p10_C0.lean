import Bound27.DDes.S25_p10

namespace Bound27.DDes.S25_p10
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunk0 : repsOK dd pp 0 2048 = true := by decide +kernel
end Bound27.DDes.S25_p10
