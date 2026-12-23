import Bound27.DDes.S27_c8_2

namespace Bound27.DDes.S27_c8_2
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunk1 : repsOK dd pp 128 256 = true := by decide +kernel
end Bound27.DDes.S27_c8_2
