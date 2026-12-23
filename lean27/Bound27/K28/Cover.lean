import Bound27.Plan28

namespace Bound27.K28
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem cover : coverExcept 28 (Plan28.plan.direct.map Entry.info) Plan28.plan.skip = true := by
  decide +kernel
end Bound27.K28
