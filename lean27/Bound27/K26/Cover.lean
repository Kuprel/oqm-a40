import Bound27.Plan26

namespace Bound27.K26
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem cover : coverExcept 26 (Plan26.plan.direct.map Entry.info) Plan26.plan.skip = true := by
  decide +kernel
end Bound27.K26
