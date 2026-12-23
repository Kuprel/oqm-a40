import Bound27.CheckSem
import Bound27.Data.ITab26

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK26 : itabOK 26 itab26 = true := by decide +kernel
end Bound27.Check
