import Bound27.CheckSem
import Bound27.Data.ITab12

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK12 : itabOK 12 itab12 = true := by decide +kernel
end Bound27.Check
