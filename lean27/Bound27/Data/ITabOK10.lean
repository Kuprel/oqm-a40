import Bound27.CheckSem
import Bound27.Data.ITab10

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK10 : itabOK 10 itab10 = true := by decide +kernel
end Bound27.Check
