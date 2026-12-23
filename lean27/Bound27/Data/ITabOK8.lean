import Bound27.CheckSem
import Bound27.Data.ITab8

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK8 : itabOK 8 itab8 = true := by decide +kernel
end Bound27.Check
