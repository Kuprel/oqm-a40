import Bound27.CheckSem
import Bound27.Data.ITab2

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK2 : itabOK 2 itab2 = true := by decide +kernel
end Bound27.Check
