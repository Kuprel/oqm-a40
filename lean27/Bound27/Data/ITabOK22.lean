import Bound27.CheckSem
import Bound27.Data.ITab22

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK22 : itabOK 22 itab22 = true := by decide +kernel
end Bound27.Check
