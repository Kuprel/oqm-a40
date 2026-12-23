import Bound27.CheckSem
import Bound27.Data.ITab18

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK18 : itabOK 18 itab18 = true := by decide +kernel
end Bound27.Check
