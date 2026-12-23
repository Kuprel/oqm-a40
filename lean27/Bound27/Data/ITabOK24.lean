import Bound27.CheckSem
import Bound27.Data.ITab24

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK24 : itabOK 24 itab24 = true := by decide +kernel
end Bound27.Check
