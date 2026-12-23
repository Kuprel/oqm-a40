import Bound27.CheckSem
import Bound27.Data.ITab28

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK28 : itabOK 28 itab28 = true := by decide +kernel
end Bound27.Check
