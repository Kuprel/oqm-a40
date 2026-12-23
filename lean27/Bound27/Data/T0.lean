import Bound27.Data.S0
import Bound27.Data.ITab28
open Bound27.Check
set_option maxRecDepth 100000 in
theorem ok0 : checkSys itab28 sys0 certs0 = true := by decide +kernel
