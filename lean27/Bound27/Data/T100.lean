import Bound27.Data.S100
import Bound27.Data.ITab28
open Bound27.Check
set_option maxRecDepth 100000 in
theorem ok100 : checkSys itab28 sys100 certs100 = true := by decide +kernel
