import Bound27.Data.S0
import Bound27.Data.ITab28
open Bound27.Check
#eval checkSys itab28 sys0 certs0
#eval (sysOK sys0, certs0.all (certOK sys0 itab28), boundsOK sys0 itab28 certs0)
def bump (c : Cert) : Cert := { c with mrows := { c.mrows with code := c.mrows.code + 2^c.mrows.w * 0 + 1 } }
#eval (certs0.map fun c => checkSys itab28 sys0 [bump c]).count true
