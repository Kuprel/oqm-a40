import Lean
import Bound27.Check

/-!
# Loading system data from JSON

`load_system sysName certsName "file.json"` reads a system and its
certificates and adds two definitions whose values are built directly as
terms. Large row codes are stored as hexadecimal strings and converted by
binary splitting. Nothing here is trusted: the kernel checks
`checkSys … = true` against whatever these definitions contain.
-/

namespace Bound27.Check
open Lean Elab Command

private def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Value of the hexadecimal digits `a[i:j]`, by binary splitting. -/
private partial def hexRange (a : Array Char) (i j : Nat) : Nat :=
  if j - i ≤ 64 then
    (List.range (j - i)).foldl (fun acc k => acc * 16 + hexVal a[i + k]!) 0
  else
    let m := (i + j) / 2
    hexRange a i m * 16 ^ (j - m) + hexRange a m j

def hexToNat (s : String) : Nat :=
  let a := s.toList.toArray
  hexRange a 0 a.size

private def natE (n : Nat) : Expr := mkRawNatLit n

private def intE (z : Int) : Expr :=
  if 0 ≤ z then mkApp (mkConst ``Int.ofNat) (natE z.toNat)
  else mkApp (mkConst ``Int.negSucc) (natE (-z - 1).toNat)

private def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [levelZero]) ty x acc)
    (mkApp (mkConst ``List.nil [levelZero]) ty)

private def prodE (α β a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) α β a b

private def natTy : Expr := mkConst ``Nat
private def intTy : Expr := mkConst ``Int

private def getNat (j : Json) : Except String Nat := do
  match j with
  | .num n => if n.exponent == 0 ∧ 0 ≤ n.mantissa then pure n.mantissa.toNat else throw "not a natural"
  | .str s => pure (hexToNat s)
  | _ => throw "not a natural"

private def getInt (j : Json) : Except String Int := do
  match j with
  | .num n => if n.exponent == 0 then pure n.mantissa else throw "not an integer"
  | _ => throw "not an integer"

private def getArr (j : Json) : Except String (List Json) := do
  match j with
  | .arr a => pure a.toList
  | _ => throw "not an array"

private def natListE (j : Json) : Except String Expr := do
  pure (listE natTy (← (← getArr j).mapM fun x => return natE (← getNat x)))

private def partE (j : Json) : Except String Expr := do
  let [d, ks, cs] ← getArr j | throw "bad part"
  let listNat := mkApp (mkConst ``List [levelZero]) natTy
  pure (mkApp3 (mkConst ``Part.mk) (← natListE d)
    (listE listNat (← (← getArr ks).mapM natListE))
    (listE listNat (← (← getArr cs).mapM natListE)))

private partial def treeE (j : Json) : Except String Expr := do
  let [tag, kids] ← getArr j | throw "bad tree"
  let kids ← getArr kids
  if (← getNat tag) == 0 then
    let rs ← kids.mapM fun r => do
      let [a, b] ← getArr r | throw "bad leaf row"
      pure (prodE natTy intTy (natE (← getNat a)) (intE (← getInt b)))
    pure (mkApp (mkConst ``RTree.leaf) (listE (mkApp2 (mkConst ``Prod [levelZero, levelZero]) natTy intTy) rs))
  else
    let ks ← kids.mapM fun r => do
      let [a, t] ← getArr r | throw "bad node"
      pure (prodE natTy (mkConst ``RTree) (natE (← getNat a)) (← treeE t))
    pure (mkApp (mkConst ``RTree.node)
      (listE (mkApp2 (mkConst ``Prod [levelZero, levelZero]) natTy (mkConst ``RTree)) ks))

private def certE (j : Json) : Except String Expr := do
  let [s, k, d, c, m, t] ← getArr j | throw "bad cert"
  let sign ← getNat s
  pure (mkAppN (mkConst ``Cert.mk) #[if sign == 1 then mkConst ``Bool.true else mkConst ``Bool.false,
    natE (← getNat k), natE (← getNat d), natE (← getNat c), ← treeE m, ← treeE t])

private def sysE (j : Json) : Except String Expr := do
  let N ← getNat (← j.getObjVal? "N")
  let bits ← getNat (← j.getObjVal? "bits")
  let parts ← getArr (← j.getObjVal? "parts")
  let cols ← j.getObjVal? "cols"
  let cap ← getArr (← j.getObjVal? "capTerms")
  let capE ← cap.mapM fun x => do
    let [i, a] ← getArr x | throw "bad cap term"
    pure (prodE natTy intTy (natE (← getNat i)) (intE (← getInt a)))
  pure (mkAppN (mkConst ``Sys.mk) #[natE N, natE bits,
    listE (mkConst ``Part) (← parts.mapM partE), ← natListE cols,
    listE (mkApp2 (mkConst ``Prod [levelZero, levelZero]) natTy intTy) capE])

private def addDef (n : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl
    { name := n, levelParams := [], type := ty, value := val,
      hints := .regular 0, safety := .safe }

syntax (name := loadSystem) "load_system " ident ident str : command

@[command_elab loadSystem] def elabLoadSystem : CommandElab := fun stx => do
  let sysName := stx[1].getId
  let certsName := stx[2].getId
  let path := stx[3].isStrLit?.getD ""
  let txt ← IO.FS.readFile path
  let j ← match Json.parse txt with
    | .ok j => pure j
    | .error e => throwError "bad JSON in {path}: {e}"
  let sys ← match sysE j with
    | .ok e => pure e
    | .error e => throwError "bad system in {path}: {e}"
  let certs ← match (do (← getArr (← j.getObjVal? "certs")).mapM certE) with
    | .ok e => pure e
    | .error e => throwError "bad certificates in {path}: {e}"
  let ns ← getCurrNamespace
  addDef (ns ++ sysName) (mkConst ``Sys) sys
  addDef (ns ++ certsName) (mkApp (mkConst ``List [levelZero]) (mkConst ``Cert))
    (listE (mkConst ``Cert) certs)

syntax (name := loadSys) "load_sys " ident str : command

/-- `load_sys sysName "file.json"`: the system only, no certificates. -/
@[command_elab loadSys] def elabLoadSys : CommandElab := fun stx => do
  let sysName := stx[1].getId
  let path := stx[2].isStrLit?.getD ""
  let txt ← IO.FS.readFile path
  let j ← match Json.parse txt with
    | .ok j => pure j
    | .error e => throwError "bad JSON in {path}: {e}"
  let sys ← match sysE j with
    | .ok e => pure e
    | .error e => throwError "bad system in {path}: {e}"
  addDef ((← getCurrNamespace) ++ sysName) (mkConst ``Sys) sys

end Bound27.Check
