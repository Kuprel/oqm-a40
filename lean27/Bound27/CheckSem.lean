import Bound27.Check
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# What a system means

These definitions say, column by column, what the checker of `Check.lean`
computes. A column `col < gridSize parts` has one type per part
(`digits`). A row is given by one position per part, in part order.

* `mrow`: the split MacWilliams equality at the position, whose value on a
  coset type is `∏_p ∑_k K⁴(u_k, j_p) cnt_k - 2^N ∏_p cnt_{j_p}`.
* `trow`: the pure-state test, `(-1)^{N/2} Re ∏_p ∑_k θ^{s_p - |u_k|} K²(u_k, j_p) cnt_k`
  with `θ = √-3`.
* `lsem`: the target coefficient `L_{s,k}`, as `∑ ell(root weight, total weight)`
  over the words of the coset type.
* `caprow`: the cap.

`checkSys_sound` says that a passing check proves `∑ x lsem ≥ 0` for every
certificate, for every nonnegative `x` on the columns that satisfies the rows.
-/

namespace Bound27.Check
open Theory.HermitianCode

/-- The type in each part of a column. -/
def digits : List Part → ℕ → List ℕ
  | [], _ => []
  | p :: ps, c => c % ntypes p :: digits ps (c / ntypes p)

/-- Mixed-radix digits of a position of a part with groups `dims`, first group fastest. -/
def posDigits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | n :: ns, j => j % (n+1) :: posDigits ns (j / (n+1))

/-- `∏_g K n_g u_g j_g` for a Krawtchouk family `K n u j`. -/
def kprod (K : ℕ → ℕ → ℕ → ℤ) : List ℕ → List ℕ → List ℕ → ℤ
  | n :: ns, u :: us, j :: js => K n u j * kprod K ns us js
  | _, _, _ => 1

/-- `∑_k cnt_k(t) f(u_k)` over the keys of a part. -/
def keySum {α : Type*} [CommRing α] (p : Part) (t : ℕ) (f : List ℕ → α) : α :=
  ((p.keys.zip p.counts).map fun x => (((x.2.getD t 0 : ℕ) : ℤ) : α) * f x.1).sum

def mval (p : Part) (j t : ℕ) : ℤ :=
  keySum p t fun u => kprod kraw4 p.dims u (posDigits p.dims j)

def dval (p : Part) (j t : ℕ) : ℤ :=
  keySum p t fun u => if u = posDigits p.dims j then 1 else 0

/-- `√-3`. -/
def θ : ℤ√(-3) := ⟨0, 1⟩

def tval (p : Part) (j t : ℕ) : ℤ√(-3) :=
  keySum p t fun u =>
    θ ^ (sumN p.dims - sumN u) * ((kprod kraw p.dims u (posDigits p.dims j) : ℤ) : ℤ√(-3))

/-- `∏_p f p j_p t_p`. -/
def prodParts {α : Type*} [CommRing α] (f : Part → ℕ → ℕ → α) :
    List Part → List ℕ → List ℕ → α
  | p :: ps, j :: js, t :: ts => f p j t * prodParts f ps js ts
  | _, _, _ => 1

def sgnN (N : ℕ) : ℤ := if (N/2) % 2 = 0 then 1 else -1

def mrow (s : Sys) (js : List ℕ) (col : ℕ) : ℤ :=
  prodParts mval s.parts js (digits s.parts col)
    - 2^s.N * prodParts dval s.parts js (digits s.parts col)

def trow (s : Sys) (js : List ℕ) (col : ℕ) : ℤ :=
  sgnN s.N * (prodParts tval s.parts js (digits s.parts col)).re

def caprow (s : Sys) (col : ℕ) : ℤ :=
  (s.capTerms.map fun x => if x.1 = col then x.2 else 0).sum

/-- `∑` over one key per part of `∏ cnt` times `f` of the chosen keys. -/
def colSum (f : List (List ℕ) → ℤ) : List Part → List ℕ → ℤ
  | [], _ => f []
  | p :: ps, t :: ts =>
      ((p.keys.zip p.counts).map fun x =>
        ((x.2.getD t 0 : ℕ) : ℤ) * colSum (fun ws => f (x.1 :: ws)) ps ts).sum
  | _ :: _, [] => 0

/-- The coefficient of a word with root weight `r` and total weight `d` in
`L_{s,k} = ∑_{j ≤ k} C(m-j, k-j) (-1)^j 7^{m-j} (3 A_j + s B_j)`, `m = (N-2)/2`.
`A_j` counts words with zero root and weight `2j`, `B_j` words with nonzero root
and weight `2j+2`. -/
def ell (N : ℕ) (sign : Bool) (k r d : ℕ) : ℤ :=
  let m := (N - 2) / 2
  if d % 2 = 1 then 0
  else if r = 0 then
    if d / 2 ≤ k then 3 * (-1) ^ (d/2) * 7 ^ (m - d/2) * ((m - d/2).choose (k - d/2) : ℤ) else 0
  else if d = 0 then 0
  else if d / 2 - 1 ≤ k then
    (if sign then 1 else -1) * (-1) ^ (d/2 - 1) * 7 ^ (m - (d/2 - 1))
      * ((m - (d/2 - 1)).choose (k - (d/2 - 1)) : ℤ)
  else 0

def lsem (s : Sys) (sign : Bool) (k col : ℕ) : ℤ :=
  colSum (fun ws => ell s.N sign k ((ws.headD []).headD 0) (sumN (ws.map sumN)))
    s.parts (digits s.parts col)

/-- `ell` with a binomial that the kernel evaluates quickly. -/
def ellC (N : ℕ) (sign : Bool) (k r d : ℕ) : ℤ :=
  let m := (N - 2) / 2
  let ch := fun a b : ℕ => ((a.descFactorial b / b.factorial : ℕ) : ℤ)
  if d % 2 = 1 then 0
  else if r = 0 then
    if d / 2 ≤ k then 3 * (-1) ^ (d/2) * 7 ^ (m - d/2) * ch (m - d/2) (k - d/2) else 0
  else if d = 0 then 0
  else if d / 2 - 1 ≤ k then
    (if sign then 1 else -1) * (-1) ^ (d/2 - 1) * 7 ^ (m - (d/2 - 1))
      * ch (m - (d/2 - 1)) (k - (d/2 - 1))
  else 0

/-- Every entry of the table interpolates `den * ell` at `e - N/2`, `e ≤ N`. -/
def itabOK (N : ℕ) (it : ITab) : Bool :=
  it.all fun x =>
    let (s, k, den, al) := x
    al.length == 2 && al.all (·.length == N+1) &&
    (List.range 2).all fun r => (List.range (N+1)).all fun d =>
      sumZ (((al.getD r []).zip (List.range (N+1))).map fun y =>
        y.1 * ((y.2 : ℤ) - ((N/2 : ℕ) : ℤ)) ^ d) == den * ellC N s k r d

/-- One position per part, each in range. -/
def validPos (s : Sys) (js : List ℕ) : Prop :=
  List.Forall₂ (fun p j => j < numPos p.dims) s.parts js

end Bound27.Check
