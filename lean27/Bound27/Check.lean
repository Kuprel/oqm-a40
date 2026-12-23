import Bound27.Basic

/-!
# A packed-integer checker for the certificates

A linear system is a list of parts. Part `p` has groups of sites of sizes
`dims`, a list of local split weights `keys`, and for every key `k` and
local type `t` the number `counts[k][t]` of words of split weight `keys[k]`
in a coset of type `t`. A column is a choice of one type in every part,
numbered by `∑ t_p S_p` where `S_p` is the product of the numbers of types
of the earlier parts.

Vectors over all columns are packed into one integer: the value at column
`c` is the coefficient of `X^c`, where `X = 2^bits`. A product of vectors of
different parts is then an integer product, with no carries to control: the
packing is exact until the final sign test, which needs the slot bound
checked by `boundsOK`.

A position of a part is a split weight `j` with `j_g ≤ n_g` for each of its
groups, numbered in mixed radix with the first group fastest. Certificate
rows are stored as trees: the last part outermost, each list of children
sorted by position. One walk over a tree gives the packed sum of its rows,
the sum of the absolute multipliers, and whether the tree is valid.
-/

namespace Bound27.Check

structure Part where
  dims : List ℕ
  keys : List (List ℕ)
  counts : List (List ℕ)

structure Sys where
  N : ℕ
  bits : ℕ
  parts : List Part
  cols : List ℕ
  capTerms : List (ℕ × ℤ)

/-- Certificate rows grouped by position, last part outermost. A leaf lists
positions of part 0 with multipliers; a node lists positions of a later part
with the subtree of rows that share it. -/
inductive RTree where
  | leaf : List (ℕ × ℤ) → RTree
  | node : List (ℕ × RTree) → RTree

structure Cert where
  sign : Bool
  k : ℕ
  d : ℕ
  capMult : ℕ
  mrows : RTree
  trows : RTree

/-- Interpolation data: `(sign, k, den, alpha)` with
`∑_e alpha[r][e] (e - N/2)^d = den * ell r d` for `d ≤ N`. -/
abbrev ITab := List (Bool × ℕ × ℕ × List (List ℤ))

/-! ## Arithmetic helpers -/

def p2 (e : ℕ) : ℤ := ((2 ^ e : ℕ) : ℤ)

def horner (Y : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + Y * horner Y as

def sumZ : List ℤ → ℤ
  | [] => 0
  | a :: as => a + sumZ as

def sumN : List ℕ → ℕ
  | [] => 0
  | a :: as => a + sumN as

def prodN : List ℕ → ℕ
  | [] => 1
  | a :: as => a * prodN as

def absSum : List ℤ → ℕ
  | [] => 0
  | a :: as => a.natAbs + absSum as

def ntypes (p : Part) : ℕ := (p.counts.headD []).length

def gridSize : List Part → ℕ
  | [] => 1
  | p :: ps => ntypes p * gridSize ps

def numPos : List ℕ → ℕ
  | [] => 1
  | n :: ns => (n+1) * numPos ns

/-- Multiply a coefficient list (lowest degree first) by `1 + c z`. -/
def mulLin (c : ℤ) (p : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (p ++ [0]) (0 :: p.map (c * ·))

/-- Coefficients of `(1 - z)^u (1 + c z)^(n - u)`: Krawtchouk numbers. -/
def kcoef (c : ℤ) (n u : ℕ) : List ℤ := (mulLin (-1))^[u] ((mulLin c)^[n - u] [1])

/-- `outer a b` lists `a_i b_j` with `i` fastest. -/
def outer (a b : List ℤ) : List ℤ := b.flatMap fun y => a.map (· * y)

/-- `∏_g K^{(c+1)}_{j_g}(u_g; n_g)` for every position `j`, in position order. -/
def kvec (c : ℤ) : List ℕ → List ℕ → List ℤ
  | n :: ns, u :: us => outer (kcoef c n u) (kvec c ns us)
  | _, _ => [1]

def unitVec (n u : ℕ) : List ℤ := (List.range (n+1)).map fun i => if i = u then 1 else 0

/-- The indicator of the position `u`, in position order. -/
def ivec : List ℕ → List ℕ → List ℤ
  | n :: ns, u :: us => outer (unitVec n u) (ivec ns us)
  | _, _ => [1]

def negPow3 (a : ℕ) : ℤ := (-3 : ℤ)^a

/-- `∑ v_k * x_k` for vectors `v_k` given as lists. -/
def combine (np : ℕ) : List (List ℤ × ℤ) → List ℤ
  | [] => List.replicate np 0
  | (v, x) :: t => List.zipWith (fun a b => a * x + b) v (combine np t)

/-- `∑ (v_k * x_k, w_k * y_k)`: two combinations in one pass. -/
def combine2 (np : ℕ) : List (List ℤ × List ℤ × ℤ × ℤ) → List (ℤ × ℤ)
  | [] => List.replicate np (0, 0)
  | (v, w, x, y) :: t =>
      List.zipWith (fun ab c => (ab.1 * x + c.1, ab.2 * y + c.2)) (v.zip w) (combine2 np t)

/-! ## Per-part tables -/

structure Pre where
  mt : List (ℤ × ℤ)      -- position ↦ (∑_k K⁴(u_k, j) prof_k, prof of the key equal to j)
  tt : List (ℤ × ℤ)      -- position ↦ pure-state test, `a + b √-3`
  wt : List (List ℤ)     -- wt[r][d] = ∑ prof over keys of weight d (root weight r in part 0)

def prePart (B : ℕ) (first : Bool) (S : ℕ) (p : Part) : Pre :=
  let Y := p2 (B*S)
  let size := sumN p.dims
  let np := numPos p.dims
  let kp := p.keys.zip (p.counts.map fun c => horner Y (c.map Int.ofNat))
  { mt := combine2 np (kp.map fun x => (kvec 3 p.dims x.1, ivec p.dims x.1, x.2, x.2))
    tt := combine2 np (kp.map fun x =>
      let e := size - sumN x.1
      let v := negPow3 (e/2) * x.2
      (kvec 1 p.dims x.1, kvec 1 p.dims x.1,
       if e % 2 = 0 then v else 0, if e % 2 = 1 then v else 0))
    wt := [0, 1].map fun r => combine (size+1) (kp.map fun x =>
      (unitVec size (sumN x.1), if !first || x.1.headD 0 == r then x.2 else 0)) }

def pres (B : ℕ) : Bool → List Part → ℕ → List Pre
  | _, [], _ => []
  | first, p :: ps, S => prePart B first S p :: pres B false ps (S * ntypes p)

/-! ## Walking the rows

Tables are passed top part first, with the numbers of positions. Each list
of children is walked together with its table, so a position costs only the
distance from the previous one. -/

mutual
/-- `(∑ λ ∏ tab_p[j_p], ∑ |λ|, valid)`: valid means the depth is right, every
list of positions is sorted and in range, and every multiplier passes `ok`. -/
def walkT {α : Type} (mul add : α → α → α) (zero : α) (sm : ℤ → α → α) (ok : ℤ → Bool) :
    List (List α) → List ℕ → RTree → α × ℕ × Bool
  | [t], [np], .leaf rs => walkL mul add zero sm ok t np 0 rs
  | t :: ts, np :: nps, .node ks => walkK mul add zero sm ok t ts np nps 0 ks
  | _, _, _ => (zero, 0, false)
def walkL {α : Type} (mul add : α → α → α) (zero : α) (sm : ℤ → α → α) (ok : ℤ → Bool) :
    List α → ℕ → ℕ → List (ℕ × ℤ) → α × ℕ × Bool
  | _, _, _, [] => (zero, 0, true)
  | tab, np, cur, r :: rs =>
      let tab' := tab.drop (r.1 - cur)
      let rest := walkL mul add zero sm ok tab' np r.1 rs
      (add (sm r.2 (tab'.headD zero)) rest.1, r.2.natAbs + rest.2.1,
        (cur ≤ r.1 && r.1 < np && ok r.2) && rest.2.2)
def walkK {α : Type} (mul add : α → α → α) (zero : α) (sm : ℤ → α → α) (ok : ℤ → Bool) :
    List α → List (List α) → ℕ → List ℕ → ℕ → List (ℕ × RTree) → α × ℕ × Bool
  | _, _, _, _, _, [] => (zero, 0, true)
  | tab, ts, np, nps, cur, k :: ks =>
      let tab' := tab.drop (k.1 - cur)
      let sub := walkT mul add zero sm ok ts nps k.2
      let rest := walkK mul add zero sm ok tab' ts np nps k.1 ks
      (add (mul (tab'.headD zero) sub.1) rest.1, sub.2.1 + rest.2.1,
        (cur ≤ k.1 && k.1 < np && sub.2.2) && rest.2.2)
end

/-- Componentwise product, for the pair (MacWilliams sum, indicator). -/
def pmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1, a.2 * b.2)
/-- Product of `a.1 + a.2 √-3` and `b.1 + b.2 √-3`. -/
def cmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1 - 3*a.2*b.2, a.1*b.2 + a.2*b.1)
def padd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def psm (z : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (z * a.1, z * a.2)

def walkM (tabs : List (List (ℤ × ℤ))) (nps : List ℕ) (t : RTree) : (ℤ × ℤ) × ℕ × Bool :=
  walkT pmul padd (0, 0) psm (fun _ => true) tabs nps t

def walkTc (tabs : List (List (ℤ × ℤ))) (nps : List ℕ) (t : RTree) : (ℤ × ℤ) × ℕ × Bool :=
  walkT cmul padd (0, 0) psm (fun z => decide (0 ≤ z)) tabs nps t

def lprod : List Pre → ℕ → ℤ → ℤ
  | [], _, _ => 1
  | q :: qs, r, z => horner z (q.wt.getD r []) * lprod qs r z

def lookupI (s : Bool) (k : ℕ) : ITab → ℕ × List (List ℤ)
  | [] => (0, [])
  | (s', k', den, al) :: t => if s == s' && k == k' then (den, al) else lookupI s k t

def capVec (B : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (i, a) :: t => a * p2 (B*i) + capVec B t

/-- Bias that lifts every one of `n` signed slots of `B` bits into `[0, 2^B)`. -/
def bias (B n : ℕ) : ℕ := 2^(B-1) * ((2^(B*n) - 1) / (2^B - 1))

/-- Value of a forced natural, so that long folds do not build deep terms. -/
def force {β : Sort _} (a : ℕ) (k : ℕ → β) : β :=
  match Nat.ble a 0 with
  | true => k a
  | false => k a

def colMaskAcc (B : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc => force (acc ||| 2^(B * c + (B-1))) (colMaskAcc B cs)

def colMask (B : ℕ) (cs : List ℕ) : ℕ := colMaskAcc B cs 0

def colsNonneg (B G mask : ℕ) (R : ℤ) : Bool :=
  ((R + (bias B G : ℤ)).toNat &&& mask) == mask

/-! ## The check -/

structure Tabs where
  mt : List (List (ℤ × ℤ))
  tt : List (List (ℤ × ℤ))
  nps : List ℕ
  lp : List (List ℤ)

def tabs (s : Sys) : Tabs :=
  let qs := pres s.bits true s.parts 1
  { mt := (qs.map Pre.mt).reverse
    tt := (qs.map Pre.tt).reverse
    nps := (s.parts.map fun p => numPos p.dims).reverse
    lp := [0, 1].map fun r => (List.range (s.N+1)).map fun i =>
      lprod qs r ((i : ℤ) - ((s.N/2 : ℕ) : ℤ)) }

def keyOK (dims u : List ℕ) : Bool :=
  u.length == dims.length && (u.zip dims).all fun x => x.1 ≤ x.2

def partOK (p : Part) : Bool :=
  0 < ntypes p && p.counts.length == p.keys.length &&
  p.counts.all (fun c => c.length == ntypes p) && p.keys.all (keyOK p.dims)

def total (p : Part) : ℕ := sumN (p.counts.map sumN)

def increasing : List ℕ → Bool
  | a :: b :: t => a < b && increasing (b :: t)
  | _ => true

def sysOK (s : Sys) : Bool :=
  2 ≤ s.bits && 2 ≤ s.N && 0 < s.parts.length && (s.parts.headD ⟨[], [], []⟩).dims.headD 0 == 1 &&
  sumN (s.parts.map fun p => sumN p.dims) == s.N && s.parts.all partOK &&
  increasing s.cols && s.cols.all (· < gridSize s.parts) &&
  s.capTerms.all (·.1 < gridSize s.parts)

/-- One certificate: validity, the slot bound, and the sign test of every
kept column of the residual
`d * L - den * (∑ λ (M - 2^N δ) + (-1)^{N/2} Re ∑ λ T + capMult * cap)`. -/
def certOK (s : Sys) (it : ITab) (tb : Tabs) (cnt tbd G mask : ℕ) (c : Cert) : Bool :=
  let (den, al) := lookupI c.sign c.k it
  let wm := walkM tb.mt tb.nps c.mrows
  let wt := walkTc tb.tt tb.nps c.trows
  let L := sumZ ((al.zip tb.lp).map fun x => sumZ ((x.1.zip x.2).map fun y => y.1 * y.2))
  let sgn : ℤ := if (s.N/2) % 2 = 0 then 1 else -1
  let R := c.d * L - den * (wm.1.1 - 2^s.N * wm.1.2 + sgn * wt.1.1
    + c.capMult * capVec s.bits s.capTerms)
  0 < c.d && 0 < den && wm.2.2 && wt.2.2 &&
  c.d * absSum al.flatten * cnt * (s.N/2)^s.N
    + den * (wm.2.1 * cnt * (4^s.N + 2^s.N) + wt.2.1 * tbd
      + c.capMult * absSum (s.capTerms.map Prod.snd)) < 2^(s.bits - 1) &&
  colsNonneg s.bits G mask R

def checkSys (it : ITab) (s : Sys) (cs : List Cert) : Bool :=
  sysOK s &&
  let tb := tabs s
  let cnt := prodN (s.parts.map total)
  let tbd := prodN (s.parts.map fun p => 3 * total p * 6^(sumN p.dims))
  let G := gridSize s.parts
  let mask := colMask s.bits s.cols
  cs.all (certOK s it tb cnt tbd G mask)

end Bound27.Check
