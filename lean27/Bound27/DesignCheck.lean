import Bound27.Check

/-!
# The coset profiles of a design, checked by packed integer arithmetic

A design is a list of group sizes and generating rows on `n = ∑ dims` standard
sites, letters coded `0, 1, ω, ω²` ↦ `0, 1, 2, 3` (addition is XOR). Its
coset representatives are the combinations of `reps`; `pivots` shows that
`rows ++ reps` is triangular, hence independent. `designOK` checks the
shape, isotropy, orthogonality and, for every representative, that the
coset's profile histogram is one of the part's types.

Words are packed eight bits a site. The weight of a group is read off by
one multiplication: `((nz &&& mask) * low) >>> 8(n-1)` sums the bytes.
A coset's histogram packs the count of each profile in `B` bits.
-/

namespace Bound27.Design
open Check

/-- Multiplication of letter codes. -/
def mul4 : ℕ → ℕ → ℕ
  | 1, b => b
  | 2, 1 => 2
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 1 => 3
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

/-- The Hermitian form `∑ x_i² y_i` on codes. -/
def inner4 (x y : List ℕ) : ℕ := (x.zip y).foldl (fun s p => s ^^^ mul4 (mul4 p.1 p.1) p.2) 0

def pack8 (v : List ℕ) : ℕ := v.foldr (fun a acc => a + 256 * acc) 0

/-- Every combination `∑ c_i v_i`, packed. -/
def combos (vs : List (List ℕ)) : List ℕ :=
  vs.foldl (fun acc v =>
    let ms := (List.range 4).map fun c => pack8 (v.map (mul4 c))
    acc.flatMap fun w => ms.map (w ^^^ ·)) [0]

/-- `∑_{j<n} 2^{8j}`. -/
def low (n : ℕ) : ℕ := pack8 (List.replicate n 1)

/-- Each group's site mask and place value (mixed radix `dims + 1`). -/
def groupTerms : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | off, pl, d :: ds =>
    (pack8 (List.replicate off 0 ++ List.replicate d 1), pl) :: groupTerms (off + d) (pl * (d + 1)) ds

/-- The profile code of a packed word. -/
def codeAux (sh lo nz : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | m :: ms, s => codeAux sh lo nz ms (Nat.add s (Nat.mul (Nat.land (Nat.shiftRight (Nat.mul (Nat.land nz m.1) lo) sh) 255) m.2))

def code (n lo : ℕ) (gt : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  codeAux (8 * (n - 1)) lo (Nat.land (Nat.lor x (Nat.shiftRight x 1)) lo) gt 0

/-- The packed histogram of the profiles of `rep + U`. -/
def histAux (B n lo : ℕ) (gt : List (ℕ × ℕ)) (rep : ℕ) : List ℕ → ℕ → ℕ
  | [], h => h
  | w :: ws, h => histAux B n lo gt rep ws (Nat.add h (Nat.shiftLeft 1 (Nat.mul B (code n lo gt (Nat.xor rep w)))))

def hist (B n lo : ℕ) (gt : List (ℕ × ℕ)) (words : List ℕ) (rep : ℕ) : ℕ :=
  histAux B n lo gt rep words 0

/-- The mixed-radix code of a key. -/
def keyCode : List ℕ → List ℕ → ℕ
  | d :: ds, u :: us => u + (d + 1) * keyCode ds us
  | _, _ => 0

/-- The packed histogram of type `t` of a part. -/
def typeHist (B : ℕ) (p : Part) (t : ℕ) : ℕ :=
  (p.keys.zip p.counts).foldl (fun h x => h + (x.2.getD t 0 <<< (B * keyCode p.dims x.1))) 0

/-- `fam` is triangular on `piv`: vector `a` is one at `piv[a]`, later ones zero there. -/
def triangular : List (List ℕ) → List ℕ → Bool
  | v :: vs, c :: cs => v.getD c 0 == 1 && vs.all (fun w => w.getD c 0 == 0) && triangular vs cs
  | [], [] => true
  | _, _ => false

structure Data where
  dims : List ℕ
  rows : List (List ℕ)
  reps : List (List ℕ)
  pivots : List ℕ
  deriving Repr

/-- Bits a histogram field. -/
def fieldBits : ℕ := 16

/-- The packed histograms of the part's types. -/
def typeHists (p : Part) : List ℕ := (List.range (ntypes p)).map (typeHist fieldBits p)

/-- The checks on a design and the part describing its cosets, except the profiles. -/
def shapeOK (dd : Data) (p : Part) : Bool :=
  let n := sumN dd.dims
  let k := dd.rows.length
  decide (0 < n) && decide (4 ^ k < 2 ^ fieldBits) &&
  (dd.rows ++ dd.reps).all (fun v => v.length == n && v.all (· < 4)) &&
  dd.reps.length + 2 * k == n &&
  triangular (dd.rows ++ dd.reps) dd.pivots && dd.pivots.all (· < n) &&
  dd.rows.all (fun a => dd.rows.all fun b => inner4 a b == 0) &&
  dd.rows.all (fun a => dd.reps.all fun b => inner4 a b == 0) &&
  p.dims == dd.dims && decide (n < 256) && p.keys.all (keyOK p.dims) &&
  decide (p.keys.map (keyCode p.dims)).Nodup &&
  p.counts.all (fun cs => cs.all (· < 2 ^ fieldBits))

/-- The coset of the representative `rep` has the profile of a type of `p`. -/
def repOK (dd : Data) (p : Part) (rep : ℕ) : Bool :=
  let n := sumN dd.dims
  (typeHists p).contains (hist fieldBits n (low n) (groupTerms 0 1 dd.dims) (combos dd.rows) rep)

/-- The representatives with index in `[lo, hi)`. -/
def repsOK (dd : Data) (p : Part) (lo hi : ℕ) : Bool :=
  (((combos dd.reps).drop lo).take (hi - lo)).all (repOK dd p)

def designOK (dd : Data) (p : Part) : Bool :=
  shapeOK dd p && repsOK dd p 0 (4 ^ dd.reps.length)

end Bound27.Design
