import Bound27.Basic

/-!
# The standard tetrad blocks and monomial embeddings

The generators follow `BLOCK` in `../bound27/designs.py`. Letters are
written `0,1,2,3` for `0, 1, ω, ω²`, as in the Python files.

* `D_{2k}`: sites `0,…,2k-1` in pairs `{2p, 2p+1}`; rows have ones on pair `0`
  and pair `j` for `j = 1,…,k-1`.
* `E₅`: rows `(1,1,1,1,0)` and `(0,1,ω,ω²,1)`.
* `E₇`: site `c-1` carries the bits of `c = 1,…,7`; one row per bit.

A local profile lists split weights with their counts. On a block the sites
are split into the root (site 0, when the block is marked as the root's
block) and the rest, so a split weight is a pair `[a, b]`.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-- `0, 1, ω, ω²`. -/
def ofNat4 : Fin 4 → Letter
  | 0 => 0
  | 1 => 1
  | 2 => ⟨0, 1⟩
  | 3 => ⟨1, 1⟩

/-- Row `j` of `D_{2k}`: ones on pairs `0` and `j`. -/
def dRow (k j : ℕ) : Fin (2*k) → Letter :=
  fun i => if i.val / 2 = 0 ∨ i.val / 2 = j then 1 else 0

noncomputable def dCode (k : ℕ) : Code (Fin (2*k)) :=
  Submodule.span Letter ((Finset.Icc 1 (k-1)).image (dRow k) : Set (Fin (2*k) → Letter))

def e5Rows : List (Fin 5 → Letter) :=
  [fun i => ofNat4 (![1,1,1,1,0] i), fun i => ofNat4 (![0,1,2,3,1] i)]

def e7Rows : List (Fin 7 → Letter) :=
  (List.range 3).map fun b => fun i => if ((i.val + 1) >>> b) % 2 = 1 then 1 else 0

noncomputable def e5Code : Code (Fin 5) := Submodule.span Letter {x | x ∈ e5Rows}
noncomputable def e7Code : Code (Fin 7) := Submodule.span Letter {x | x ∈ e7Rows}

/-- The all-one word on `n` sites (a weight-six word scaled to one, `w6`). -/
def ones (n : ℕ) : Fin n → Letter := fun _ => 1

noncomputable def lineCode (n : ℕ) : Code (Fin n) := Submodule.span Letter {ones n}

inductive BlockType
  | d (k : ℕ)
  | e5
  | e7
  deriving DecidableEq, Repr

namespace BlockType

def size : BlockType → ℕ
  | d k => 2*k
  | e5 => 5
  | e7 => 7

/-- `D_{2k}` needs `k ≥ 2`. -/
def Valid : BlockType → Prop
  | d k => 2 ≤ k
  | _ => True

noncomputable def code : (t : BlockType) → Code (Fin t.size)
  | d k => dCode k
  | e5 => e5Code
  | e7 => e7Code

/-- Number of tetrads (one-dimensional spans of weight-four words). -/
def lines : BlockType → ℕ
  | d k => k*(k-1)/2
  | e5 => 5
  | e7 => 7

end BlockType

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The words of `C` that vanish outside `S`. -/
def supported (C : Code ι) (S : Finset ι) : Code ι :=
  C ⊓ { carrier := {x | ∀ i ∉ S, x i = 0}
        add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
        zero_mem' := by intro i _; rfl
        smul_mem' := by intro a x hx i hi; simp [hx i hi] }

/-- Nonzero entries of a word. -/
def supp (x : ι → Letter) : Finset ι := univ.filter fun i => x i ≠ 0

end

/-- Standard sites `Fin n` placed injectively in `ι`, each scaled by a nonzero letter. -/
structure Embed (n : ℕ) (ι : Type*) where
  site : Fin n → ι
  inj : Function.Injective site
  scale : Fin n → Letter
  scale_ne : ∀ i, scale i ≠ 0

namespace Embed
variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- Extend a word on the standard sites by zero. -/
def toLin (e : Embed n ι) : (Fin n → Letter) →ₗ[Letter] (ι → Letter) where
  toFun x j := ∑ i, if e.site i = j then e.scale i * x i else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_add]
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- The image of a standard code. -/
noncomputable def image (e : Embed n ι) (U : Code (Fin n)) : Code ι := U.map e.toLin

end Embed

/-! ## Local profiles -/

/-- A local profile: split weights with their counts. -/
abbrev Profile := List (List ℕ × ℕ)

def Profile.get (P : Profile) (w : List ℕ) : ℕ :=
  ((P.filter fun e => e.1 == w).map Prod.snd).sum

/-- On a block, group 0 is the root (site 0) when `mark`, and group 1 is the rest. -/
def markGroups (n : ℕ) (mark : Bool) : Fin n → Fin 2 :=
  fun i => if mark ∧ i.val = 0 then 0 else 1

/-- Number of words of the coset `v + U` with split weight `w`. -/
noncomputable def cosetCount {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (U : Code ι) (g : ι → Fin b) (v : ι → Letter) (w : Fin b → ℕ) : ℕ :=
  by classical exact (univ.filter fun u : U => profile g (v + u.val) = w).card

/-- `v` is orthogonal to every word of `U`. -/
def Orth {ι : Type*} [Fintype ι] (U : Code ι) (v : ι → Letter) : Prop := ∀ u ∈ U, inner u v = 0

end Bound27
