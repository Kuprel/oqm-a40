import Bound27.PartsAux

/-!
# Least words of the cosets of `D₄`, `D₆` and `E₅`

The finite part of Facts 2 and 3 (`normal_form` in `SixWords.lean`): a word `y` on the
standard sites of a block, orthogonal to the block code, of weight between one and five
and of least weight in its coset, is the image of a fixed vector under a monomial
symmetry of the block code.

The symmetries are listed in tables (`sxD4`, `sxD6`, `sxE5`), one entry per such `y`:
the images of the standard sites, the scales and the fixed vector, as letter codes
`0, 1, 2, 3` for `0, 1, ω, ω²`. The kernel checks that every entry is a symmetry and that
every such `y` is covered.
-/

namespace Bound27
open Theory.HermitianCode

/-- A letter from its code `0, 1, ω, ω²` (the same as `codeLetter`). -/
def sxL (a : ℕ) : Letter := ofNat4 ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩

/-- An entry of a table: the images of the standard sites, the scales, the fixed vector. -/
abbrev SxEntry := List ℕ × List ℕ × List ℕ

def sxSite {n : ℕ} (m : SxEntry) (j : Fin n) : Fin n :=
  ⟨m.1.getD j.val 0 % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

def sxScale {n : ℕ} (m : SxEntry) (j : Fin n) : Letter := sxL (m.2.1.getD j.val 0)

def sxRep {n : ℕ} (m : SxEntry) (j : Fin n) : Letter := sxL (m.2.2.getD j.val 0)

/-- The monomial map of an entry (as `Embed.toLin`). -/
def sxMap {n : ℕ} (m : SxEntry) (u : Fin n → Letter) : Fin n → Letter :=
  fun i => ∑ j, if sxSite m j = i then sxScale m j * u j else 0

/-- The entry is a monomial map: injective on the sites, with nonzero scales. -/
def sxValid (n : ℕ) (m : SxEntry) : Prop :=
  Function.Injective (sxSite (n := n) m) ∧ ∀ j : Fin n, sxScale m j ≠ 0

instance (n : ℕ) (m : SxEntry) : Decidable (sxValid n m) := by
  unfold sxValid; infer_instance

def sxE {n : ℕ} (m : SxEntry) (h : sxValid n m) : Embed n (Fin n) :=
  ⟨sxSite m, h.1, sxScale m, h.2⟩

theorem sxE_toLin {n : ℕ} (m : SxEntry) (h : sxValid n m) (u : Fin n → Letter) :
    (sxE m h).toLin u = sxMap m u := rfl

/-- From a covering entry of a table of symmetries to a symmetry. -/
theorem sx_witness {n : ℕ} {U : Code (Fin n)} {tab : List SxEntry}
    (hval : ∀ m ∈ tab, sxValid n m)
    (hsym : ∀ m (hm : m ∈ tab), (sxE m (hval m hm)).image U ≤ U) {y : Fin n → Letter}
    (hy : ∃ m ∈ tab, ∀ j, y (sxSite m j) = sxScale m j * sxRep m j) :
    ∃ m ∈ tab, ∃ f : Embed n (Fin n), f.image U ≤ U ∧
      ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0) := by
  obtain ⟨m, hm, h⟩ := hy
  exact ⟨m, hm, sxE m (hval m hm), hsym m hm, h⟩

/-! ## The tables -/

def sxD4 : List (List ℕ × List ℕ × List ℕ) := [
  ([2, 3, 0, 1], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([2, 3, 0, 1], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([2, 3, 0, 1], [3, 3, 3, 3], [1, 1, 0, 0]),
  ([1, 3, 0, 2], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([1, 2, 0, 3], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([1, 2, 3, 0], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([1, 3, 2, 0], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([1, 3, 0, 2], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([1, 3, 2, 0], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([1, 2, 0, 3], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([1, 2, 3, 0], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([1, 3, 0, 2], [3, 3, 3, 3], [1, 1, 0, 0]),
  ([1, 2, 3, 0], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([1, 3, 2, 0], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([1, 2, 0, 3], [3, 3, 3, 3], [1, 1, 0, 0]),
  ([0, 3, 1, 2], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([0, 2, 1, 3], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([0, 2, 3, 1], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 3, 2, 1], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [1, 1, 1, 1], [1, 1, 0, 0]),
  ([0, 1, 3, 2], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 3, 1, 2], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 2, 1, 3], [1, 1, 1, 1], [1, 2, 3, 0]),
  ([0, 3, 1, 2], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([0, 3, 2, 1], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 2, 1, 3], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([0, 2, 3, 1], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 3, 1, 2], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 2, 1, 3], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [2, 2, 2, 2], [1, 1, 0, 0]),
  ([0, 1, 3, 2], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [2, 2, 2, 2], [1, 2, 3, 0]),
  ([0, 3, 1, 2], [3, 3, 3, 3], [1, 1, 0, 0]),
  ([0, 2, 3, 1], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 3, 2, 1], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 2, 1, 3], [3, 3, 3, 3], [1, 1, 0, 0]),
  ([0, 1, 3, 2], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 3, 1, 2], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 2, 1, 3], [3, 3, 3, 3], [1, 2, 3, 0]),
  ([0, 1, 2, 3], [3, 3, 3, 3], [1, 1, 0, 0])]

def sxD6 : List (List ℕ × List ℕ × List ℕ) := [
  ([4, 5, 0, 1, 2, 3], [1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0]),
  ([4, 5, 0, 1, 2, 3], [2, 2, 2, 2, 2, 2], [1, 1, 0, 0, 0, 0]),
  ([4, 5, 0, 1, 2, 3], [3, 3, 3, 3, 3, 3], [1, 1, 0, 0, 0, 0]),
  ([2, 3, 0, 1, 4, 5], [1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0]),
  ([2, 3, 0, 1, 4, 5], [2, 2, 2, 2, 2, 2], [1, 1, 0, 0, 0, 0]),
  ([2, 3, 0, 1, 4, 5], [3, 3, 3, 3, 3, 3], [1, 1, 0, 0, 0, 0]),
  ([0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 2, 3], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 2, 3], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 3, 2], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 3, 2], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 2, 3], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 2, 3], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 3, 2], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 3, 2], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 2, 3], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 2, 3], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 0, 1, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 0, 1, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 0, 1, 3, 2], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 0, 1, 3, 2], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 2, 3], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 2, 3], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 3, 2], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 3, 2], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0]),
  ([0, 1, 2, 3, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 2, 3], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 2, 3], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 3, 2], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [2, 2, 2, 2, 2, 2], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 3, 2], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2], [1, 1, 0, 0, 0, 0]),
  ([0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 2, 3], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 2, 3], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([2, 3, 1, 0, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 4, 5], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([3, 2, 1, 0, 5, 4], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([4, 5, 1, 0, 3, 2], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([5, 4, 1, 0, 3, 2], [3, 3, 3, 3, 3, 3], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [3, 3, 3, 3, 3, 3], [0, 1, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 4, 5], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 3, 2, 5, 4], [2, 2, 2, 2, 2, 2], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 2, 3, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 4, 5], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([1, 0, 3, 2, 5, 4], [1, 1, 1, 1, 1, 1], [2, 3, 0, 1, 0, 1]),
  ([0, 1, 2, 3, 4, 5], [3, 3, 3, 3, 3, 3], [1, 1, 0, 0, 0, 0])]

def sxE5 : List (List ℕ × List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4], [1, 1, 1, 1, 1], [0, 0, 1, 1, 1]),
  ([0, 1, 2, 3, 4], [2, 2, 2, 2, 2], [0, 0, 1, 1, 1]),
  ([0, 1, 2, 3, 4], [3, 3, 3, 3, 3], [0, 0, 1, 1, 1]),
  ([0, 2, 1, 4, 3], [2, 3, 1, 3, 1], [0, 0, 1, 1, 1]),
  ([0, 3, 1, 2, 4], [1, 1, 1, 1, 2], [0, 0, 1, 1, 1]),
  ([0, 4, 1, 3, 2], [3, 2, 1, 2, 3], [0, 0, 1, 1, 1]),
  ([0, 2, 1, 4, 3], [3, 1, 2, 1, 2], [0, 0, 1, 1, 1]),
  ([0, 4, 1, 3, 2], [1, 3, 2, 3, 1], [0, 0, 1, 1, 1]),
  ([0, 3, 1, 2, 4], [2, 2, 2, 2, 3], [0, 0, 1, 1, 1]),
  ([0, 2, 1, 4, 3], [1, 2, 3, 2, 3], [0, 0, 1, 1, 1]),
  ([0, 4, 1, 3, 2], [2, 1, 3, 1, 2], [0, 0, 1, 1, 1]),
  ([0, 3, 1, 2, 4], [3, 3, 3, 3, 1], [0, 0, 1, 1, 1]),
  ([1, 2, 0, 3, 4], [1, 1, 1, 1, 2], [0, 0, 1, 1, 1]),
  ([1, 3, 0, 4, 2], [2, 3, 1, 3, 1], [0, 0, 1, 1, 1]),
  ([1, 4, 0, 2, 3], [3, 2, 1, 2, 3], [0, 0, 1, 1, 1]),
  ([2, 3, 0, 1, 4], [1, 1, 1, 1, 1], [0, 0, 1, 1, 1]),
  ([3, 4, 0, 1, 2], [3, 3, 1, 2, 3], [0, 0, 1, 1, 1]),
  ([2, 4, 0, 3, 1], [3, 1, 1, 2, 3], [0, 0, 1, 1, 1]),
  ([1, 2, 0, 3, 4], [2, 2, 2, 2, 3], [0, 0, 1, 1, 1]),
  ([1, 3, 0, 4, 2], [3, 1, 2, 1, 2], [0, 0, 1, 1, 1]),
  ([1, 4, 0, 2, 3], [1, 3, 2, 3, 1], [0, 0, 1, 1, 1]),
  ([2, 4, 0, 3, 1], [1, 2, 2, 3, 1], [0, 0, 1, 1, 1]),
  ([2, 3, 0, 1, 4], [2, 2, 2, 2, 2], [0, 0, 1, 1, 1]),
  ([3, 4, 0, 1, 2], [1, 1, 2, 3, 1], [0, 0, 1, 1, 1]),
  ([1, 2, 0, 3, 4], [3, 3, 3, 3, 1], [0, 0, 1, 1, 1]),
  ([1, 4, 0, 2, 3], [2, 1, 3, 1, 2], [0, 0, 1, 1, 1]),
  ([1, 3, 0, 4, 2], [1, 2, 3, 2, 3], [0, 0, 1, 1, 1]),
  ([3, 4, 0, 1, 2], [2, 2, 3, 1, 2], [0, 0, 1, 1, 1]),
  ([2, 4, 0, 3, 1], [2, 3, 3, 1, 2], [0, 0, 1, 1, 1]),
  ([2, 3, 0, 1, 4], [3, 3, 3, 3, 3], [0, 0, 1, 1, 1])]

/-! ## `D₄` and `D₆` -/

/-- The linear conditions of `D_{2k}`, decidable. -/
def sxDOK (k : ℕ) (u : Fin (2*k) → Letter) : Prop :=
  (∀ p : Fin k, u (fstSite p) = u (sndSite p)) ∧ ∑ p, u (fstSite p) = 0

instance (k : ℕ) (u : Fin (2*k) → Letter) : Decidable (sxDOK k u) := by
  unfold sxDOK; infer_instance

theorem sx_dsym {k : ℕ} (f : Embed (2*k) (Fin (2*k)))
    (h : ∀ j ∈ Finset.Icc 1 (k-1), sxDOK k (f.toLin (dRow k j))) :
    f.image (dCode k) ≤ dCode k := by
  unfold Embed.image dCode
  rw [Submodule.map_span_le]
  intro u hu
  rw [Finset.coe_image] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  obtain ⟨h1, h2⟩ := h j hj
  exact mem_dCode_of _ h1 h2

/-- A word orthogonal to `D_{2k}` has constant pair sums. -/
theorem sx_orth_pairWord {k : ℕ} (hk : 0 < k) {y : Fin (2*k) → Letter} (hy : Orth (dCode k) y) :
    y = cosetPairWord k (y (fstSite ⟨0, hk⟩) + y (sndSite ⟨0, hk⟩)) (fun p => y (fstSite p)) := by
  funext i
  have hp : i.val / 2 < k := by omega
  rcases Nat.even_or_odd' i.val with ⟨q, hq | hq⟩
  · obtain ⟨p, rfl⟩ : ∃ p : Fin k, i = fstSite p :=
      ⟨⟨i.val / 2, hp⟩, Fin.ext (by simp only [fstSite]; omega)⟩
    rw [pairWord_fst]
  · obtain ⟨p, rfl⟩ : ∃ p : Fin k, i = sndSite p :=
      ⟨⟨i.val / 2, hp⟩, Fin.ext (by simp only [sndSite]; omega)⟩
    rw [pairWord_snd, pair_sum_of_orth hy hk]

theorem sxD4_ok : ∀ m ∈ sxD4, sxValid (2*2) m ∧
    ∀ j ∈ Finset.Icc 1 (2-1), sxDOK 2 (sxMap m (dRow 2 j)) := by
  decide +kernel

theorem sxD6_ok : ∀ m ∈ sxD6, sxValid (2*3) m ∧
    ∀ j ∈ Finset.Icc 1 (3-1), sxDOK 3 (sxMap m (dRow 3 j)) := by
  decide +kernel

theorem sxD4_key : ∀ a b d : Letter,
    1 ≤ weight (cosetPairWord 2 d ![a, b]) → weight (cosetPairWord 2 d ![a, b]) ≤ 5 →
    (∀ s : Letter, weight (cosetPairWord 2 d ![a, b]) ≤
      weight (cosetPairWord 2 d ![a, b] + s • dRow 2 1)) →
    ∃ m ∈ sxD4, ∀ j, cosetPairWord 2 d ![a, b] (sxSite m j) = sxScale m j * sxRep m j := by
  decide +kernel

theorem sxD6_key : ∀ a b c d : Letter,
    1 ≤ weight (cosetPairWord 3 d ![a, b, c]) → weight (cosetPairWord 3 d ![a, b, c]) ≤ 5 →
    (∀ s t : Letter, weight (cosetPairWord 3 d ![a, b, c]) ≤
      weight (cosetPairWord 3 d ![a, b, c] + (s • dRow 3 1 + t • dRow 3 2))) →
    ∃ m ∈ sxD6, ∀ j, cosetPairWord 3 d ![a, b, c] (sxSite m j) = sxScale m j * sxRep m j := by
  decide +kernel

theorem sxD4_nf {y : Fin (2*2) → Letter} (hy : Orth (dCode 2) y) (h1 : 1 ≤ weight y)
    (h5 : weight y ≤ 5) (hl : ∀ u ∈ dCode 2, weight y ≤ weight (y + u)) :
    ∃ m ∈ sxD4, ∃ f : Embed (2*2) (Fin (2*2)), f.image (dCode 2) ≤ dCode 2 ∧
      ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0) := by
  refine sx_witness (fun m hm => (sxD4_ok m hm).1)
    (fun m hm => sx_dsym _ fun j hj => (sxD4_ok m hm).2 j hj) ?_
  have hy' := sx_orth_pairWord (by norm_num) hy
  have hx : (fun p : Fin 2 => y (fstSite p)) = ![y (fstSite 0), y (fstSite 1)] := by
    funext p; fin_cases p <;> rfl
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, y = cosetPairWord 2 d ![a, b] :=
    ⟨_, _, _, hy'.trans (by rw [hx])⟩
  exact sxD4_key a b d h1 h5 fun s => hl _ (Submodule.smul_mem _ s (dRow_mem_icc (by decide)))

theorem sxD6_nf {y : Fin (2*3) → Letter} (hy : Orth (dCode 3) y) (h1 : 1 ≤ weight y)
    (h5 : weight y ≤ 5) (hl : ∀ u ∈ dCode 3, weight y ≤ weight (y + u)) :
    ∃ m ∈ sxD6, ∃ f : Embed (2*3) (Fin (2*3)), f.image (dCode 3) ≤ dCode 3 ∧
      ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0) := by
  refine sx_witness (fun m hm => (sxD6_ok m hm).1)
    (fun m hm => sx_dsym _ fun j hj => (sxD6_ok m hm).2 j hj) ?_
  have hy' := sx_orth_pairWord (by norm_num) hy
  have hx : (fun p : Fin 3 => y (fstSite p)) =
      ![y (fstSite 0), y (fstSite 1), y (fstSite 2)] := by
    funext p; fin_cases p <;> rfl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = cosetPairWord 3 d ![a, b, c] :=
    ⟨_, _, _, _, hy'.trans (by rw [hx])⟩
  exact sxD6_key a b c d h1 h5 fun s t => hl _ (Submodule.add_mem _
    (Submodule.smul_mem _ s (dRow_mem_icc (by decide)))
    (Submodule.smul_mem _ t (dRow_mem_icc (by decide))))

/-! ## `E₅` -/

theorem sxE5_ok : ∀ m ∈ sxE5, sxValid 5 m ∧ ∀ b : Fin 2, sxMap m (e5r b) ∈ list5 := by
  decide +kernel

/-- The words orthogonal to `E₅`, by their entries at sites `1, 2, 3`. -/
def sxE5v (b c d : Letter) : Fin 5 → Letter :=
  ![b + c + d, b, c, d, b + ⟨1, 1⟩ * c + ⟨0, 1⟩ * d]

theorem sxE5_key : ∀ b c d : Letter,
    1 ≤ weight (sxE5v b c d) → weight (sxE5v b c d) ≤ 5 →
    (∀ u ∈ list5, weight (sxE5v b c d) ≤ weight (sxE5v b c d + u)) →
    ∃ m ∈ sxE5, ∀ j, sxE5v b c d (sxSite m j) = sxScale m j * sxRep m j := by
  decide +kernel

theorem sxE5_param {v : Fin 5 → Letter} (hv : Orth e5Code v) : v = sxE5v (v 1) (v 2) (v 3) := by
  have h1 := hv r5a (by rw [e5Code_eq_span2]; exact Submodule.subset_span (by simp))
  have h2 := hv r5b (by rw [e5Code_eq_span2]; exact Submodule.subset_span (by simp))
  have i1 : ∀ v : Fin 5 → Letter, inner r5a v = v 0 + v 1 + v 2 + v 3 := by
    intro v
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_five]
    simp [r5a, ofNat4]
  have i2 : ∀ v : Fin 5 → Letter,
      inner r5b v = v 1 + ⟨1, 1⟩ * v 2 + ⟨0, 1⟩ * v 3 + v 4 := by
    intro v
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_five]
    have s2 : (⟨0, 1⟩ : Letter) ^ 2 = ⟨1, 1⟩ := by decide
    have s3 : (⟨1, 1⟩ : Letter) ^ 2 = ⟨0, 1⟩ := by decide
    simp [r5b, ofNat4, s2, s3]
  rw [i1] at h1
  rw [i2] at h2
  have e0 : v 0 = v 1 + v 2 + v 3 := eq_of_add_eq_zero' (by rw [← h1]; ring)
  have e4 : v 4 = v 1 + ⟨1, 1⟩ * v 2 + ⟨0, 1⟩ * v 3 :=
    eq_of_add_eq_zero' (by rw [← h2]; ring)
  funext i
  fin_cases i <;> simp [sxE5v, e0, e4]

theorem sxE5_nf {y : Fin 5 → Letter} (hy : Orth e5Code y) (h1 : 1 ≤ weight y)
    (h5 : weight y ≤ 5) (hl : ∀ u ∈ e5Code, weight y ≤ weight (y + u)) :
    ∃ m ∈ sxE5, ∃ f : Embed 5 (Fin 5), f.image e5Code ≤ e5Code ∧
      ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0) := by
  refine sx_witness (fun m hm => (sxE5_ok m hm).1) (fun m hm => ?_) ?_
  · rw [e5Code_eq]
    exact Embed.image_span_le _ fun b => by
      rw [← e5Code_eq, mem_list5, sxE_toLin]; exact (sxE5_ok m hm).2 b
  · obtain ⟨b, c, d, rfl⟩ : ∃ b c d, y = sxE5v b c d := ⟨_, _, _, sxE5_param hy⟩
    exact sxE5_key b c d h1 h5 fun u hu => hl u ((mem_list5 u).mpr hu)

end Bound27
