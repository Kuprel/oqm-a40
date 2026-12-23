import Bound27.Factor
import Bound27.Tetrads

/-!
# The induction on length

`SmallBound N` and `ReducedBound N` are what the systems prove at each length
(`Small.lean`, `Layout.lean` and the case trees, with the kernel-checked data).
`main_of` reduces every self-dual code of length at most 28 to them: a code
with a self-dual factor on two, six or eight sites splits, and the factor away
from the root only multiplies the target by a nonnegative enumerator.
-/

namespace Bound27
open Theory.HermitianCode

/-- Every code of length `N` that has no weight-two word (or `N = 2`). -/
def SmallBound (N : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D], SelfDual D →
    (N = 2 ∨ ∀ x ∈ D, weight x ≠ 2) → Fintype.card ι = N →
    ∀ (root : ι) sg k, k < N / 2 → 0 ≤ Lcode D root N sg k

/-- Every reduced code of length `N`. -/
def ReducedBound (N : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D], SelfDual D → Reduced D →
    Fintype.card ι = N → ∀ (root : ι) sg k, k < N / 2 → 0 ≤ Lcode D root N sg k

/-- The induction behind `main_of`, over all lengths `n ≤ 28`. -/
private theorem main_aux (hs : ∀ N ≤ 10, SmallBound N)
    (hr : ∀ N, 12 ≤ N → N ≤ 28 → ReducedBound N) (sg : Bool) {t : ℝ} (ht : 7 * t^2 ≤ 1) :
    ∀ n, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D], SelfDual D →
      Fintype.card ι = n → n ≤ 28 → ∀ root : ι, 0 ≤ target D root (if sg then 1 else -1) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ D _ hD hn h28 root
  have hpos : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨root⟩
  have heven : 2 * Module.finrank Letter D = n := hn ▸ hD.half
  -- a self-dual piece away from the root splits off
  have piece_off : ∀ T : Finset ι, root ∉ T →
      2 * Module.finrank Letter (supported D T) = T.card → 0 < T.card →
      0 ≤ target D root (if sg then 1 else -1) t := by
    intro T hT hTd hTpos
    let _ : Fintype (supported D T) := Fintype.ofFinite _
    let _ : Fintype (restrictCode D T) := Fintype.ofFinite _
    obtain ⟨hsd, he⟩ := target_factor D hD root T hT hTd (if sg then 1 else -1) t
    rw [he]
    have hle : T.card ≤ n := hn ▸ Finset.card_le_univ T
    have hcard : Fintype.card {i // i ∉ T} = n - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hn]
    have hiso : Isotropic (supported D T) := fun u hu v hv =>
      hD.iso u (mem_supported'.mp hu).1 v (mem_supported'.mp hv).1
    refine mul_nonneg (wEval_nonneg _ hiso (by nlinarith [sq_nonneg t])) ?_
    exact ih (n - T.card) (by omega) (restrictCode D T) hsd hcard (by omega) ⟨root, hT⟩
  -- any nonempty proper self-dual piece splits off (or its complement does)
  have piece : ∀ S : Finset ι, 2 * Module.finrank Letter (supported D S) = S.card →
      0 < S.card → S.card < n → 0 ≤ target D root (if sg then 1 else -1) t := by
    intro S hSd hSpos hlt
    by_cases hrS : root ∈ S
    · refine piece_off Sᶜ (by simpa using hrS) (factor_compl D hD S hSd) ?_
      rw [Finset.card_compl, hn]
      omega
    · exact piece_off S hrS hSd hSpos
  by_cases hA : (∃ x ∈ D, weight x = 2) ∧ n ≠ 2
  · obtain ⟨⟨x, hx, hw⟩, hn2⟩ := hA
    have hc : (supp x).card = 2 := by rw [show (supp x).card = weight x from rfl, hw]
    exact piece (supp x) (pair_factor D hD hx hw) (by omega) (by omega)
  have hB : n = 2 ∨ ∀ x ∈ D, weight x ≠ 2 := by
    by_cases h2 : n = 2
    · exact Or.inl h2
    · exact Or.inr fun x hx hw => hA ⟨⟨x, hx, hw⟩, h2⟩
  by_cases h10 : n ≤ 10
  · subst hn
    exact target_of_lcode D hD root sg (fun k hk => hs _ h10 D hD hB rfl root sg k hk) ht
  have h12 : 12 ≤ n := by omega
  have hno2 : ∀ x ∈ D, weight x ≠ 2 := hB.resolve_left (by omega)
  by_cases h6 : ∃ S : Finset ι, S.card = 6 ∧ 3 ≤ Module.finrank Letter (supported D S)
  · obtain ⟨S, hS, h3⟩ := h6
    exact piece S (half_factor D hD S (k := 3) hS h3) (by omega) (by omega)
  by_cases h8 : ∃ S : Finset ι, S.card = 8 ∧ 4 ≤ Module.finrank Letter (supported D S)
  · obtain ⟨S, hS, h4⟩ := h8
    exact piece S (half_factor D hD S (k := 4) hS h4) (by omega) (by omega)
  have hred : Reduced D :=
    ⟨hD.iso, hno2, fun S hS => by by_contra hc; exact h6 ⟨S, hS, by omega⟩,
      fun S hS => by by_contra hc; exact h8 ⟨S, hS, by omega⟩⟩
  subst hn
  exact target_of_lcode D hD root sg (fun k hk => hr _ h12 h28 D hD hred rfl root sg k hk) ht

/-- **The bound for every length up to 28**, from the bounds for small lengths and for
reduced codes. -/
theorem main_of (hs : ∀ N ≤ 10, SmallBound N) (hr : ∀ N, 12 ≤ N → N ≤ 28 → ReducedBound N)
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D] (hD : SelfDual D)
    (hN : Fintype.card ι ≤ 28) (root : ι) (sg : Bool) {t : ℝ} (ht : 7 * t^2 ≤ 1) :
    0 ≤ target D root (if sg then 1 else -1) t := by
  exact main_aux hs hr sg ht _ D hD rfl hN root

end Bound27
