import Bound27.Basic

/-!
# The split MacWilliams identity

For a Hermitian self-dual code `C ⊆ 𝔽₄^ι` and a grouping `g : ι → Fin b`,
the number of words of `C` with split weight `j` is
`2^(-n) ∑_{x ∈ C} ∏_i K_{j i}(profile g x i)`, with quaternary Krawtchouk
numbers on the group sizes.

The proof sums the additive character `chi ∘ inner` twice. Over the code it
detects the dual, which is the code itself. Over the words of a fixed split
weight it factors into the groups.

The counting lemma `sum_splitSets_prod_ite` (sets of prescribed split size,
`splitSets`) is also used by `Positivity.lean`, which imports this file.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-! ### Counting subsets of a group -/

section Counting
variable {ι : Type*} [DecidableEq ι]

/-- The `r`-subsets of `G` that contain exactly `a` elements satisfying `p`. -/
theorem card_filter_fiber (G : Finset ι) (p : ι → Prop) [DecidablePred p] {r a : ℕ}
    (ha : a ≤ r) :
    ((G.powersetCard r).filter fun U => (U.filter p).card = a).card =
      (G.filter p).card.choose a * (G.card - (G.filter p).card).choose (r - a) := by
  have hG := card_filter_add_card_filter_not (s := G) p
  rw [show G.card - (G.filter p).card = (G.filter (fun k => ¬ p k)).card by omega,
    ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun U => (U.filter p, U.filter (fun k => ¬ p k))) (fun V => V.1 ∪ V.2)
    ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU
    obtain ⟨⟨hUG, hUr⟩, hUa⟩ := hU
    have hU' := card_filter_add_card_filter_not (s := U) p
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨filter_subset_filter _ hUG, hUa⟩, filter_subset_filter _ hUG, by omega⟩
  · rintro ⟨V, W⟩ hVW
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hVW
    obtain ⟨⟨hV, hVa⟩, hW, hWr⟩ := hVW
    have hVp : ∀ k ∈ V, p k := fun k hk => (mem_filter.mp (hV hk)).2
    have hWp : ∀ k ∈ W, ¬ p k := fun k hk => (mem_filter.mp (hW hk)).2
    have hd : Disjoint V W := disjoint_left.mpr fun k hk hk' => hWp k hk' (hVp k hk)
    have hf : (V ∪ W).filter p = V := by
      ext k
      simp only [mem_filter, mem_union]
      grind
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hV.trans (filter_subset _ _)) (hW.trans (filter_subset _ _)), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hd]
      omega
    · rw [hf, hVa]
  · intro U _
    exact filter_union_filter_not_eq p U
  · rintro ⟨V, W⟩ hVW
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hVW
    obtain ⟨⟨hV, -⟩, hW, -⟩ := hVW
    have hVp : ∀ k ∈ V, p k := fun k hk => (mem_filter.mp (hV hk)).2
    have hWp : ∀ k ∈ W, ¬ p k := fun k hk => (mem_filter.mp (hW hk)).2
    simp only [Prod.mk.injEq]
    constructor <;> ext k <;> simp only [mem_filter, mem_union] <;> grind

/-- A product over an `r`-subset of `G`, with factor `u` on `p` and `v` off `p`,
summed over all such subsets. -/
theorem sum_powersetCard_prod_ite {R : Type*} [CommRing R] (G : Finset ι) (p : ι → Prop)
    [DecidablePred p] (r : ℕ) (u v : R) :
    ∑ U ∈ G.powersetCard r, ∏ k ∈ U, (if p k then u else v) =
      ∑ a ∈ range (r+1), u^a * v^(r-a) *
        (((G.filter p).card.choose a : R) * ((G.card - (G.filter p).card).choose (r-a) : R)) := by
  have maps : ∀ U ∈ G.powersetCard r, (U.filter p).card ∈ range (r+1) := by
    intro U hU
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (mem_powersetCard.mp hU).2)
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a ha => ?_
  have har : a ≤ r := Nat.le_of_lt_succ (mem_range.mp ha)
  calc
    _ = ∑ U ∈ (G.powersetCard r).filter (fun U => (U.filter p).card = a), u^a * v^(r-a) := by
      refine sum_congr rfl fun U hU => ?_
      obtain ⟨hU, hUa⟩ := mem_filter.mp hU
      have hU' := card_filter_add_card_filter_not (s := U) p
      have hr := (mem_powersetCard.mp hU).2
      rw [prod_ite, prod_const, prod_const, hUa,
        show (U.filter (fun k => ¬ p k)).card = r - a by omega]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_filter_fiber G p har]
      push_cast
      ring

variable [Fintype ι] {b : ℕ}

/-- The sets with `j i` elements in group `i`, for every `i`. -/
def splitSets (g : ι → Fin b) (j : Fin b → ℕ) : Finset (Finset ι) :=
  univ.filter fun T => ∀ i, (T ∩ group g i).card = j i

omit [DecidableEq ι] in
theorem mem_group {g : ι → Fin b} {i : Fin b} {k : ι} : k ∈ group g i ↔ g k = i := by
  simp [group]

/-- A set with prescribed group sizes is a choice of one subset in every group. -/
theorem sum_splitSets {M : Type*} [CommRing M] (g : ι → Fin b) (j : Fin b → ℕ)
    (φ : Fin b → Finset ι → M) :
    ∑ T ∈ splitSets g j, ∏ i, φ i (T ∩ group g i) =
      ∏ i, ∑ U ∈ (group g i).powersetCard (j i), φ i U := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun T i => T ∩ group g i) (fun q => univ.filter fun k => k ∈ q (g k))
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [splitSets, mem_filter, mem_univ, true_and] at hT
    simp only [Fintype.mem_piFinset, mem_powersetCard]
    exact fun i => ⟨inter_subset_right, hT i⟩
  · intro q hq
    simp only [Fintype.mem_piFinset, mem_powersetCard] at hq
    have e : ∀ i, (univ.filter fun k => k ∈ q (g k)) ∩ group g i = q i := by
      intro i
      ext k
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_group]
      constructor
      · rintro ⟨hk, rfl⟩
        exact hk
      · intro hk
        have hg : g k = i := mem_group.mp ((hq i).1 hk)
        subst hg
        exact ⟨hk, rfl⟩
    simp only [splitSets, mem_filter, mem_univ, true_and, e]
    exact fun i => (hq i).2
  · intro T _
    ext k
    simp [mem_group]
  · intro q hq
    simp only [Fintype.mem_piFinset, mem_powersetCard] at hq
    funext i
    ext k
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_group]
    constructor
    · rintro ⟨hk, rfl⟩
      exact hk
    · intro hk
      have hg : g k = i := mem_group.mp ((hq i).1 hk)
      subst hg
      exact ⟨hk, rfl⟩
  · intro T _
    rfl

/-- A product over `T` splits into the groups. -/
theorem prod_inter_group {M : Type*} [CommMonoid M] (g : ι → Fin b) (T : Finset ι)
    (f : ι → M) : ∏ i, ∏ k ∈ T ∩ group g i, f k = ∏ k ∈ T, f k := by
  rw [← prod_fiberwise T g f]
  refine prod_congr rfl fun i _ => prod_congr ?_ fun _ _ => rfl
  ext k
  simp [mem_group]

/-- Summing a two-valued product over the sets of split size `j`. -/
theorem sum_splitSets_prod_ite {R : Type*} [CommRing R] (g : ι → Fin b) (j : Fin b → ℕ)
    (p : ι → Prop) [DecidablePred p] (u v : R) :
    ∑ T ∈ splitSets g j, ∏ k ∈ T, (if p k then u else v) =
      ∏ i, ∑ a ∈ range (j i + 1), u^a * v^(j i - a) *
        ((((group g i).filter p).card.choose a : R) *
          (((group g i).card - ((group g i).filter p).card).choose (j i - a) : R)) := by
  calc
    _ = ∑ T ∈ splitSets g j, ∏ i, ∏ k ∈ T ∩ group g i, (if p k then u else v) :=
      sum_congr rfl fun T _ => (prod_inter_group g T _).symm
    _ = _ := by
      rw [sum_splitSets g j (fun _ U => ∏ k ∈ U, if p k then u else v)]
      exact prod_congr rfl fun i _ => sum_powersetCard_prod_ite _ _ _ _ _

end Counting

/-! ### An integer additive character of `𝔽₄` -/

/-- The additive character `a ↦ (-1)^(tr a)`, which is `sign` with values in `ℤ`. -/
def chi (a : Letter) : ℤ := if a.re = 0 then 1 else -1

theorem chi_zero : chi 0 = 1 := by decide +kernel
theorem chi_one : chi 1 = -1 := by decide +kernel
theorem chi_add : ∀ a c : Letter, chi (a + c) = chi a * chi c := by decide +kernel

/-- The character summed over the nonzero letters, after scaling by `z^2`. -/
theorem chi_row : ∀ z : Letter,
    ∑ a ∈ univ.filter (fun a : Letter => a ≠ 0), chi (z^2 * a) = if z ≠ 0 then -1 else 3 := by
  decide +kernel

section Character
variable {ι : Type*}

theorem chi_sum (s : Finset ι) (f : ι → Letter) : chi (∑ k ∈ s, f k) = ∏ k ∈ s, chi (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert k s hk ih => rw [sum_insert hk, prod_insert hk, chi_add, ih]

variable [Fintype ι]

theorem chi_inner (x y : ι → Letter) : chi (inner x y) = ∏ k, chi (x k ^ 2 * y k) :=
  chi_sum _ _

variable {C : Code ι}

/-- In a self-dual code, every word orthogonal to the code lies in the code. -/
theorem SelfDual.mem_of_orth (h : SelfDual C) {y : ι → Letter}
    (hy : ∀ x ∈ C, inner x y = 0) : y ∈ C := by
  classical
  let B : LinearMap.BilinForm Letter (ι → Letter) := dotProductBilin Letter Letter
  have hn : B.Nondegenerate := by
    constructor
    · intro x e
      funext i
      have q : x ⬝ᵥ Pi.single i 1 = 0 := e (Pi.single i 1)
      simpa [dotProduct_single] using q
    · intro x e
      funext i
      have q : Pi.single i 1 ⬝ᵥ x = 0 := e (Pi.single i 1)
      simpa [single_dotProduct] using q
  let f : C → B.orthogonal C := fun x => ⟨fun i => x.val i ^ 2, by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro z hz
    change z ⬝ᵥ (fun i => x.val i ^ 2) = 0
    rw [dotProduct_comm]
    exact h.iso x.val x.property z hz⟩
  have inj : Function.Injective f := by
    intro x z e
    ext1
    funext i
    have p : x.val i ^ 2 = z.val i ^ 2 := congrFun (congrArg Subtype.val e) i
    rw [← fourth (x.val i), p, fourth]
  have hc : Fintype.card C = Fintype.card (B.orthogonal C) := by
    rw [Module.card_eq_pow_finrank (K:=Letter) (V:=C),
      Module.card_eq_pow_finrank (K:=Letter) (V:=B.orthogonal C),
      LinearMap.BilinForm.finrank_orthogonal hn, Module.finrank_pi]
    have := h.half
    congr 1
    omega
  have hy2 : (fun i => y i ^ 2) ∈ B.orthogonal C := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro z hz
    change z ⬝ᵥ (fun i => y i ^ 2) = 0
    rw [dotProduct_comm]
    change inner y z = 0
    rw [inner_flip, hy z hz]
    ring
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, hc⟩).2 ⟨_, hy2⟩
  have e : y = x.val := by
    funext i
    have p : x.val i ^ 2 = y i ^ 2 := congrFun (congrArg Subtype.val hx) i
    rw [← fourth (y i), ← p, fourth]
  rw [e]
  exact x.property

/-- Character orthogonality over a self-dual code. -/
theorem SelfDual.chi_sum_code [Fintype C] (h : SelfDual C) (y : ι → Letter)
    [Decidable (y ∈ C)] :
    ∑ x : C, chi (inner x.val y) = if y ∈ C then (Fintype.card C : ℤ) else 0 := by
  split
  · rename_i hy
    simp [h.iso _ (Subtype.property _) _ hy, chi_zero]
  · rename_i hy
    have hn : ¬ ∀ x ∈ C, inner x y = 0 := fun h' => hy (h.mem_of_orth h')
    push Not at hn
    obtain ⟨x₀, hx₀, hne⟩ := hn
    let c : C := ⟨((inner x₀ y)⁻¹)^2 • x₀, C.smul_mem _ hx₀⟩
    have hc : inner c.val y = 1 := by
      change inner (((inner x₀ y)⁻¹)^2 • x₀) y = 1
      rw [Theory.HermitianCode.inner_smul_left, fourth, inv_mul_cancel₀ hne]
    have hs : ∑ x : C, chi (inner x.val y) = - ∑ x : C, chi (inner x.val y) := by
      calc
        _ = ∑ x : C, chi (inner (x + c).val y) :=
          (Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl).symm
        _ = _ := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [Submodule.coe_add, Theory.HermitianCode.inner_add_left, hc, chi_add, chi_one]
          ring
    linarith

end Character

/-! ### Summing over the words of a fixed split weight -/

section Split
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι} {b : ℕ}

theorem profile_eq (g : ι → Fin b) (y : ι → Letter) (i : Fin b) :
    profile g y i = (supp y ∩ group g i).card := by
  have e : supp y ∩ group g i = (group g i).filter (fun k => y k ≠ 0) := by
    ext k
    simp only [mem_inter, in_supp, mem_filter]
    exact and_comm
  rw [e]
  rfl

/-- The character sum over the words of split weight `j` factors into quaternary
Krawtchouk numbers. -/
theorem split_char (x : ι → Letter) (g : ι → Fin b) (j : Fin b → ℕ) :
    ∑ y ∈ univ.filter (fun y : ι → Letter => profile g y = j), chi (inner x y) =
      ∏ i, kraw4 (group g i).card (profile g x i) (j i) := by
  have hK : ∏ i, kraw4 (group g i).card (profile g x i) (j i) =
      ∑ T ∈ splitSets g j, ∏ k ∈ T, (if x k ≠ 0 then (-1:ℤ) else 3) := by
    rw [sum_splitSets_prod_ite g j (fun k => x k ≠ 0) (-1 : ℤ) 3]
    rfl
  rw [hK]
  have maps : ∀ y ∈ univ.filter (fun y : ι → Letter => profile g y = j),
      supp y ∈ splitSets g j := by
    intro y hy
    have hy := (mem_filter.mp hy).2
    simp only [splitSets, mem_filter, mem_univ, true_and]
    intro i
    rw [← profile_eq, hy]
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun T hT => ?_
  simp only [splitSets, mem_filter, mem_univ, true_and] at hT
  let t : ι → Finset Letter := fun k => if k ∈ T then univ.filter (fun a => a ≠ 0) else {0}
  have hfib : (univ.filter (fun y : ι → Letter => profile g y = j)).filter
      (fun y => supp y = T) = Fintype.piFinset t := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨-, rfl⟩ k
      by_cases hk : y k = 0 <;> simp [hk]
    · intro hy
      have hs : supp y = T := by
        ext k
        have := hy k
        by_cases hk : k ∈ T <;> simp_all
      refine ⟨?_, hs⟩
      funext i
      rw [profile_eq, hs, hT i]
  rw [hfib]
  simp only [chi_inner]
  rw [← prod_univ_sum t (fun k a => chi (x k ^ 2 * a)), ← univ_inter T, ← prod_ite_mem]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ T
  · simp only [t, hk, if_true, chi_row]
  · simp [t, hk, chi_zero]

/-- **Split MacWilliams identity** for a Hermitian self-dual code. Any
`Fintype C` instance may be used (for instance the classical one). -/
theorem split_macwilliams [Fintype C] (h : SelfDual C) (g : ι → Fin b) (j : Fin b → ℕ) :
    ∑ x : C, ∏ i, kraw4 (group g i).card (profile g x.val i) (j i)
      = 2 ^ Fintype.card ι * (splitCount C g j : ℤ) := by
  classical
  have hcard : (Fintype.card C : ℤ) = 2 ^ Fintype.card ι := by
    rw [Module.card_eq_pow_finrank (K:=Letter) (V:=C), letters_card, ← h.half, pow_mul]
    norm_num
  have hcount : splitCount C g j =
      ((univ.filter (fun y : ι → Letter => profile g y = j)).filter (· ∈ C)).card := by
    unfold splitCount
    refine card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx, x.property⟩
    · intro x _ z _ e
      exact Subtype.ext e
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact ⟨⟨y, hy.2⟩, by simpa using hy.1, rfl⟩
  calc
    _ = ∑ x : C, ∑ y ∈ univ.filter (fun y : ι → Letter => profile g y = j),
          chi (inner x.val y) :=
      sum_congr rfl fun x _ => (split_char x.val g j).symm
    _ = ∑ y ∈ univ.filter (fun y : ι → Letter => profile g y = j),
          if y ∈ C then (Fintype.card C : ℤ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => h.chi_sum_code y
    _ = _ := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hcard, hcount, mul_comm]

end Split

end Bound27
