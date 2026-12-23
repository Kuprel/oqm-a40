import Bound27.Standard

/-!
# Linear algebra for `Factor.lean`

* `orth_bound`: two Hermitian-orthogonal codes have dimensions adding to at most the
  length (the argument of `Isotropic.bound`).
* `restr p`: restriction of a word to the sites satisfying `p`; it preserves the
  Hermitian form and is injective on words vanishing off `p`.
* `supported_bound`: an isotropic code supported on `S` has `2 · dim ≤ |S|`.
* `cut_mem`: if the words of a self-dual `D` on `S` form a self-dual code there,
  the part on `S` of any word of `D` lies in `D`.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-- Two Hermitian-orthogonal codes have dimensions adding up to at most the length. -/
theorem orth_bound {κ : Type*} [Fintype κ] (C U : Code κ)
    (h : ∀ u ∈ U, ∀ y ∈ C, Theory.HermitianCode.inner u y = 0) :
    Module.finrank Letter U + Module.finrank Letter C ≤ Fintype.card κ := by
  classical
  let B : LinearMap.BilinForm Letter (κ → Letter) := dotProductBilin Letter Letter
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
  let f : U → B.orthogonal C := fun x => ⟨fun i => x.val i ^ 2, by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change y ⬝ᵥ (fun i => x.val i ^ 2) = 0
    rw [dotProduct_comm]
    exact h x.val x.property y hy⟩
  have inj : Function.Injective f := by
    intro x y e
    ext1
    funext i
    have p : x.val i ^ 2 = y.val i ^ 2 := congrFun (congrArg Subtype.val e) i
    rw [← fourth (x.val i), p, fourth]
  have hc := Fintype.card_le_of_injective f inj
  have hC := Submodule.finrank_le C
  rw [Module.card_eq_pow_finrank (K := Letter) (V := U),
    Module.card_eq_pow_finrank (K := Letter) (V := B.orthogonal C),
    letters_card, Nat.pow_le_pow_iff_right (by decide : 1 < 4),
    LinearMap.BilinForm.finrank_orthogonal hn, Module.finrank_pi] at hc
  rw [Module.finrank_pi] at hC
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_supported' {C : Code ι} {S : Finset ι} {x : ι → Letter} :
    x ∈ supported C S ↔ x ∈ C ∧ ∀ i ∉ S, x i = 0 := Iff.rfl

/-- Restriction to the sites satisfying `p`. -/
abbrev restr (p : ι → Prop) : (ι → Letter) →ₗ[Letter] ({i // p i} → Letter) :=
  LinearMap.funLeft Letter Letter Subtype.val

omit [DecidableEq ι] in
theorem restr_inner (p : ι → Prop) [DecidablePred p] {x y : ι → Letter}
    (hx : ∀ i, ¬ p i → x i = 0) :
    Theory.HermitianCode.inner (restr p x) (restr p y) = Theory.HermitianCode.inner x y := by
  unfold Theory.HermitianCode.inner
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => x i ^ 2 * y i)]
  have e : ∑ i : {i // ¬ p i}, x i ^ 2 * y i = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hx i i.2]
  rw [e, add_zero]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem restr_inj (p : ι → Prop) {x y : ι → Letter} (hx : ∀ i, ¬ p i → x i = 0)
    (hy : ∀ i, ¬ p i → y i = 0) (h : restr p x = restr p y) : x = y := by
  funext i
  by_cases hi : p i
  · exact congrFun h ⟨i, hi⟩
  · rw [hx i hi, hy i hi]

omit [Fintype ι] [DecidableEq ι] in
theorem finrank_map_restr (p : ι → Prop) (C : Code ι) (hC : ∀ x ∈ C, ∀ i, ¬ p i → x i = 0) :
    Module.finrank Letter (C.map (restr p)) = Module.finrank Letter C := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b hab
  exact Subtype.ext (restr_inj p (hC a a.2) (hC b b.2) hab)

omit [DecidableEq ι] in
/-- `orth_bound` for codes supported on the sites satisfying `p`. -/
theorem orth_bound_on (p : ι → Prop) [DecidablePred p] (C U : Code ι)
    (hC : ∀ x ∈ C, ∀ i, ¬ p i → x i = 0) (hU : ∀ x ∈ U, ∀ i, ¬ p i → x i = 0)
    (h : ∀ u ∈ U, ∀ y ∈ C, Theory.HermitianCode.inner u y = 0) :
    Module.finrank Letter U + Module.finrank Letter C ≤ Fintype.card {i // p i} := by
  rw [← finrank_map_restr p C hC, ← finrank_map_restr p U hU]
  apply orth_bound
  intro u' hu' y' hy'
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu'
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hy'
  rw [restr_inner p (hU u hu)]
  exact h u hu y hy

/-- An isotropic code supported on `S` has at most half of `|S|` as dimension. -/
theorem supported_bound (D : Code ι) (hD : Isotropic D) (S : Finset ι) :
    2 * Module.finrank Letter (supported D S) ≤ S.card := by
  have hb := orth_bound_on (· ∈ S) (supported D S) (supported D S)
    (fun x hx => (mem_supported'.mp hx).2) (fun x hx => (mem_supported'.mp hx).2)
    (fun u hu y hy => hD u (mem_supported'.mp hu).1 y (mem_supported'.mp hy).1)
  rw [Fintype.card_coe] at hb
  omega

/-- A subcode of dimension at least `k` on `2k` sites has dimension exactly `k`. -/
theorem half_of_le (D : Code ι) (hD : Isotropic D) (S : Finset ι) {k : ℕ} (hS : S.card = 2 * k)
    (hk : k ≤ Module.finrank Letter (supported D S)) :
    2 * Module.finrank Letter (supported D S) = S.card := by
  have := supported_bound D hD S
  omega

/-- The word `x` made zero off `S`. -/
def cut (S : Finset ι) (x : ι → Letter) : ι → Letter := fun i => if i ∈ S then x i else 0

theorem cut_mem (D : Code ι) (hD : Isotropic D) (S : Finset ι)
    (hS : 2 * Module.finrank Letter (supported D S) = S.card) {x : ι → Letter} (hx : x ∈ D) :
    cut S x ∈ supported D S := by
  set DS := supported D S with hDS
  let U := DS ⊔ Submodule.span Letter {cut S x}
  have hcut : ∀ i ∉ S, cut S x i = 0 := fun i hi => by simp [cut, hi]
  have horth : ∀ y ∈ DS, Theory.HermitianCode.inner y (cut S x) = 0 := by
    intro y hy
    rw [← hD y (mem_supported'.mp hy).1 x hx]
    unfold Theory.HermitianCode.inner
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [cut, hi]
    · simp [(mem_supported'.mp hy).2 i hi]
  have hU : ∀ u ∈ U, ∀ i, ¬ i ∈ S → u i = 0 := by
    intro u hu i hi
    obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [(mem_supported'.mp ha).2 i hi, hcut i hi]
  have hUo : ∀ u ∈ U, ∀ y ∈ DS, Theory.HermitianCode.inner u y = 0 := by
    intro u hu y hy
    obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have e : Theory.HermitianCode.inner (cut S x) y = 0 := by
      rw [Theory.HermitianCode.inner_flip, horth y hy]
      simp
    rw [Theory.HermitianCode.inner_add_left, Theory.HermitianCode.inner_smul_left, e,
      hD a (mem_supported'.mp ha).1 y (mem_supported'.mp hy).1]
    simp
  have hb := orth_bound_on (· ∈ S) DS U (fun y hy => (mem_supported'.mp hy).2) hU hUo
  rw [Fintype.card_coe] at hb
  have eq : DS = U := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  rw [eq]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem sub_cut_mem (D : Code ι) (hD : Isotropic D) (S : Finset ι)
    (hS : 2 * Module.finrank Letter (supported D S) = S.card) {x : ι → Letter} (hx : x ∈ D) :
    x - cut S x ∈ supported D Sᶜ := by
  refine mem_supported'.mpr ⟨D.sub_mem hx (mem_supported'.mp (cut_mem D hD S hS hx)).1,
    fun i hi => ?_⟩
  rw [Finset.mem_compl, not_not] at hi
  simp [cut, hi]

theorem cut_add {C : Code ι} {S : Finset ι} {a b : ι → Letter} (ha : a ∈ supported C S)
    (hb : b ∈ supported C Sᶜ) : cut S (a + b) = a := by
  funext i
  by_cases hi : i ∈ S
  · have : b i = 0 := (mem_supported'.mp hb).2 i (by simpa using hi)
    simp [cut, hi, this]
  · simp [cut, hi, (mem_supported'.mp ha).2 i hi]

theorem compl_off {C : Code ι} {S : Finset ι} {b : ι → Letter} (hb : b ∈ supported C Sᶜ) :
    ∀ i, ¬ (i ∉ S) → b i = 0 :=
  fun i hi => (mem_supported'.mp hb).2 i (by simpa using hi)

theorem sup_supported (D : Code ι) (hD : Isotropic D) (S : Finset ι)
    (hS : 2 * Module.finrank Letter (supported D S) = S.card) :
    supported D S ⊔ supported D Sᶜ = D := by
  apply le_antisymm
  · exact sup_le inf_le_left inf_le_left
  · intro x hx
    have h := Submodule.add_mem_sup (cut_mem D hD S hS hx) (sub_cut_mem D hD S hS hx)
    simpa using h

theorem inf_supported (D : Code ι) (S : Finset ι) :
    supported D S ⊓ supported D Sᶜ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : i ∈ S
  · exact compl_off hx.2 i (by simpa using hi)
  · exact (mem_supported'.mp hx.1).2 i hi

/-! ## Weights -/

omit [DecidableEq ι] in
theorem weight_eq_sum (x : ι → Letter) :
    weight x = ∑ i, if x i = 0 then 0 else 1 := by
  classical
  unfold weight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = 0 <;> simp [h]

theorem weight_add {C : Code ι} {S : Finset ι} {a b : ι → Letter} (ha : a ∈ supported C S)
    (hb : b ∈ supported C Sᶜ) : weight (a + b) = weight a + weight b := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · have : b i = 0 := (mem_supported'.mp hb).2 i (by simpa using hi)
    simp [this]
  · simp [(mem_supported'.mp ha).2 i hi]

omit [DecidableEq ι] in
theorem weight_restr (p : ι → Prop) [DecidablePred p] {x : ι → Letter}
    (hx : ∀ i, ¬ p i → x i = 0) : weight (restr p x) = weight x := by
  rw [weight_eq_sum, weight_eq_sum,
    ← Fintype.sum_subtype_add_sum_subtype p (fun i => if x i = 0 then 0 else 1)]
  have e : ∑ i : {i // ¬ p i}, (if x i = 0 then 0 else 1) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hx i i.2]
  rw [e, add_zero]
  rfl

end Bound27
