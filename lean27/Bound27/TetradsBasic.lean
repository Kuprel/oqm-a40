import Bound27.Standard

/-!
# Helper lemmas for the tetrad classification

Letter identities, words with few nonzero entries, the pullback of a word along a
monomial embedding, and the closure argument shared by the blocks `E₅` and `E₇`.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false

theorem letter_sq_mul : ∀ a b : Letter, a ≠ 0 → a^2 * (a * b) = b := by decide +kernel
theorem letter_mul_sq : ∀ a b : Letter, a ≠ 0 → a * (a^2 * b) = b := by decide +kernel
theorem letter_add_eq_zero : ∀ a b : Letter, a + b = 0 ↔ a = b := by decide +kernel
theorem letter_sq_ne : ∀ a : Letter, a ≠ 0 → a^2 ≠ 0 := by decide +kernel
theorem letter_add_self (a : Letter) : a + a = 0 := twice a

/-! Short names for the Hermitian form, which is ambiguous with `Inner.inner`. -/
alias hin_add_left := Theory.HermitianCode.inner_add_left
alias hin_add_right := Theory.HermitianCode.inner_add_right
alias hin_smul_left := Theory.HermitianCode.inner_smul_left
alias hin_smul_right := Theory.HermitianCode.inner_smul_right
alias hin_flip := Theory.HermitianCode.inner_flip

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

@[simp] theorem mem_supp {x : ι → Letter} {m : ι} : m ∈ supp x ↔ x m ≠ 0 := by
  simp [supp]

theorem weight_eq (x : ι → Letter) : weight x = (supp x).card := rfl

theorem add_self_fun (x : ι → Letter) : x + x = 0 := funext fun i => letter_add_self (x i)

theorem inner_zero_left (y : ι → Letter) : inner (0 : ι → Letter) y = 0 := by
  simp [Theory.HermitianCode.inner]

theorem inner_zero_right (x : ι → Letter) : inner x (0 : ι → Letter) = 0 := by
  simp [Theory.HermitianCode.inner]

theorem inner_single_left (i : ι) (c : Letter) (z : ι → Letter) :
    inner (Pi.single i c) z = c^2 * z i := by
  rw [Theory.HermitianCode.inner, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem mem_supported {S : Finset ι} {x : ι → Letter} :
    x ∈ supported C S ↔ x ∈ C ∧ ∀ i ∉ S, x i = 0 := Iff.rfl

theorem weight_zero_iff {x : ι → Letter} : weight x = 0 ↔ x = 0 := by
  rw [weight_eq, card_eq_zero]
  constructor
  · intro h; funext m; by_contra hm
    have : m ∈ supp x := mem_supp.mpr hm
    rw [h] at this; simp at this
  · rintro rfl; ext m; simp

theorem weight_smul {a : Letter} (ha : a ≠ 0) (x : ι → Letter) : weight (a • x) = weight x := by
  simp only [weight_eq, supp, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ha, false_or]

/-- Words of an isotropic code without weight two have weight zero or at least four. -/
theorem weight_four_le (iso : Isotropic C) (no2 : ∀ x ∈ C, weight x ≠ 2) {x : ι → Letter}
    (hx : x ∈ C) (h0 : x ≠ 0) : 4 ≤ weight x := by
  have he := even_weight iso ⟨x, hx⟩
  have h2 := no2 x hx
  have hz : weight x ≠ 0 := fun h => h0 (weight_zero_iff.mp h)
  simp only at he
  omega

/-- If the support of `z` lies in that of `u`, a word of weight four, then `z` is a multiple of `u`. -/
theorem prop_of_supp (iso : Isotropic C) (no2 : ∀ x ∈ C, weight x ≠ 2) {u z : ι → Letter}
    (hu : u ∈ C) (hz : z ∈ C) (wu : weight u = 4) (hsub : ∀ m, z m ≠ 0 → u m ≠ 0) :
    ∃ c : Letter, z = c • u := by
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  obtain ⟨m0, hm0⟩ : ∃ m, z m ≠ 0 := by
    by_contra h; push Not at h; exact hz0 (funext h)
  have hu0 := hsub m0 hm0
  set c := z m0 * (u m0)⁻¹
  refine ⟨c, ?_⟩
  have hw : z + c • u ∈ C := C.add_mem hz (C.smul_mem c hu)
  have hcm : (z + c • u) m0 = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, mul_assoc, inv_mul_cancel₀ hu0,
      mul_one, letter_add_self]
  have hle : weight (z + c • u) ≤ 3 := by
    have hs : supp (z + c • u) ⊆ (supp u).erase m0 := by
      intro m hm
      rw [mem_supp] at hm
      rw [mem_erase, mem_supp]
      refine ⟨fun h => hm (h ▸ hcm), ?_⟩
      intro hum
      apply hm
      have : z m = 0 := by by_contra hzm; exact hsub m hzm hum
      simp [this, hum]
    have := card_le_card hs
    rw [card_erase_of_mem (mem_supp.mpr hu0), ← weight_eq, ← weight_eq, wu] at this
    omega
  by_contra hne
  have h0 : z + c • u ≠ 0 := by
    intro h; apply hne
    funext m
    have := congrFun h m
    simp only [Pi.add_apply, Pi.zero_apply] at this
    exact (letter_add_eq_zero _ _).mp this
  have := weight_four_le iso no2 hw h0
  omega

/-- A set of at least `weight z` nonzero sites of `z` is its whole support. -/
theorem supp_of_card {z : ι → Letter} {T : Finset ι} (hT : ∀ m ∈ T, z m ≠ 0)
    (hc : weight z ≤ T.card) : ∀ m, z m ≠ 0 → m ∈ T := by
  have hs : T ⊆ supp z := fun m hm => mem_supp.mpr (hT m hm)
  have := eq_of_subset_of_card_le hs (by rw [← weight_eq]; exact hc)
  intro m hm
  rw [this]; exact mem_supp.mpr hm

theorem finrank_sup_singleton {V : Code ι} {y : ι → Letter} (hy : y ∉ V) :
    Module.finrank Letter ↥(V ⊔ Submodule.span Letter {y}) = Module.finrank Letter V + 1 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ V.zero_mem)
  have hinf : V ⊓ Submodule.span Letter {y} = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwV, hwy⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hwy
    by_cases ha : a = 0
    · simp [ha]
    · exfalso; apply hy
      have := V.smul_mem a⁻¹ hwV
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span Letter {y})
  rw [hinf, finrank_bot, finrank_span_singleton hy0] at this
  omega

theorem finrank_succ_le {S : Finset ι} {V : Code ι} {y : ι → Letter}
    (hV : V ≤ supported C S) (hy : y ∈ supported C S) (hyV : y ∉ V) :
    Module.finrank Letter V + 1 ≤ Module.finrank Letter (supported C S) := by
  rw [← finrank_sup_singleton hyV]
  exact Submodule.finrank_mono (sup_le hV ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))

/-- A span of pairwise orthogonal words is isotropic. -/
theorem isotropic_span {G : Set (ι → Letter)} (h : ∀ g ∈ G, ∀ g' ∈ G, inner g g' = 0) :
    Isotropic (Submodule.span Letter G) := by
  have h1 : ∀ g ∈ G, ∀ y ∈ Submodule.span Letter G, inner g y = 0 := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h g hg y hy
    | zero => exact inner_zero_right g
    | add y y' _ _ ih ih' => rw [hin_add_right, ih, ih', add_zero]
    | smul a y _ ih => rw [hin_smul_right, ih, mul_zero]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => exact inner_zero_left y
  | add x x' _ _ ih ih' => rw [hin_add_left, ih, ih', add_zero]
  | smul a x _ ih => rw [hin_smul_left, ih, mul_zero]

end

/-! ## Pullback along a monomial embedding -/

namespace Embed
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Embed n ι)

theorem toLin_apply' (u : Fin n → Letter) (m : ι) :
    e.toLin u m = ∑ i, if e.site i = m then e.scale i * u i else 0 := rfl

@[simp] theorem toLin_site (u : Fin n → Letter) (i : Fin n) :
    e.toLin u (e.site i) = e.scale i * u i := by
  rw [toLin_apply', Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (e.inj h)) (by simp)]
  simp

theorem toLin_off (u : Fin n → Letter) {m : ι} (hm : ∀ i, e.site i ≠ m) : e.toLin u m = 0 := by
  rw [toLin_apply']; exact Finset.sum_eq_zero fun i _ => if_neg (hm i)

/-- `e.toLin u = f` is checked on the sites and away from them. -/
theorem toLin_eq_of (u : Fin n → Letter) (f : ι → Letter)
    (h1 : ∀ i, e.scale i * u i = f (e.site i)) (h2 : ∀ m, (∀ i, e.site i ≠ m) → f m = 0) :
    e.toLin u = f := by
  funext m
  by_cases hm : ∃ i, e.site i = m
  · obtain ⟨i, rfl⟩ := hm; rw [toLin_site, h1]
  · push Not at hm; rw [toLin_off e u hm, h2 m hm]

theorem toLin_injective : Function.Injective e.toLin := by
  intro u v h
  funext i
  have := congrFun h (e.site i)
  rw [toLin_site, toLin_site] at this
  exact mul_left_cancel₀ (e.scale_ne i) this

/-- The restriction of a word to the standard sites, with the scales removed. -/
def pull (z : ι → Letter) : Fin n → Letter := fun i => (e.scale i)^2 * z (e.site i)

theorem pull_ne {z : ι → Letter} {i : Fin n} : e.pull z i ≠ 0 ↔ z (e.site i) ≠ 0 := by
  simp only [pull, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h => h.2, fun h => ⟨letter_sq_ne _ (e.scale_ne i), h⟩⟩

theorem pull_toLin (u : Fin n → Letter) : e.pull (e.toLin u) = u :=
  funext fun i => by simp [pull, letter_sq_mul _ _ (e.scale_ne i)]

theorem toLin_pull {z : ι → Letter} (hz : ∀ m, z m ≠ 0 → ∃ i, e.site i = m) :
    e.toLin (e.pull z) = z := by
  refine e.toLin_eq_of _ _ (fun i => by simp [pull, letter_mul_sq _ _ (e.scale_ne i)]) ?_
  intro m hm
  by_contra h
  obtain ⟨i, hi⟩ := hz m h
  exact hm i hi

theorem inner_toLin (u : Fin n → Letter) (z : ι → Letter) :
    inner (e.toLin u) z = inner u (e.pull z) := by
  unfold Theory.HermitianCode.inner
  rw [← Finset.sum_subset (subset_univ (univ.image e.site))]
  · rw [Finset.sum_image (fun i _ j _ h => e.inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toLin_site, pull]; ring
  · intro m _ hm
    have : ∀ i, e.site i ≠ m := fun i h => hm (mem_image.mpr ⟨i, mem_univ _, h⟩)
    rw [toLin_off e _ this]; simp

theorem inner_toLin_toLin (u v : Fin n → Letter) :
    inner (e.toLin u) (e.toLin v) = inner u v := by
  rw [inner_toLin, pull_toLin]

theorem mem_image {U : Code (Fin n)} {z : ι → Letter} :
    z ∈ e.image U ↔ (∀ m, z m ≠ 0 → ∃ i, e.site i = m) ∧ e.pull z ∈ U := by
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
    refine ⟨fun m hm => ?_, by rwa [pull_toLin]⟩
    by_contra h; push Not at h; exact hm (toLin_off e u h)
  · rintro ⟨h1, h2⟩
    exact Submodule.mem_map.mpr ⟨_, h2, toLin_pull e h1⟩

theorem toLin_mem_image {U : Code (Fin n)} {u : Fin n → Letter} (hu : u ∈ U) :
    e.toLin u ∈ e.image U := Submodule.mem_map.mpr ⟨u, hu, rfl⟩

theorem site_of_mem_image {U : Code (Fin n)} {z : ι → Letter} (hz : z ∈ e.image U) {m : ι}
    (hm : z m ≠ 0) : ∃ i, e.site i = m := (e.mem_image.mp hz).1 m hm

theorem image_span_le {C : Code ι} {r : ℕ} {rows : Fin r → Fin n → Letter}
    (h : ∀ b, e.toLin (rows b) ∈ C) : e.image (Submodule.span Letter (Set.range rows)) ≤ C := by
  rw [image, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact h b

theorem finrank_image (U : Code (Fin n)) :
    Module.finrank Letter (e.image U) = Module.finrank Letter U :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective e.toLin e.toLin_injective U)).symm

/-- Nonzero entries away from the standard sites. -/
def outside (z : ι → Letter) : Finset ι := univ.filter fun m => z m ≠ 0 ∧ ∀ i, e.site i ≠ m

theorem weight_split (z : ι → Letter) : weight z = weight (e.pull z) + (e.outside z).card := by
  have h := card_filter_add_card_filter_not (s := supp z) (fun m => ∃ i, e.site i = m)
  rw [weight_eq z, ← h]
  congr 1
  · rw [weight_eq]
    rw [show (supp z).filter (fun m => ∃ i, e.site i = m) =
        (supp (e.pull z)).map ⟨e.site, e.inj⟩ from ?_, card_map]
    ext m
    simp only [mem_filter, mem_supp, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i, e.pull_ne.mpr h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨e.pull_ne.mp h, i, rfl⟩
  · congr 1
    ext m
    simp [outside]

end Embed

/-! ## Closure of a block whose dual has distance three -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

/-- Let `U` be an isotropic code on `2m+1` standard sites whose dual has no word of weight
one or two. If an image of `U` lies in `C`, and `C` has no `m+1` independent words on
`2m+2` sites, then every weight-four word of `C` meeting the image lies in it. -/
theorem closure_odd {n m : ℕ} {U : Code (Fin n)} (hU : Isotropic U)
    (hm : Module.finrank Letter U = m) (hn : n = 2*m+1)
    (sep : ∀ v : Fin n → Letter, (∀ u ∈ U, inner u v = 0) → weight v ≠ 1 ∧ weight v ≠ 2)
    (iso : Isotropic C)
    (big : ∀ S : Finset ι, S.card = n+1 → Module.finrank Letter (supported C S) < m+1)
    (e : Embed n ι) (hle : e.image U ≤ C)
    {y : ι → Letter} (hy : y ∈ C) (wy : weight y = 4) (meet : ∃ i, y (e.site i) ≠ 0) :
    y ∈ e.image U := by
  have orth : ∀ u ∈ U, inner u (e.pull y) = 0 := fun u hu => by
    rw [← e.inner_toLin]; exact iso _ (hle (e.toLin_mem_image hu)) _ hy
  have hw := e.weight_split y
  by_cases hout : ∀ m, y m ≠ 0 → ∃ i, e.site i = m
  · rw [e.mem_image]
    refine ⟨hout, ?_⟩
    apply hU.maximal (by simp [hm, hn])
    · rw [← e.inner_toLin, e.toLin_pull hout]; exact iso _ hy _ hy
    · intro x hx; rw [hin_flip, orth x hx]; simp
  · push Not at hout
    obtain ⟨o, hyo, ho⟩ := hout
    obtain ⟨i0, hi0⟩ := meet
    have h1 : 1 ≤ weight (e.pull y) := by
      rw [weight_eq]
      exact card_pos.mpr ⟨i0, mem_supp.mpr (e.pull_ne.mpr hi0)⟩
    have hoo : o ∈ e.outside y := by simp [Embed.outside, hyo, ho]
    have hc1 : 1 ≤ (e.outside y).card := card_pos.mpr ⟨o, hoo⟩
    obtain ⟨s1, s2⟩ := sep _ orth
    have hc : (e.outside y).card = 1 := by omega
    obtain ⟨o', ho'⟩ := card_eq_one.mp hc
    have hoeq : ∀ m, m ∈ e.outside y → m = o := by
      intro m hm
      rw [ho'] at hm hoo
      rw [mem_singleton] at hm hoo
      rw [hm, hoo]
    set S := insert o (univ.image e.site) with hS
    have hSc : S.card = n + 1 := by
      rw [hS, card_insert_of_notMem, card_image_of_injective _ e.inj, card_univ, Fintype.card_fin]
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact ho
    have hVle : e.image U ≤ supported C S := by
      intro z hz
      refine mem_supported.mpr ⟨hle hz, fun m hm => ?_⟩
      by_contra hzm
      obtain ⟨i, rfl⟩ := e.site_of_mem_image hz hzm
      exact hm (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    have hyS : y ∈ supported C S := by
      refine mem_supported.mpr ⟨hy, fun m hm => ?_⟩
      by_contra hym
      by_cases hs : ∃ i, e.site i = m
      · obtain ⟨i, rfl⟩ := hs
        exact hm (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
      · push Not at hs
        have : m ∈ e.outside y := by simp [Embed.outside, hym, hs]
        rw [hoeq m this] at hm
        exact hm (mem_insert_self _ _)
    have hyV : y ∉ e.image U := fun h => by
      obtain ⟨i, hi⟩ := e.site_of_mem_image h hyo
      exact ho i hi
    have := finrank_succ_le hVle hyS hyV
    rw [e.finrank_image, hm] at this
    have := big S hSc
    omega

end

end Bound27
