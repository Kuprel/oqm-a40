import Bound27.TetradsD

/-!
# Isotropy, weight-four words and coverage of the standard blocks

The words of `D_{2k}` are constant on the pairs, so two of them pair to zero. Their
weight-four words are a common nonzero letter on two pairs. For `E₅` and `E₇` the counts
are finite checks over the coefficient vectors of the rows.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Pairs of `D_{2k}` -/

/-- The other site of the same pair. -/
def mate {k : ℕ} (i : Fin (2*k)) : Fin (2*k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

@[simp] theorem mate_div {k : ℕ} (i : Fin (2*k)) : (mate i).val / 2 = i.val / 2 := by
  simp only [mate]; split_ifs <;> omega

theorem mate_ne {k : ℕ} (i : Fin (2*k)) : mate i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [mate] at this
  split_ifs at this <;> omega

theorem mate_mate {k : ℕ} (i : Fin (2*k)) : mate (mate i) = i := by
  ext; simp only [mate]; split_ifs <;> omega

/-- The first site of pair `p`. -/
def evenSite {k : ℕ} (p : Fin k) : Fin (2*k) := ⟨2 * p.val, by have := p.isLt; omega⟩

/-- Words constant on each pair. -/
def pairSub (k : ℕ) : Code (Fin (2*k)) where
  carrier := {u | ∀ i, u (mate i) = u i}
  add_mem' {u v} hu hv i := by
    simp only [Set.mem_ofPred_eq] at hu hv
    simp only [Pi.add_apply, hu i, hv i]
  zero_mem' i := rfl
  smul_mem' a u hu i := by
    simp only [Set.mem_ofPred_eq] at hu
    simp only [Pi.smul_apply, hu i]

theorem mem_pairSub {k : ℕ} {u : Fin (2*k) → Letter} : u ∈ pairSub k ↔ ∀ i, u (mate i) = u i :=
  Iff.rfl

theorem inner_pairSub {k : ℕ} {u v : Fin (2*k) → Letter} (hu : u ∈ pairSub k)
    (hv : v ∈ pairSub k) : inner u v = 0 := by
  unfold Theory.HermitianCode.inner
  refine Finset.sum_involution (fun i _ => mate i) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro i _; rw [mem_pairSub.mp hu i, mem_pairSub.mp hv i]; exact letter_add_self _
  · intro i _ _; exact mate_ne i
  · intro i _; exact mate_mate i

theorem dCode_le_pairSub (k : ℕ) : dCode k ≤ pairSub k := by
  rw [dCode, Submodule.span_le]
  intro u hu
  simp only [coe_image, coe_Icc, Set.mem_image] at hu
  obtain ⟨j, _, rfl⟩ := hu
  intro i
  simp only [dRow, mate_div]

theorem dCode_iso (k : ℕ) : Isotropic (dCode k) := fun _ hu _ hv =>
  inner_pairSub (dCode_le_pairSub k hu) (dCode_le_pairSub k hv)

theorem pairSub_val {k : ℕ} {u : Fin (2*k) → Letter} (hu : u ∈ pairSub k) (i : Fin (2*k)) :
    u i = u (evenSite ⟨i.val / 2, by have := i.isLt; omega⟩) := by
  by_cases h : i.val % 2 = 0
  · congr 1; ext; simp only [evenSite]; omega
  · rw [← mem_pairSub.mp hu i]; congr 1; ext; simp only [mate, evenSite, h, if_false]; omega

/-- A word constant on pairs has twice as many nonzero entries as nonzero pairs. -/
theorem weight_pairSub {k : ℕ} {u : Fin (2*k) → Letter} (hu : u ∈ pairSub k) :
    weight u = 2 * (univ.filter fun p : Fin k => u (evenSite p) ≠ 0).card := by
  set T := univ.filter fun p : Fin k => u (evenSite p) ≠ 0 with hT
  let φ : Fin k × Fin 2 → Fin (2*k) := fun pb =>
    ⟨2 * pb.1.val + pb.2.val, by have := pb.1.isLt; have := pb.2.isLt; omega⟩
  have hφ : Function.Injective φ := by
    rintro ⟨p, b⟩ ⟨p', b'⟩ h
    simp only [φ, Fin.mk.injEq] at h
    have := b.isLt; have := b'.isLt
    have e1 : p.val = p'.val := by omega
    have e2 : b.val = b'.val := by omega
    rw [Fin.ext e1, Fin.ext e2]
  have hsupp : supp u = (T ×ˢ univ).image φ := by
    ext i
    simp only [mem_supp, mem_image, mem_product, mem_univ, and_true, hT, mem_filter, true_and,
      Prod.exists]
    constructor
    · intro hi
      refine ⟨⟨i.val / 2, by have := i.isLt; omega⟩, ⟨i.val % 2, by omega⟩, ?_, ?_⟩
      · rwa [← pairSub_val hu i]
      · ext; simp only [φ]; omega
    · rintro ⟨p, b, hp, rfl⟩
      rw [pairSub_val hu]
      convert hp using 3
      ext; simp only [φ]; have := b.isLt; omega
  rw [weight_eq, hsupp, card_image_of_injective _ hφ, card_product, card_univ, Fintype.card_fin,
    mul_comm]

/-- The sum of the letters on the first sites of the pairs. -/
def evenSum {k : ℕ} (u : Fin (2*k) → Letter) : Letter := ∑ p : Fin k, u (evenSite p)

theorem pairInd_even {k p : ℕ} (r : Fin k) :
    pairInd k p (evenSite r) = if r.val = p then 1 else 0 := by
  have h : 2 * r.val / 2 = r.val := by omega
  simp only [pairInd, evenSite, h]

theorem evenSum_pairInd {k p : ℕ} (hp : p < k) : evenSum (pairInd k p) = 1 := by
  simp only [evenSum, pairInd_even]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro r _ hr
    rw [if_neg]
    intro h; exact hr (Fin.ext h)
  · simp

theorem evenSum_dCode {k : ℕ} {u : Fin (2*k) → Letter} (hu : u ∈ dCode k) : evenSum u = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hu
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hu
    rw [dRow_eq (by omega)]
    have : evenSum (pairInd k 0 + pairInd k j) = evenSum (pairInd k 0) + evenSum (pairInd k j) := by
      simp only [evenSum, Pi.add_apply, Finset.sum_add_distrib]
    rw [this, evenSum_pairInd (by omega), evenSum_pairInd (by omega), letter_add_self]
  | zero => simp [evenSum]
  | add u v _ _ hu hv =>
    simp only [evenSum, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  | smul a u _ hu =>
    simp only [evenSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hu ⊢
    rw [hu, mul_zero]

/-- The weight-four words of `D_{2k}` are a common nonzero letter on two pairs. -/
theorem dCode_weight_four {k : ℕ} {u : Fin (2*k) → Letter} :
    (u ∈ dCode k ∧ weight u = 4) ↔
      ∃ p q : ℕ, p < k ∧ q < k ∧ p ≠ q ∧ ∃ c : Letter, c ≠ 0 ∧
        u = c • (pairInd k p + pairInd k q) := by
  constructor
  · rintro ⟨hu, hw⟩
    have hps := dCode_le_pairSub k hu
    have hes := evenSum_dCode hu
    rw [weight_pairSub hps] at hw
    have hT : (univ.filter fun p : Fin k => u (evenSite p) ≠ 0).card = 2 := by omega
    obtain ⟨p, q, hpq, hTeq⟩ := card_eq_two.mp hT
    have hmemT : ∀ r, u (evenSite r) ≠ 0 ↔ r = p ∨ r = q := by
      intro r
      have h := congrArg (r ∈ ·) hTeq
      simpa using h
    have hsum : u (evenSite p) + u (evenSite q) = 0 := by
      rw [← hes, evenSum, ← Finset.sum_subset (subset_univ {p, q}), sum_pair hpq]
      intro r _ hr
      by_contra h
      have := (hmemT r).mp h
      simp only [mem_insert, mem_singleton] at hr
      tauto
    have hc := (letter_add_eq_zero _ _).mp hsum
    refine ⟨p.val, q.val, p.isLt, q.isLt, fun h => hpq (Fin.ext h), u (evenSite p),
      (hmemT p).mpr (Or.inl rfl), ?_⟩
    funext i
    rw [pairSub_val hps i]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pairInd]
    set r : Fin k := ⟨i.val / 2, by have := i.isLt; omega⟩ with hr
    have hrv : i.val / 2 = r.val := rfl
    rw [hrv]
    by_cases hrp : r = p
    · have : r.val ≠ q.val := fun h => hpq (hrp ▸ Fin.ext h)
      rw [if_pos (congrArg Fin.val hrp), if_neg this, hrp]; simp
    by_cases hrq : r = q
    · have : r.val ≠ p.val := fun h => hrp (Fin.ext h)
      rw [if_neg this, if_pos (congrArg Fin.val hrq), hrq, ← hc]; simp
    have h1 : r.val ≠ p.val := fun h => hrp (Fin.ext h)
    have h2 : r.val ≠ q.val := fun h => hrq (Fin.ext h)
    rw [if_neg h1, if_neg h2]
    have : u (evenSite r) = 0 := by
      by_contra h
      rcases (hmemT r).mp h with e | e <;> contradiction
    simp [this]
  · rintro ⟨p, q, hp, hq, hpq, c, hc, rfl⟩
    refine ⟨Submodule.smul_mem _ c (pairInd_add_mem hp hq), ?_⟩
    have hps : c • (pairInd k p + pairInd k q) ∈ pairSub k :=
      dCode_le_pairSub k (Submodule.smul_mem _ c (pairInd_add_mem hp hq))
    rw [weight_pairSub hps]
    have : (univ.filter fun r : Fin k => (c • (pairInd k p + pairInd k q)) (evenSite r) ≠ 0) =
        {⟨p, hp⟩, ⟨q, hq⟩} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        pairInd_even, mem_insert, mem_singleton, Fin.ext_iff]
      by_cases h1 : r.val = p
      · have h2 : r.val ≠ q := by omega
        simp [h1, h2, hc, hpq]
      · by_cases h2 : r.val = q
        · simp [h1, h2, hc, Ne.symm hpq]
        · simp [h1, h2]
    rw [this, card_pair (by simp [Fin.ext_iff, hpq])]

theorem nonzero_letters : (univ.filter fun c : Letter => c ≠ 0).card = 3 := by decide +kernel

theorem dCode_count_four (k : ℕ) : count (dCode k) 4 = 3 * (k * (k - 1) / 2) := by
  classical
  set D := (univ : Finset (Fin k)).powersetCard 2 ×ˢ (univ.filter fun c : Letter => c ≠ 0)
    with hDdef
  let Φ : Finset (Fin k) × Letter → (Fin (2*k) → Letter) :=
    fun Sc => Sc.2 • ∑ p ∈ Sc.1, pairInd k p.val
  have hΦeval : ∀ Sc r, Φ Sc (evenSite r) = if r ∈ Sc.1 then Sc.2 else 0 := by
    intro Sc r
    simp only [Φ, Pi.smul_apply, Finset.sum_apply, pairInd_even, smul_eq_mul]
    have : ∀ p : Fin k, (if r.val = p.val then (1:Letter) else 0) = if r = p then 1 else 0 := by
      intro p
      by_cases h : r = p
      · simp [h]
      · rw [if_neg h, if_neg (fun e => h (Fin.ext e))]
    simp only [this, Finset.sum_ite_eq]
    split_ifs <;> simp
  have hD : D.card = k.choose 2 * 3 := by
    rw [hDdef, card_product, card_powersetCard, card_univ, Fintype.card_fin, nonzero_letters]
  have hΦD : ∀ Sc ∈ D, ∃ p q : ℕ, p < k ∧ q < k ∧ p ≠ q ∧ Sc.2 ≠ 0 ∧
      Φ Sc = Sc.2 • (pairInd k p + pairInd k q) := by
    rintro ⟨S, c⟩ hSc
    simp only [hDdef, mem_product, mem_powersetCard, subset_univ, true_and, mem_filter,
      mem_univ] at hSc
    obtain ⟨hS, hc⟩ := hSc
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hS
    refine ⟨p.val, q.val, p.isLt, q.isLt, fun h => hpq (Fin.ext h), hc, ?_⟩
    simp only [Φ, sum_pair hpq]
  have key : D.card = count (dCode k) 4 := by
    unfold count
    apply Finset.card_bij (fun Sc hSc => (⟨Φ Sc, by
      obtain ⟨p, q, hp, hq, hpq, hc, he⟩ := hΦD Sc hSc
      rw [he]; exact Submodule.smul_mem _ _ (pairInd_add_mem hp hq)⟩ : dCode k))
    · intro Sc hSc
      obtain ⟨p, q, hp, hq, hpq, hc, he⟩ := hΦD Sc hSc
      simp only [mem_filter, mem_univ, true_and]
      rw [he]
      exact (dCode_weight_four.mpr ⟨p, q, hp, hq, hpq, _, hc, rfl⟩).2
    · rintro ⟨S, c⟩ hSc ⟨S', c'⟩ hSc' h
      simp only [Subtype.mk.injEq] at h
      have hc : c ≠ 0 := by
        simp only [hDdef, mem_product, mem_filter, mem_univ, true_and] at hSc; exact hSc.2
      have hc' : c' ≠ 0 := by
        simp only [hDdef, mem_product, mem_filter, mem_univ, true_and] at hSc'; exact hSc'.2
      have hmem : ∀ r, r ∈ S ↔ r ∈ S' := by
        intro r
        have := congrFun h (evenSite r)
        rw [hΦeval, hΦeval] at this
        by_cases h1 : r ∈ S <;> by_cases h2 : r ∈ S' <;> simp_all
      have hSS : S = S' := Finset.ext hmem
      subst hSS
      have hS2 : S.card = 2 := by
        simp only [hDdef, mem_product, mem_powersetCard, subset_univ, true_and] at hSc
        exact hSc.1
      obtain ⟨r, hr⟩ : S.Nonempty := card_pos.mp (by omega)
      have := congrFun h (evenSite r)
      rw [hΦeval, hΦeval] at this
      simp only [hr, if_true] at this
      rw [this]
    · rintro ⟨x, hx⟩ hxw
      simp only [mem_filter, mem_univ, true_and] at hxw
      obtain ⟨p, q, hp, hq, hpq, c, hc, rfl⟩ := dCode_weight_four.mp ⟨hx, hxw⟩
      have hpq' : (⟨p, hp⟩ : Fin k) ≠ ⟨q, hq⟩ := fun h => hpq (Fin.mk.inj h)
      refine ⟨({⟨p, hp⟩, ⟨q, hq⟩}, c), ?_, ?_⟩
      · simp only [hDdef, mem_product, mem_powersetCard, subset_univ, true_and, mem_filter,
          mem_univ]
        exact ⟨card_pair hpq', hc⟩
      · simp only [Φ, sum_pair hpq']
  rw [← key, hD, Nat.choose_two_right, mul_comm]

/-- Every site of `D_{2k}`, `k ≥ 2`, lies in a weight-four word. -/
theorem dCode_covered {k : ℕ} (hk : 2 ≤ k) (i : Fin (2*k)) :
    ∃ u ∈ dCode k, weight u = 4 ∧ u i ≠ 0 := by
  set p := i.val / 2 with hp
  have hpk : p < k := by have := i.isLt; omega
  set q := if p = 0 then 1 else 0 with hq
  have hqk : q < k := by rw [hq]; split_ifs <;> omega
  have hpq : p ≠ q := by rw [hq]; split_ifs <;> omega
  refine ⟨pairInd k p + pairInd k q, pairInd_add_mem hpk hqk, ?_, ?_⟩
  · have := (dCode_weight_four.mpr ⟨p, q, hpk, hqk, hpq, 1, one_ne_zero, rfl⟩).2
    rwa [one_smul] at this
  · simp only [Pi.add_apply, pairInd, ← hp, if_pos rfl, if_neg hpq]
    simp

/-! ## Spans of independent rows -/

theorem count_span {n r : ℕ} (rows : Fin r → Fin n → Letter)
    (hind : LinearIndependent Letter rows) (w : ℕ) :
    count (Submodule.span Letter (Set.range rows)) w =
      (univ.filter fun g : Fin r → Letter => weight (∑ i, g i • rows i) = w).card := by
  classical
  unfold count
  symm
  apply Finset.card_bij (fun g _ => (⟨∑ i, g i • rows i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
      Submodule.span Letter (Set.range rows)))
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact hg
  · intro g _ g' _ h
    simp only [Subtype.mk.injEq] at h
    have := (Fintype.linearIndependent_iff.mp hind) (g - g')
      (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
    funext i
    exact sub_eq_zero.mp (this i)
  · rintro ⟨x, hx⟩ hxw
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Letter).mp hx
    refine ⟨g, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hxw ⊢
    exact hxw

theorem e5_count : count e5Code 4 = 15 := by
  rw [e5Code_eq, count_span e5r e5r_indep]
  decide +kernel

theorem e7_count : count e7Code 4 = 21 := by
  rw [e7Code_eq, count_span e7r e7r_indep]
  decide +kernel

theorem e5_covered (i : Fin 5) : ∃ u ∈ e5Code, weight u = 4 ∧ u i ≠ 0 := by
  have h : ∀ i : Fin 5, ∃ b, weight (e5r b) = 4 ∧ e5r b i ≠ 0 := by decide +kernel
  obtain ⟨b, hb⟩ := h i
  exact ⟨e5r b, by rw [e5Code_eq]; exact Submodule.subset_span ⟨b, rfl⟩, hb⟩

theorem e7_covered (i : Fin 7) : ∃ u ∈ e7Code, weight u = 4 ∧ u i ≠ 0 := by
  have h : ∀ i : Fin 7, ∃ b, weight (e7r b) = 4 ∧ e7r b i ≠ 0 := by decide +kernel
  obtain ⟨b, hb⟩ := h i
  exact ⟨e7r b, by rw [e7Code_eq]; exact Submodule.subset_span ⟨b, rfl⟩, hb⟩

end Bound27
