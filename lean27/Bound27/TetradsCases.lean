import Bound27.TetradsAnalysis

/-!
# The case analysis for a word meeting a paired system, and the standard embedding

`PairSys.analysis` sorts a weight-four word meeting a paired system into the cases of
Section 3. `PairSys.toEmbed` writes a paired system as a monomial image of `D_{2k}`.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

namespace PairSys
variable {x : ι → Letter} {k : ℕ}

/-- A word meeting every pair exactly once, at the first site. -/
theorem single_hits (no8 : ∀ S : Finset ι, S.card = 8 → Module.finrank Letter (supported C S) < 4)
    (Q : PairSys C x k) {z : ι → Letter} (hz : z ∈ C) (wz : weight z = 4)
    {d : Letter} (hd : d ≠ 0) (ha : ∀ p, z (Q.a p) = Q.s p * d) (hb : ∀ p, z (Q.b p) = 0) :
    Nonempty (PairSys C x (k+1)) ∨ (∃ e : Embed 7 ι, x ∈ e.image e7Code ∧ e.image e7Code ≤ C) := by
  have hza : ∀ p, z (Q.a p) ≠ 0 := fun p => by rw [ha]; exact mul_ne_zero (Q.s_ne p) hd
  have hk4 : k ≤ 4 := by
    have hs : univ.image Q.a ⊆ supp z := fun m hm => by
      obtain ⟨p, _, rfl⟩ := mem_image.mp hm
      exact mem_supp.mpr (hza p)
    have := card_le_card hs
    rwa [card_image_of_injective _ (fun p q h => Q.a_inj.mp h), card_univ, Fintype.card_fin,
      ← weight_eq, wz] at this
  have hk2 : 2 ≤ k := by
    have h1 := Q.i0.isLt
    have h2 := Q.i1.isLt
    have h3 : Q.i0.val ≠ Q.i1.val := fun h => Q.i01 (Fin.ext h)
    omega
  obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · exact Or.inl (Q.grow2 hz wz hd ha hb)
  · exact Or.inr (Q.toE7 hz wz hd ha hb)
  · exact (Q.no_eight hz wz hd ha hb no8).elim

theorem analysis (iso : Isotropic C) (no2 : ∀ y ∈ C, weight y ≠ 2)
    (no8 : ∀ S : Finset ι, S.card = 8 → Module.finrank Letter (supported C S) < 4)
    (P : PairSys C x k) {z : ι → Letter} (hz : z ∈ C) (wz : weight z = 4)
    (meet : ∃ p, z (P.a p) ≠ 0 ∨ z (P.b p) ≠ 0) :
    (∃ p q, ∃ c : Letter, z = c • (P.pw p + P.pw q)) ∨ Nonempty (PairSys C x (k+1)) ∨
    (∃ p q, p ≠ q ∧ (ovl (P.pw p + P.pw q) z).card = 3) ∨
    (∃ e : Embed 7 ι, x ∈ e.image e7Code ∧ e.image e7Code ≤ C) := by
  have hd : ∀ p, inner (P.pw p) z = inner (P.pw P.i0) z := by
    intro p
    have := iso _ (P.mem' P.i0 p) _ hz
    rw [hin_add_left] at this
    exact ((letter_add_eq_zero _ _).mp this).symm
  set d := inner (P.pw P.i0) z with hd_def
  have hval : ∀ p, (P.s p)^2 * z (P.a p) + (P.t p)^2 * z (P.b p) = d := fun p => by
    rw [← P.inner_pw]; exact hd p
  have hother : ∀ p : Fin k, ∃ q, q ≠ p := fun p => by
    by_cases h : p = P.i0
    · exact ⟨P.i1, h ▸ P.i01.symm⟩
    · exact ⟨P.i0, Ne.symm h⟩
  have hprop : ∀ p q, p ≠ q → z (P.a p) ≠ 0 → z (P.b p) ≠ 0 → z (P.a q) ≠ 0 →
      z (P.b q) ≠ 0 → ∃ c : Letter, z = c • (P.pw p + P.pw q) := by
    intro p q hpq h1 h2 h3 h4
    apply prop_of_supp iso no2 (P.mem' p q) hz (P.weight_pw2 hpq)
    have := supp_of_card (z := z) (T := {P.a p, P.b p, P.a q, P.b q})
      (by
        intro m hm
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with e | e | e | e <;> subst e <;> assumption)
      (by rw [wz, P.card4 hpq])
    intro m hm
    rw [P.pw2_ne hpq]
    simpa using this m hm
  by_cases hd0 : d = 0
  · -- the pair sums vanish
    have heq : ∀ p, (P.s p)^2 * z (P.a p) = (P.t p)^2 * z (P.b p) := fun p =>
      (letter_add_eq_zero _ _).mp ((hval p).trans hd0)
    have hab : ∀ p, z (P.a p) ≠ 0 ↔ z (P.b p) ≠ 0 := by
      intro p
      have := heq p
      constructor
      · intro h hb'
        rw [hb', mul_zero] at this
        exact mul_ne_zero (letter_sq_ne _ (P.s_ne p)) h this
      · intro h ha'
        rw [ha', mul_zero] at this
        exact mul_ne_zero (letter_sq_ne _ (P.t_ne p)) h this.symm
    obtain ⟨p0, hp0a, hp0b⟩ : ∃ p, z (P.a p) ≠ 0 ∧ z (P.b p) ≠ 0 := by
      obtain ⟨p, hp | hp⟩ := meet
      · exact ⟨p, hp, (hab p).mp hp⟩
      · exact ⟨p, (hab p).mpr hp, hp⟩
    by_cases hq : ∃ q, q ≠ p0 ∧ z (P.a q) ≠ 0
    · obtain ⟨q, hqp, hqa⟩ := hq
      left
      obtain ⟨c, hc⟩ := hprop p0 q (Ne.symm hqp) hp0a hp0b hqa ((hab q).mp hqa)
      exact ⟨p0, q, c, hc⟩
    · push Not at hq
      have hzq : ∀ q, q ≠ p0 → z (P.a q) = 0 ∧ z (P.b q) = 0 := fun q hq' => by
        have h1 := hq q hq'
        refine ⟨h1, ?_⟩
        by_contra h2
        exact (hab q).mpr h2 h1
      right; left
      set c := (P.s p0)^2 * z (P.a p0) with hc_def
      have hc : c ≠ 0 := mul_ne_zero (letter_sq_ne _ (P.s_ne p0)) hp0a
      have hza : z (P.a p0) = P.s p0 * c := (letter_mul_sq _ _ (P.s_ne p0)).symm
      have hzb : z (P.b p0) = P.t p0 * c := by
        rw [hc_def, heq p0]; exact (letter_mul_sq _ _ (P.t_ne p0)).symm
      obtain ⟨o1, o2, ho12, ⟨hz1, h1a, h1b⟩, ⟨hz2, h2a, h2b⟩, hsupp⟩ :=
        two_more wz (P.a_ne_b p0 p0) hp0a hp0b
      have hno : ∀ o, z o ≠ 0 → o ≠ P.a p0 → o ≠ P.b p0 → ∀ q, P.a q ≠ o ∧ P.b q ≠ o := by
        intro o hzo hoa hob q
        by_cases hq' : q = p0
        · subst hq'; exact ⟨Ne.symm hoa, Ne.symm hob⟩
        · obtain ⟨e1, e2⟩ := hzq q hq'
          exact ⟨fun h => hzo (h ▸ e1), fun h => hzo (h ▸ e2)⟩
      have hsum : P.pw p0 + pairWord o1 o2 (c⁻¹ * z o1) (c⁻¹ * z o2) = c⁻¹ • z :=
        pairWord_sum_eq hc (P.a_ne_b p0 p0) (Ne.symm h1a) (Ne.symm h2a) (Ne.symm h1b)
          (Ne.symm h2b) ho12 hza hzb hsupp
      have hα : c⁻¹ * z o1 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hz1
      have hβ : c⁻¹ * z o2 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hz2
      refine ⟨P.extend o1 o2 _ _ hα hβ ho12 (hno o1 hz1 h1a h1b) (hno o2 hz2 h2a h2b) ?_⟩
      intro q
      have h1 := C.add_mem (P.mem' q p0) (C.smul_mem c⁻¹ hz)
      rw [← hsum] at h1
      convert h1 using 1
      rw [show P.pw q + P.pw p0 + (P.pw p0 + pairWord o1 o2 (c⁻¹ * z o1) (c⁻¹ * z o2)) =
        P.pw q + pairWord o1 o2 (c⁻¹ * z o1) (c⁻¹ * z o2) + (P.pw p0 + P.pw p0) by abel,
        add_self_fun, add_zero]
  · -- the pair sums are a common nonzero letter
    have hone : ∀ p, z (P.a p) ≠ 0 ∨ z (P.b p) ≠ 0 := by
      intro p
      by_contra hc
      push Not at hc
      apply hd0
      rw [← hval p, hc.1, hc.2]
      simp
    by_cases hfull : ∃ p, z (P.a p) ≠ 0 ∧ z (P.b p) ≠ 0
    · obtain ⟨p, hpa, hpb⟩ := hfull
      obtain ⟨q, hqp⟩ := hother p
      have hpq := Ne.symm hqp
      by_cases hq2 : z (P.a q) ≠ 0 ∧ z (P.b q) ≠ 0
      · left
        obtain ⟨c, hc⟩ := hprop p q hpq hpa hpb hq2.1 hq2.2
        exact ⟨p, q, c, hc⟩
      · right; right; left
        refine ⟨p, q, hpq, ?_⟩
        rcases hone q with hqa | hqb
        · have hqb : z (P.b q) = 0 := by by_contra h; exact hq2 ⟨hqa, h⟩
          have : ovl (P.pw p + P.pw q) z = {P.a p, P.b p, P.a q} := by
            ext m
            simp only [ovl, mem_filter, mem_univ, true_and, P.pw2_ne hpq, mem_insert,
              mem_singleton]
            constructor
            · rintro ⟨h1 | h1 | h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h1)
              · exact absurd (h1 ▸ hqb) h2
            · rintro (h | h | h) <;> subst h <;> simp [hpa, hpb, hqa]
          rw [this, card_insert_of_notMem, card_pair (P.b_ne_a p q)]
          simp [P.a_ne_b, P.a_inj, hpq]
        · have hqa : z (P.a q) = 0 := by by_contra h; exact hq2 ⟨h, hqb⟩
          have : ovl (P.pw p + P.pw q) z = {P.a p, P.b p, P.b q} := by
            ext m
            simp only [ovl, mem_filter, mem_univ, true_and, P.pw2_ne hpq, mem_insert,
              mem_singleton]
            constructor
            · rintro ⟨h1 | h1 | h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h1)
              · exact absurd (h1 ▸ hqa) h2
              · exact Or.inr (Or.inr h1)
            · rintro (h | h | h) <;> subst h <;> simp [hpa, hpb, hqb]
          rw [this, card_insert_of_notMem, card_pair (fun h => hpq (P.b_inj.mp h))]
          simp [P.a_ne_b, P.a_inj, hpq]
    · push Not at hfull
      right
      let f : Fin k → Bool := fun p => decide (z (P.a p) = 0)
      have hQ : ∀ p, z ((P.swap f).a p) ≠ 0 ∧ z ((P.swap f).b p) = 0 := by
        intro p
        simp only [swap, f]
        by_cases h : z (P.a p) = 0
        · simp only [h, decide_true, if_true]
          exact ⟨(hone p).resolve_left (not_not.mpr h), by simp [h]⟩
        · simp only [h, decide_false, Bool.false_eq_true, if_false]
          exact ⟨h, hfull p h⟩
      have hQa : ∀ p, z ((P.swap f).a p) = (P.swap f).s p * d := by
        intro p
        have h : ((P.swap f).s p)^2 * z ((P.swap f).a p) + ((P.swap f).t p)^2 *
            z ((P.swap f).b p) = d := by
          rw [← (P.swap f).inner_pw, P.swap_pw]; exact hd p
        rw [(hQ p).2, mul_zero, add_zero] at h
        rw [← h]
        exact (letter_mul_sq _ _ ((P.swap f).s_ne p)).symm
      rcases (P.swap f).single_hits no8 hz wz hd0 hQa (fun p => (hQ p).2) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-! ## The standard embedding of a paired system -/

def dsite (P : PairSys C x k) (i : Fin (2*k)) : ι :=
  if i.val % 2 = 0 then P.a ⟨i.val / 2, by have := i.isLt; omega⟩
  else P.b ⟨i.val / 2, by have := i.isLt; omega⟩

def dscale (P : PairSys C x k) (i : Fin (2*k)) : Letter :=
  if i.val % 2 = 0 then P.s ⟨i.val / 2, by have := i.isLt; omega⟩
  else P.t ⟨i.val / 2, by have := i.isLt; omega⟩

theorem dsite_inj (P : PairSys C x k) : Function.Injective P.dsite := by
  intro i j h
  simp only [dsite] at h
  split_ifs at h with hi hj hj
  · have := P.a_inj.mp h
    rw [Fin.mk.injEq] at this
    ext; omega
  · exact absurd h (P.a_ne_b _ _)
  · exact absurd h (P.b_ne_a _ _)
  · have := P.b_inj.mp h
    rw [Fin.mk.injEq] at this
    ext; omega

def toEmb (P : PairSys C x k) : Embed (2*k) ι where
  site := P.dsite
  inj := P.dsite_inj
  scale := P.dscale
  scale_ne i := by
    simp only [dscale]
    split_ifs
    · exact P.s_ne _
    · exact P.t_ne _

theorem dsite_even (P : PairSys C x k) (p : ℕ) (hp : p < k) :
    P.dsite ⟨2*p, by omega⟩ = P.a ⟨p, hp⟩ := by
  simp only [dsite]
  rw [if_pos (by omega)]
  congr 1
  ext
  simp only
  omega

theorem dsite_odd (P : PairSys C x k) (p : ℕ) (hp : p < k) :
    P.dsite ⟨2*p+1, by omega⟩ = P.b ⟨p, hp⟩ := by
  simp only [dsite]
  rw [if_neg (by omega)]
  congr 1
  ext
  simp only
  omega

theorem toEmb_pairInd (P : PairSys C x k) (p : ℕ) (hp : p < k) :
    P.toEmb.toLin (pairInd k p) = P.pw ⟨p, hp⟩ := by
  apply Embed.toLin_eq_of
  · intro i
    simp only [toEmb, dsite, dscale, pairInd]
    by_cases hpar : i.val % 2 = 0
    · simp only [hpar, if_true, P.pw_a]
      by_cases hip : i.val / 2 = p
      · have : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin k) = ⟨p, hp⟩ := Fin.ext hip
        rw [if_pos hip, if_pos this, this, mul_one]
      · have : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin k) ≠ ⟨p, hp⟩ :=
          fun h => hip (Fin.mk.inj h)
        rw [if_neg hip, if_neg this, mul_zero]
    · simp only [hpar, if_false, P.pw_b]
      by_cases hip : i.val / 2 = p
      · have : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin k) = ⟨p, hp⟩ := Fin.ext hip
        rw [if_pos hip, if_pos this, this, mul_one]
      · have : (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin k) ≠ ⟨p, hp⟩ :=
          fun h => hip (Fin.mk.inj h)
        rw [if_neg hip, if_neg this, mul_zero]
  · intro m hm
    rw [P.pw_apply, if_neg, if_neg, add_zero]
    · intro h
      apply hm ⟨2*p+1, by omega⟩
      rw [h]; exact P.dsite_odd p hp
    · intro h
      apply hm ⟨2*p, by omega⟩
      rw [h]; exact P.dsite_even p hp

theorem toEmbed (P : PairSys C x k) : ∃ e : Embed (2*k) ι,
    (∀ i, ∃ p, e.site i = P.a p ∨ e.site i = P.b p) ∧
    (∀ p q : Fin k, P.pw p + P.pw q ∈ e.image (dCode k)) ∧ e.image (dCode k) ≤ C := by
  refine ⟨P.toEmb, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨i.val / 2, by have := i.isLt; omega⟩, ?_⟩
    change P.dsite i = _ ∨ P.dsite i = _
    simp only [dsite]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro p q
    rw [← P.toEmb_pairInd p.val p.isLt, ← P.toEmb_pairInd q.val q.isLt, ← map_add]
    exact P.toEmb.toLin_mem_image (pairInd_add_mem p.isLt q.isLt)
  · rw [Embed.image, dCode, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hu
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hu
    have hk : 0 < k := by omega
    rw [dRow_eq (by omega), map_add, P.toEmb_pairInd 0 hk, P.toEmb_pairInd j (by omega)]
    exact P.mem' _ _

end PairSys

end

end Bound27
