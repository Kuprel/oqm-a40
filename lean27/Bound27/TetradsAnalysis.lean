import Bound27.TetradsPairs

/-!
# A weight-four word meeting a paired system

Orthogonality to the sums of pair words makes the pair sums of the word equal. If they
vanish, the word is either in the system or extends it by a new pair. Otherwise the word
meets every pair, and either it meets a tetrad of the system in three sites, or it gives a
larger paired system (two pairs), the block `E₇` (three pairs), or a self-orthogonal
subcode of dimension four on eight sites (four pairs).
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

/-- Common nonzero sites. -/
def ovl (u z : ι → Letter) : Finset ι := univ.filter fun m => u m ≠ 0 ∧ z m ≠ 0

theorem two_more {z : ι → Letter} (wz : weight z = 4) {u1 u2 : ι} (h12 : u1 ≠ u2)
    (h1 : z u1 ≠ 0) (h2 : z u2 ≠ 0) :
    ∃ o1 o2, o1 ≠ o2 ∧ (z o1 ≠ 0 ∧ o1 ≠ u1 ∧ o1 ≠ u2) ∧ (z o2 ≠ 0 ∧ o2 ≠ u1 ∧ o2 ≠ u2) ∧
      ∀ m, z m ≠ 0 → m = u1 ∨ m = u2 ∨ m = o1 ∨ m = o2 := by
  have hR : (((supp z).erase u1).erase u2).card = 2 := by
    rw [card_erase_of_mem (by simp [Ne.symm h12, h2]), card_erase_of_mem (by simp [h1]),
      ← weight_eq, wz]
  obtain ⟨o1, o2, ho12, hR'⟩ := card_eq_two.mp hR
  have hmem : ∀ m, m ∈ ((supp z).erase u1).erase u2 ↔ m = o1 ∨ m = o2 := by
    intro m; rw [hR']; simp
  have k1 := (hmem o1).mpr (Or.inl rfl)
  have k2 := (hmem o2).mpr (Or.inr rfl)
  simp only [mem_erase, mem_supp] at k1 k2
  refine ⟨o1, o2, ho12, ⟨k1.2.2, k1.2.1, k1.1⟩, ⟨k2.2.2, k2.2.1, k2.1⟩, ?_⟩
  intro m hm
  by_cases e1 : m = u1
  · exact Or.inl e1
  by_cases e2 : m = u2
  · exact Or.inr (Or.inl e2)
  have := (hmem m).mp (by simp [e1, e2, hm])
  tauto

theorem one_more {z : ι → Letter} (wz : weight z = 4) {u1 u2 u3 : ι} (h12 : u1 ≠ u2)
    (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (h1 : z u1 ≠ 0) (h2 : z u2 ≠ 0) (h3 : z u3 ≠ 0) :
    ∃ o, z o ≠ 0 ∧ o ≠ u1 ∧ o ≠ u2 ∧ o ≠ u3 ∧
      ∀ m, z m ≠ 0 → m = u1 ∨ m = u2 ∨ m = u3 ∨ m = o := by
  obtain ⟨o1, o2, ho12, ⟨z1, a1, b1⟩, ⟨z2, a2, b2⟩, hs⟩ := two_more wz h12 h1 h2
  have := hs u3 h3
  rcases this with e | e | e | e
  · exact absurd e (Ne.symm h13)
  · exact absurd e (Ne.symm h23)
  · subst e
    refine ⟨o2, z2, a2, b2, Ne.symm ho12, ?_⟩
    intro m hm; rcases hs m hm with e | e | e | e <;> tauto
  · subst e
    refine ⟨o1, z1, a1, b1, ho12, ?_⟩
    intro m hm; rcases hs m hm with e | e | e | e <;> tauto

/-- Two pair words whose letters are those of `c⁻¹ • z`. -/
theorem pairWord_sum_eq {z : ι → Letter} {u1 u2 o1 o2 : ι} {σ1 σ2 c : Letter} (hc : c ≠ 0)
    (d12 : u1 ≠ u2) (d1o1 : u1 ≠ o1) (d1o2 : u1 ≠ o2) (d2o1 : u2 ≠ o1) (d2o2 : u2 ≠ o2)
    (do12 : o1 ≠ o2) (h1 : z u1 = σ1 * c) (h2 : z u2 = σ2 * c)
    (hsupp : ∀ m, z m ≠ 0 → m = u1 ∨ m = u2 ∨ m = o1 ∨ m = o2) :
    pairWord u1 u2 σ1 σ2 + pairWord o1 o2 (c⁻¹ * z o1) (c⁻¹ * z o2) = c⁻¹ • z := by
  have hcc : ∀ σ : Letter, c⁻¹ * (σ * c) = σ := fun σ => by
    rw [mul_comm σ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  funext m
  simp only [Pi.add_apply, pairWord_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e1 : m = u1
  · subst e1; simp [d12, d1o1, d1o2, h1, hcc]
  by_cases e2 : m = u2
  · subst e2; simp [d2o1, d2o2, e1, h2, hcc]
  by_cases e3 : m = o1
  · subst e3; simp [do12, e1, e2]
  by_cases e4 : m = o2
  · subst e4; simp [e1, e2, e3]
  have : z m = 0 := by
    by_contra h; rcases hsupp m h with e | e | e | e <;> contradiction
  simp [e1, e2, e3, e4, this]

theorem le_finrank_of_indep {r : ℕ} {S : Finset ι} (v : Fin r → ι → Letter)
    (hv : LinearIndependent Letter v) (hS : ∀ i, v i ∈ supported C S) :
    r ≤ Module.finrank Letter (supported C S) := by
  have : LinearIndependent Letter (fun i => (⟨v i, hS i⟩ : supported C S)) :=
    LinearIndependent.of_comp (supported C S).subtype hv
  simpa using this.fintype_card_le_finrank

theorem e7r_table : e7r 0 = ![1,0,1,0,1,0,1] ∧ e7r 1 = ![0,1,1,0,0,1,1] ∧
    e7r 2 = ![0,0,0,1,1,1,1] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The new pairs of `grow2` in terms of the old pairs and two outside sites. -/
def g3 : Fin 3 ⊕ Fin 3 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 :=
  Sum.elim ![.inl (.inl 0), .inl (.inr 0), .inr 0] ![.inl (.inl 1), .inl (.inr 1), .inr 1]

theorem g3_inj : Function.Injective g3 := by decide

/-- The sites of `E₇` in terms of three pairs and one outside site. -/
def g7 : Fin 7 → Option (Fin 3 ⊕ Fin 3) :=
  ![none, some (.inr 1), some (.inl 1), some (.inr 2), some (.inl 2), some (.inr 0), some (.inl 0)]

theorem g7_inj : Function.Injective g7 := by decide

namespace PairSys
variable {x : ι → Letter} {k : ℕ}

theorem x_two (P : PairSys C x 2) : x = P.pw 0 + P.pw 1 := by
  have key : ∀ i j : Fin 2, i ≠ j → P.pw i + P.pw j = P.pw 0 + P.pw 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [add_comm]
  exact P.hx'.trans (key _ _ P.i01)

/-- Two pairs and a word meeting each pair once give three pairs. -/
theorem grow2 (P : PairSys C x 2) {z : ι → Letter} (hz : z ∈ C) (wz : weight z = 4)
    {d : Letter} (hd : d ≠ 0) (ha : ∀ p, z (P.a p) = P.s p * d) (hb : ∀ p, z (P.b p) = 0) :
    Nonempty (PairSys C x 3) := by
  have hza : ∀ p, z (P.a p) ≠ 0 := fun p => by rw [ha]; exact mul_ne_zero (P.s_ne p) hd
  have h01 : P.a 0 ≠ P.a 1 := fun h => absurd (P.a_inj.mp h) (by decide)
  obtain ⟨o1, o2, ho12, ⟨hz1, h1a0, h1a1⟩, ⟨hz2, h2a0, h2a1⟩, hsupp⟩ :=
    two_more wz h01 (hza 0) (hza 1)
  have hb1 : ∀ p, P.b p ≠ o1 := fun p h => hz1 (h ▸ hb p)
  have hb2 : ∀ p, P.b p ≠ o2 := fun p h => hz2 (h ▸ hb p)
  have hxeq := P.x_two
  have hsum := pairWord_sum_eq (σ1 := P.s 0) (σ2 := P.s 1) hd h01 (Ne.symm h1a0) (Ne.symm h2a0)
    (Ne.symm h1a1) (Ne.symm h2a1) ho12 (ha 0) (ha 1) hsupp
  -- the new sites, as old sites and two outside sites
  have hF : Function.Injective (Sum.elim (Sum.elim P.a P.b) ![o1, o2]) := by
    apply Function.Injective.sumElim P.inj
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro v j
      rcases v with p | p <;> fin_cases j <;> fin_cases p <;>
        simp [h1a0, h1a1, h2a0, h2a1, hb1, hb2, Ne.symm h1a0, Ne.symm h1a1, Ne.symm h2a0,
          Ne.symm h2a1]
  have hinj : Function.Injective (Sum.elim ![P.a 0, P.b 0, o1] ![P.a 1, P.b 1, o2]) := by
    have heq : Sum.elim ![P.a 0, P.b 0, o1] ![P.a 1, P.b 1, o2] =
        Sum.elim (Sum.elim P.a P.b) ![o1, o2] ∘ g3 := by
      funext v; rcases v with p | p <;> fin_cases p <;> rfl
    rw [heq]
    exact hF.comp g3_inj
  refine ⟨{
    a := ![P.a 0, P.b 0, o1]
    b := ![P.a 1, P.b 1, o2]
    s := ![P.s 0, P.t 0, d⁻¹ * z o1]
    t := ![P.s 1, P.t 1, d⁻¹ * z o2]
    inj := hinj
    s_ne := ?_
    t_ne := ?_
    i0 := 0
    i1 := 1
    i01 := by decide
    hx := ?_
    mem := ?_ }⟩
  · intro p; fin_cases p <;> simp [P.s_ne, P.t_ne, hd, hz1]
  · intro p; fin_cases p <;> simp [P.s_ne, P.t_ne, hd, hz2]
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine hxeq.trans ?_
    simp only [pw, pairWord]
    abel
  · apply pair_sums _ 0
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, add_self_fun]; exact C.zero_mem
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx := P.x_mem
      rw [hxeq] at hx
      convert hx using 1
      simp only [pw, pairWord]
      abel
    · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons]
      rw [hsum]
      exact C.smul_mem _ hz

/-- Three pairs and a word meeting each pair once give the block `E₇`. -/
theorem toE7 (P : PairSys C x 3) {z : ι → Letter} (hz : z ∈ C) (wz : weight z = 4)
    {d : Letter} (hd : d ≠ 0) (ha : ∀ p, z (P.a p) = P.s p * d) (hb : ∀ p, z (P.b p) = 0) :
    ∃ e : Embed 7 ι, x ∈ e.image e7Code ∧ e.image e7Code ≤ C := by
  have hza : ∀ p, z (P.a p) ≠ 0 := fun p => by rw [ha]; exact mul_ne_zero (P.s_ne p) hd
  have hai : ∀ p q, P.a p = P.a q ↔ p = q := fun p q => P.a_inj
  obtain ⟨o, hzo, ho0, ho1, ho2, hsupp⟩ := one_more wz (u1 := P.a 0) (u2 := P.a 1) (u3 := P.a 2)
    (by simp [hai]) (by simp [hai]) (by simp [hai]) (hza 0) (hza 1) (hza 2)
  have hbo : ∀ p, P.b p ≠ o := fun p h => hzo (h ▸ hb p)
  have hao : ∀ p, P.a p ≠ o := by
    intro p; fin_cases p
    · exact Ne.symm ho0
    · exact Ne.symm ho1
    · exact Ne.symm ho2
  have hF : Function.Injective (fun v : Option (Fin 3 ⊕ Fin 3) => v.elim o (Sum.elim P.a P.b)) := by
    intro v w h
    rcases v with _ | (p | p) <;> rcases w with _ | (q | q) <;>
      simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr] at h
    · rfl
    · exact absurd h.symm (hao q)
    · exact absurd h.symm (hbo q)
    · exact absurd h (hao p)
    · rw [P.a_inj.mp h]
    · exact absurd h (P.a_ne_b p q)
    · exact absurd h (hbo p)
    · exact absurd h (P.b_ne_a p q)
    · rw [P.b_inj.mp h]
  have hscale : ∀ v : Option (Fin 3 ⊕ Fin 3),
      v.elim (d⁻¹ * z o) (Sum.elim P.s P.t) ≠ 0 := by
    rintro (_ | (p | p))
    · exact mul_ne_zero (inv_ne_zero hd) hzo
    · exact P.s_ne p
    · exact P.t_ne p
  obtain ⟨e, hes, hesc⟩ : ∃ e : Embed 7 ι, (∀ i, e.site i = (g7 i).elim o (Sum.elim P.a P.b)) ∧
      (∀ i, e.scale i = (g7 i).elim (d⁻¹ * z o) (Sum.elim P.s P.t)) :=
    ⟨⟨fun i => (g7 i).elim o (Sum.elim P.a P.b), hF.comp g7_inj,
      fun i => (g7 i).elim (d⁻¹ * z o) (Sum.elim P.s P.t), fun i => hscale _⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsite : ∀ m, (∀ i, e.site i ≠ m) → m ≠ o ∧ ∀ p, m ≠ P.a p ∧ m ≠ P.b p := by
    intro m hm
    refine ⟨fun h => hm 0 (by simp [hes, g7, h]), fun p => ?_⟩
    fin_cases p
    · exact ⟨fun h => hm 6 (by simp [hes, g7, h]), fun h => hm 5 (by simp [hes, g7, h])⟩
    · exact ⟨fun h => hm 2 (by simp [hes, g7, h]), fun h => hm 1 (by simp [hes, g7, h])⟩
    · exact ⟨fun h => hm 4 (by simp [hes, g7, h]), fun h => hm 3 (by simp [hes, g7, h])⟩
  have hcc : ∀ σ : Letter, d⁻¹ * (σ * d) = σ := fun σ => by
    rw [mul_comm σ, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  obtain ⟨t0, t1, t2⟩ := e7r_table
  have r0 : e.toLin (e7r 0) = d⁻¹ • z := by
    apply e.toLin_eq_of
    · intro i
      fin_cases i <;> simp [hes, hesc, g7, t0, ha, hb, hcc]
    · intro m hm
      obtain ⟨hmo, hm'⟩ := hsite m hm
      have : z m = 0 := by
        by_contra h
        rcases hsupp m h with e1 | e1 | e1 | e1
        · exact (hm' 0).1 e1
        · exact (hm' 1).1 e1
        · exact (hm' 2).1 e1
        · exact hmo e1
      simp [this]
  have r1 : e.toLin (e7r 1) = P.pw 1 + P.pw 0 := by
    apply e.toLin_eq_of
    · intro i
      fin_cases i <;> simp [hes, hesc, g7, t1, P.pw_a, P.pw_b, P.pw_apply, hbo, hao,
        Ne.symm (hbo _), Ne.symm (hao _)]
    · intro m hm
      obtain ⟨_, hm'⟩ := hsite m hm
      simp [P.pw_apply, (hm' 0).1, (hm' 0).2, (hm' 1).1, (hm' 1).2]
  have r2 : e.toLin (e7r 2) = P.pw 2 + P.pw 0 := by
    apply e.toLin_eq_of
    · intro i
      fin_cases i <;> simp [hes, hesc, g7, t2, P.pw_a, P.pw_b, P.pw_apply, hbo, hao,
        Ne.symm (hbo _), Ne.symm (hao _)]
    · intro m hm
      obtain ⟨_, hm'⟩ := hsite m hm
      simp [P.pw_apply, (hm' 0).1, (hm' 0).2, (hm' 2).1, (hm' 2).2]
  have hrow : ∀ b, e.toLin (e7r b) ∈ e.image e7Code := fun b =>
    e.toLin_mem_image (by rw [e7Code_eq]; exact Submodule.subset_span ⟨b, rfl⟩)
  refine ⟨e, ?_, ?_⟩
  · have hall : ∀ i j, P.pw i + P.pw j ∈ e.image e7Code := by
      apply pair_sums _ 0
      intro j
      fin_cases j
      · simp only [Fin.zero_eta, add_self_fun]; exact Submodule.zero_mem _
      · simp only [Fin.mk_one]; rw [add_comm, ← r1]; exact hrow 1
      · simp only [Fin.reduceFinMk]; rw [add_comm, ← r2]; exact hrow 2
    exact P.hx' ▸ hall _ _
  · rw [e7Code_eq]
    apply e.image_span_le
    intro b
    fin_cases b
    · simp only [Fin.zero_eta]; rw [r0]; exact C.smul_mem _ hz
    · simp only [Fin.mk_one]; rw [r1]; exact P.mem' _ _
    · simp only [Fin.reduceFinMk]; rw [r2]; exact P.mem' _ _

/-- Four pairs and a word meeting each pair once give four independent words on eight sites. -/
theorem no_eight (P : PairSys C x 4) {z : ι → Letter} (hz : z ∈ C) (wz : weight z = 4)
    {d : Letter} (hd : d ≠ 0) (ha : ∀ p, z (P.a p) = P.s p * d) (hb : ∀ p, z (P.b p) = 0)
    (no8 : ∀ S : Finset ι, S.card = 8 → Module.finrank Letter (supported C S) < 4) : False := by
  have hza : ∀ p, z (P.a p) ≠ 0 := fun p => by rw [ha]; exact mul_ne_zero (P.s_ne p) hd
  set S := univ.image (Sum.elim P.a P.b) with hSdef
  have hS : S.card = 8 := by rw [card_image_of_injective _ P.inj]; simp
  have haS : ∀ p, P.a p ∈ S := fun p => mem_image.mpr ⟨.inl p, mem_univ _, rfl⟩
  have hbS : ∀ p, P.b p ∈ S := fun p => mem_image.mpr ⟨.inr p, mem_univ _, rfl⟩
  have hzS : ∀ m, z m ≠ 0 → m ∈ S := by
    have := supp_of_card (z := z) (T := univ.image P.a) (by simp [hza]) (by
      rw [card_image_of_injective _ (fun p q h => P.a_inj.mp h), wz]; simp)
    intro m hm
    obtain ⟨p, _, rfl⟩ := mem_image.mp (this m hm)
    exact haS p
  have hpwS : ∀ p q, p ≠ q → ∀ m, (P.pw p + P.pw q) m ≠ 0 → m ∈ S := by
    intro p q hpq m hm
    rcases (P.pw2_ne hpq).mp hm with e | e | e | e <;> subst e <;> simp [haS, hbS]
  let v : Fin 4 → ι → Letter := ![P.pw 0 + P.pw 1, P.pw 0 + P.pw 2, P.pw 0 + P.pw 3, z]
  have hvS : ∀ i, v i ∈ supported C S := by
    intro i
    refine mem_supported.mpr ⟨?_, ?_⟩
    · fin_cases i
      · exact P.mem' _ _
      · exact P.mem' _ _
      · exact P.mem' _ _
      · exact hz
    · intro m hm
      by_contra h
      fin_cases i
      · exact hm (hpwS 0 1 (by decide) m h)
      · exact hm (hpwS 0 2 (by decide) m h)
      · exact hm (hpwS 0 3 (by decide) m h)
      · exact hm (hzS m h)
  have hind : LinearIndependent Letter v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have e1 := congrFun hg (P.b 1)
    have e2 := congrFun hg (P.b 2)
    have e3 := congrFun hg (P.b 3)
    have e0 := congrFun hg (P.a 0)
    simp [v, P.pw_a, P.pw_b, hb, ha, P.t_ne, P.s_ne] at e1 e2 e3 e0
    intro i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · simp [e1, e2, e3, P.s_ne, hd] at e0; exact e0
  have h1 := le_finrank_of_indep v hind hvS
  have h2 := no8 S hS
  omega

end PairSys

end

end Bound27
