import A40.Realization

/-!
# Four cosets suffice

Use the action of the inverse decoder. Exactly 2^m labels contribute to
the success tally and each of the three logical moments. No Choi state
classification is needed.
-/

open A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
variable {n m : ℕ} {D E : Action n}

theorem Action.injective (h : D.law) : Function.Injective D.image := by
  obtain ⟨U,hu,hD⟩ := Action.realize h
  intro s r he
  by_contra hn
  have tr : (D.word s * D.word r).trace = 0 := by
    rw [← Action.agrees_word.mp hD, ← Action.agrees_word.mp hD]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu.1, one_mul]
    rw [← Matrix.mul_assoc (pauliString s), ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc,hu.1,one_mul,trace_pauliString_mul,if_neg hn]
  simp [Action.word, he, Matrix.trace_smul,
    trace_pauliString_mul] at tr

noncomputable section
def Action.perm (h : D.law) : Equiv.Perm (Labels n) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Action.injective h,rfl⟩)

structure Inverse (D E : Action n) : Prop where
  left : ∀ s, E.image (D.image s) = s
  right : ∀ s, D.image (E.image s) = s
  sign : ∀ s, E.minus (D.image s) = D.minus s

theorem Inverse.symm (h : Inverse D E) : Inverse E D :=
  ⟨h.right,h.left, fun s => by rw [← h.sign (E.image s), h.right]⟩

theorem Action.exists_inverse (h : D.law) : ∃ E : Action n, E.law ∧ Inverse D E := by
  let e := (Action.perm h).symm
  have hl (s) : e (D.image s) = s := (Action.perm h).symm_apply_apply s
  have hr (s) : D.image (e s) = s := (Action.perm h).apply_symm_apply s
  let E : Action n := ⟨e,fun s => D.minus (e s)⟩
  have he : Inverse D E := ⟨hl,hr,fun s => congrArg D.minus (hl s)⟩
  obtain ⟨U,hu,hD⟩ := Action.realize h
  have ha : E.agrees Uᴴ := by
    intro s
    have eq : Uᴴ * (U * pauliString (E.image s) * Uᴴ) * U = pauliString (E.image s) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu.1, one_mul, mul_one]
    rw [hD, he.right s, he.symm.sign s] at eq
    rw [Matrix.conjTranspose_conjTranspose]
    split
    next h' => apply neg_eq_iff_eq_neg.mp; simpa [h'] using eq
    next h' => simpa [h'] using eq
  have hu' : Magic.clifford Uᴴ := by
    refine ⟨by rw [conjTranspose_conjTranspose,hu.2.1],by rw [conjTranspose_conjTranspose,hu.1],
      fun s => ⟨E.image s,?_⟩⟩
    rw [ha s]
    split <;> simp
  exact ⟨E,Action.law_of_agrees ha hu',he⟩

def label (a : Fin 4) (x : Bits m) : Labels (m+1) :=
  Fin.cons a (fun i => if x i = 0 then 0 else 3)

@[simp] theorem label_zero (a : Fin 4) (x : Bits m) : label a x 0 = a := Fin.cons_zero _ _
@[simp] theorem label_succ (a : Fin 4) (x : Bits m) (i : Fin m) :
    label a x i.succ = if x i = 0 then 0 else 3 := Fin.cons_succ _ _ _

@[simp] theorem label_hits (a : Fin 4) (x : Bits m) : hits (label a x) := by
  intro i hi
  cases i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i => rw [label_succ]; split <;> simp

def pack (p : Fin 4 × Bits m) := label p.1 p.2

theorem pack_inj : Function.Injective (pack (m := m)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  change label a x = label b y at he
  refine Prod.ext (by simpa using congrFun he 0) ?_
  change x = y
  funext i
  have h := congrFun he i.succ
  simp only [label_succ] at h
  generalize x i = k at *
  generalize y i = l at *
  fin_cases k <;> fin_cases l <;> simp_all

theorem pack_range (s : Labels (m+1)) (h : hits s) : s ∈ Set.range pack := by
  refine ⟨⟨s 0, fun i => if s i.succ = 0 then 0 else 1⟩,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [pack]
  | succ i =>
    rcases h i.succ (Fin.succ_ne_zero _) with he|he <;> simp [pack,he]

def contribution (D : Action (m+1)) (s : Labels (m+1)) : ℝ :=
  Real.sqrt 7 ^ (m+1-weight (D.image s)) * (if D.minus s then -1 else 1)

def coset (D : Action (m+1)) (a : Fin 4) : ℝ :=
  ∑ x : Bits m, contribution D (label a x)

theorem tally_cosets {F R : Action (m+1)} (hr : R.law) (inv : Inverse R F) (k : Bool) :
    tally F k = ∑ a : Fin 4, if decide (a ≠ 0) = k then coset R a else 0 := by
  let f := fun s : Labels (m+1) =>
    (Real.sqrt 7)^(m+1-weight s) * (coeff F k s : ℝ)
  let g := fun p : Fin 4 × Bits m =>
    if decide (p.1 ≠ 0) = k then contribution R (pack p) else 0
  have eq : (∑ p, g p) = ∑ s, f (R.image s) := by
    refine Fintype.sum_of_injective pack pack_inj _ _ ?_ ?_
    · intro s hs
      have h' : ¬ hits s := fun h => hs (pack_range s h)
      simp [f,coeff,inv.left,h']
    · rintro ⟨a,x⟩
      simp only [g,pack]
      cases hh : R.minus (label a x) <;> simp [f,coeff,contribution,inv.left,inv.sign,hh]
  change (∑ s, f s) = _
  rw [← Equiv.sum_comp (Action.perm hr) f, ← show (∑ p, g p) = ∑ s, f (Action.perm hr s) from eq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [g,pack,coset]
  split <;> simp_all only [Finset.sum_const_zero]

def beats (R : Action (m+1)) : Prop :=
  0 < coset R 0 ∧ 3 * coset R 0 < Real.sqrt 7 * (coset R 1 + coset R 2 + coset R 3)

theorem wins_iff_beats {F R : Action (m+1)} (hr : R.law) (inv : Inverse R F) :
    wins F ↔ beats R := by
  simp [wins,tally_cosets hr inv,Fin.sum_univ_four,beats]

theorem coset_criterion : magicStateThreshold ↔
    ∃ m, ∃ R : Action (m+1), R.law ∧ beats R := by
  simp only [finite_criterion,pass_iff]
  constructor
  · rintro ⟨m,F,hF,h⟩
    obtain ⟨R,hr,inv⟩ := Action.exists_inverse hF
    exact ⟨m,R,hr,(wins_iff_beats hr inv.symm).mp h⟩
  · rintro ⟨m,R,hr,h⟩
    obtain ⟨F,hF,inv⟩ := Action.exists_inverse hr
    exact ⟨m,F,hF,(wins_iff_beats hr inv).mpr h⟩

#print axioms coset_criterion
end
end A40
