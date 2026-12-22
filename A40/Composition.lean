import A40.Blocks

/-!
# The four output moments of a composite branch

This is an exact identity of unnormalized moments. No independence is
assumed of the measured bits within a block.
-/
open A40.ManyBitPauli
namespace A40
noncomputable section
variable {m k n : ℕ}

def transform (D : Action (m+1)) (v : Fin (m+1) → Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  ∑ x : Bits m, Blocks.sign (D.minus (label a x)) *
    ∏ i, v i (D.image (label a x) i)

namespace Blocks
variable (l : Layout m k n)

def extra (z : Bits n) : Bits (n+1) := Fin.cons 0 z

def split (z : Bits n) : Bits m × (Fin (m+1) → Bits k) :=
  (fun i => extra z (l.e (i.succ,0)),fun i j => extra z (l.e (i,j.succ)))

theorem split_inj : Function.Injective (split l) := by
  intro u v h
  have eq : extra u = extra v := by
    funext j
    obtain ⟨⟨a,b⟩,rfl⟩ := l.e.surjective j
    cases b using Fin.cases with
    | zero =>
      cases a using Fin.cases with
      | zero => simp [l.origin,extra]
      | succ a => exact congrFun (congrArg Prod.fst h) a
    | succ b => exact congrFun (congrFun (congrArg Prod.snd h) a) b
  funext i
  simpa [extra] using congrFun eq i.succ

include l in
theorem size : n = width m k := by
  have h := Fintype.card_congr l.e
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  unfold width
  nlinarith

def splitEquiv : Bits n ≃ (Bits m × (Fin (m+1) → Bits k)) :=
  Equiv.ofBijective (split l) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨split_inj l, by
      simp only [Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      rw [size l,width,pow_add,mul_comm (m+1),pow_mul]⟩)

theorem away (z : Bits n) (a : Fin 4) (i j) (h : (i,j) ≠ ((0,0) : Fin (m+1) × Fin (k+1))) :
    label a z (l.e (i,j)) = if extra z (l.e (i,j)) = 0 then 0 else 3 := by
  have h' : l.e (i,j) ≠ 0 := by rw [← l.origin]; exact l.e.injective.ne h
  generalize l.e (i,j) = b at *
  cases b using Fin.cases with
  | zero => exact False.elim (h' rfl)
  | succ b => simp [extra]

theorem split_head (z : Bits n) (a : Fin 4) :
    head l (label a z) = label a (split l z).1 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [head,row,l.origin]
  | succ i =>
    rw [label_succ]
    exact away l z a i.succ 0 (by simp)

theorem split_row (D : Action (m+1)) (z : Bits n) (a : Fin 4) (i) :
    row l ((outer l D).image (label a z)) i =
      label (D.image (label a (split l z).1) i) ((split l z).2 i) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [outer_head,split_head,label_zero]
  | succ j =>
    rw [outer_tail,label_succ]
    exact away l z a i j.succ (by simp)

def base (b : Fin 4) : ℝ := if b = 0 then Real.sqrt 7 else 1

theorem scale (s : Labels n) : Real.sqrt 7 ^ (n-weight s) = ∏ i, base (s i) := by
  have eq : n-weight s = (Finset.univ.filter fun i => s i = 0).card := by
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => s i = 0)
    rw [Finset.card_univ,Fintype.card_fin] at h
    change (Finset.univ.filter fun i => s i = 0).card + weight s = n at h
    omega
  rw [eq,← Finset.prod_const, Finset.prod_filter]
  rfl

theorem factor (D : Action (m+1)) (s) :
    contribution D s = sign (D.minus s) * ∏ i, base (D.image s i) := by
  rw [contribution,scale,mul_comm]
  rfl

theorem parallel_factor (E : Fin (m+1) → Action (k+1)) (s) :
    contribution (parallel l E) s = ∏ i, contribution (E i) (row l s i) := by
  simp only [factor, Finset.prod_mul_distrib]
  rw [← Equiv.prod_comp l.e (fun j => base ((parallel l E).image s j)),Fintype.prod_prod_type]
  congr 1
  · exact parity_sign (fun i => (E i).minus (row l s i))
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (fun y : Labels (k+1) => ∏ j, base (y j)) (parallel_row l E s i)

theorem sequential (D E : Action (n+1)) (s) :
    contribution (thenDo D E) s = sign (D.minus s) * contribution E (D.image s) := by
  simp only [factor,thenDo,sign_xor,mul_assoc]

def combine (D : Action (m+1)) (E : Fin (m+1) → Action (k+1)) : Action (n+1) :=
  thenDo (outer l D) (parallel l E)

theorem combine_law {D : Action (m+1)} {E : Fin (m+1) → Action (k+1)}
    (hd : D.law) (he : ∀ i, (E i).law) : (combine l D E).law :=
  then_law (outer_law l hd) (parallel_law l he)

theorem moments (D : Action (m+1)) (E : Fin (m+1) → Action (k+1)) (a : Fin 4) :
    coset (combine l D E) a = transform D (fun i => coset (E i)) a := by
  let f := fun p : Bits m × (Fin (m+1) → Bits k) => sign (D.minus (label a p.1)) *
    ∏ i, contribution (E i) (label (D.image (label a p.1) i) (p.2 i))
  have he : coset (combine l D E) a = ∑ p, f p := by
    refine Fintype.sum_equiv (splitEquiv l) _ f (fun z => ?_)
    rw [combine,sequential,parallel_factor]
    simp only [split_row]
    change sign (D.minus (head l (label a z))) * _ = _
    rw [split_head]
    rfl
  rw [he,Fintype.sum_prod_type]
  simp only [f, transform,coset,Fintype.prod_sum,Finset.mul_sum]

#print axioms moments
end Blocks
end
end A40
