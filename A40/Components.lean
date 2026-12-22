import A40.Positive

/-!
# The four individual Pauli moments of the selected qubit
-/
open A40 A40.ManyBitPauli A40.Pauli Matrix UnsolvedTargets

namespace A40
noncomputable section
variable {m : ℕ}

def component (F : Action (m+1)) (a : Fin 4) (s : Labels (m+1)) : ℤ :=
  if hits (F.image s) ∧ a = F.image s 0 then
    if F.minus s then -1 else 1
  else 0

theorem on_component {F : Action (m+1)} {U : Register (m+1)} (h : F.agrees U)
    (a : Fin 4) (s : Labels (m+1)) :
    probe (pauli4 a) (U * pauliString s * Uᴴ) = 2 * (component F a s : ℂ) := by
  have neg (M : Register (m+1)) : block (-M) = -block M := rfl
  rw [probe,h s,component]
  simp only [← read_iff]
  cases he : F.minus s <;> rcases read_real (F.image s) with hs|hs <;>
    simp [neg, on_word, hs, pauli4_mul_trace]
  split <;> simp_all

theorem measured {D F : Action (m+1)} {U : Register (m+1)} (hd : D.law)
    (inv : Inverse D F) (hf : F.agrees U) (a : Fin 4) :
    (2^m * Real.sqrt 7^(m+1)) * (pauli4 a * Magic.accepted U).trace.re = coset D a := by
  let f := fun s => Real.sqrt 7 ^ (m+1-weight s) * (component F a s : ℝ)
  have he : coset D a = ∑ s, f (D.image s) := by
    have hi : Function.Injective (fun x : Bits m => label a x) := by
      intro x y h
      exact congrArg Prod.snd (pack_inj (show pack (a,x) = pack (a,y) from h))
    refine Fintype.sum_of_injective _ hi _ _ ?_ ?_
    · intro s hs
      have hn : ¬(hits s ∧ a = s 0) := by
        rintro ⟨hu,ha⟩
        obtain ⟨⟨b,y⟩,hy⟩ := pack_range s hu
        apply hs
        refine ⟨y,?_⟩
        have hb : a = b := by simpa [← hy,pack] using ha
        rw [hb]
        exact hy
      simp [f,component,inv.left,hn]
    · intro x
      cases h : D.minus (label a x) <;> simp [contribution,f,component,inv.left,inv.sign,h]
  rw [he,show (∑ s, f (D.image s)) = ∑ s, f s from Equiv.sum_comp (Action.perm hd) f,
      linear,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [on_component hf]
  exact scale_moment s _

theorem pauli_coords (M : BitMat) (h : M 1 0 = star (M 0 1)) :
    (pauli4 0 * M).trace.re = (M 0 0).re + (M 1 1).re ∧
    (pauli4 1 * M).trace.re = 2*(M 0 1).re ∧
    (pauli4 2 * M).trace.re = -2*(M 0 1).im ∧
    (pauli4 3 * M).trace.re = (M 0 0).re - (M 1 1).re := by
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h]
  simp [pauli4,Qubit.σx,Qubit.σy,Qubit.σz]
  (repeat' constructor) <;> ring

theorem coset_gt_z {D : Action (m+1)} (hd : D.law) : coset D 3 < coset D 0 := by
  obtain ⟨F,hF,inv⟩ := Action.exists_inverse hd
  obtain ⟨U,hu,hU⟩ := Action.realize hF
  rw [← measured hd inv hU,← measured hd inv hU]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  obtain ⟨h0,_,_,h3⟩ := pauli_coords (Magic.accepted U) (accepted_star hu.2.1)
  rw [h3,h0]
  linarith [success_diag hu.2.1 1]

#print axioms measured
end
end A40
