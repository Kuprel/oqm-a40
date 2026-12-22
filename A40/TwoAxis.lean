import A40.Amplification

/-!
# Reducing the question to a two-axis test

Two elementary gates suffice for this step. In Bloch coordinates H
exchanges X and Z and negates Y. A CNOT with a postselected target
implements the even-parity recurrence.
-/
open A40.ManyBitPauli UnsolvedTargets
namespace A40.TwoAxis

def had : Action 1 := circuit [![3],![1],![3]]
def parity2 : Action 2 := circuit [![3,0],![0,1],![3,1],![3,1],![3,1]]
theorem had_law : had.law := circuit_law _
theorem parity_law : parity2.law := circuit_law _

def flip : Fin 4 → Fin 4 := ![0,3,2,1]

theorem had_table : ∀ a, had.image ![a] = ![flip a] ∧ had.minus ![a] = decide (a = 2) := by
  decide +kernel

def columns : Fin 4 → Fin 2 → Labels 2 :=
  ![![![0,0],![3,3]], ![![1,1],![2,2]], ![![2,1],![1,2]], ![![3,0],![0,3]]]

theorem parity_table : ∀ (a : Fin 4) (b : Fin 2),
    parity2.image (label a ![b]) = columns a b ∧
    parity2.minus (label a ![b]) = decide (a = 1 ∧ b = 1) := by decide +kernel

noncomputable section
variable {m : ℕ}

def single (m : ℕ) : Blocks.Layout 0 m m :=
  ⟨⟨Prod.snd,fun i => (0,i),fun x => Prod.ext (by change (0:Fin 1) = x.1; exact Subsingleton.elim _ _) rfl,fun _ => rfl⟩,rfl⟩

def swap (D : Action (m+1)) : Action (m+1) :=
  Blocks.combine (single m) had (fun _ => D)

theorem swap_law {D : Action (m+1)} (hd : D.law) : (swap D).law :=
  Blocks.combine_law _ had_law (fun _ => hd)

theorem transform_one (v : Fin 4 → ℝ) (a) :
    transform had (fun _ => v) a = (if a = 2 then -1 else 1) * v (flip a) := by
  rw [transform,Fintype.sum_unique,Fin.prod_univ_one]
  have h (x : Bits 0) : label a x = ![a] := by funext i; fin_cases i; exact label_zero _ _
  rw [h _,(had_table a).1,(had_table a).2]
  simp [Blocks.sign]

theorem swap_coset (D : Action (m+1)) (a) :
    coset (swap D) a = (if a = 2 then -1 else 1) * coset D (flip a) := by
  rw [swap,Blocks.moments,transform_one]

theorem transform_two (v : Fin 2 → Fin 4 → ℝ) (a) :
    transform parity2 v a =
      ![v 0 0 * v 1 0 + v 0 3 * v 1 3,
        v 0 1 * v 1 1 - v 0 2 * v 1 2,
        v 0 2 * v 1 1 + v 0 1 * v 1 2,
        v 0 3 * v 1 0 + v 0 0 * v 1 3] a := by
  let e : Fin 2 ≃ Bits 1 := ⟨fun b => ![b],fun x => x 0,
    fun _ => rfl,fun x => by funext j; fin_cases j; rfl⟩
  rw [transform,← Equiv.sum_comp e,Fin.sum_univ_two]
  simp only [show e 0 = ![0] from rfl,show e 1 = ![1] from rfl,
    (parity_table _ _).1,(parity_table _ _).2]
  fin_cases a <;> simp [columns,Blocks.sign]
  ring

def even (D E : Action (m+1)) : Action (Blocks.width 1 m+1) :=
  Blocks.combine (Blocks.layout 1 m) parity2 ![D,E]

theorem even_law {D E : Action (m+1)} (hd : D.law) (he : E.law) : (even D E).law := by
  apply Blocks.combine_law _ parity_law
  intro i
  fin_cases i
  · exact hd
  · exact he

theorem even_coset (D E : Action (m+1)) (a) :
    coset (even D E) a =
      ![coset D 0 * coset E 0 + coset D 3 * coset E 3,
        coset D 1 * coset E 1 - coset D 2 * coset E 2,
        coset D 2 * coset E 1 + coset D 1 * coset E 2,
        coset D 3 * coset E 0 + coset D 0 * coset E 3] a := by
  rw [even,Blocks.moments,transform_two]
  rfl

/-- A finite sum of branches, all with the same number of inputs. -/
def mix (m : ℕ) (v : Fin 4 → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : ι → Action (m+1)),
    (∀ i, (D i).law) ∧ (∀ a, v a = ∑ i, coset (D i) a)

def sym (u : ℝ) : Fin 4 → ℝ := ![1,u,0,u]

def edge (D : Action (m+1)) : ℝ := (coset D 1 + coset D 3)/(2*coset D 0)

theorem edge_eq {D : Action (m+1)} (hd : D.law) :
    2*coset D 0 * edge D = coset D 1 + coset D 3 :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (coset_pos hd)).ne'

theorem mix_sym {D : Action (m+1)} (hd : D.law) :
    mix m (fun a => 2*coset D 0 * sym (edge D) a) := by
  refine ⟨Fin 2,inferInstance,![D,swap D],fun i => ?_,fun a => ?_⟩
  · fin_cases i
    · exact hd
    · exact swap_law hd
  · rw [Fin.sum_univ_two]
    fin_cases a <;> simp [swap_coset,flip,sym,edge_eq hd] <;> ring

theorem mix_swap {v : Fin 4 → ℝ} (h : mix m v) :
    mix m (fun a => (if a = 2 then -1 else 1) * v (flip a)) := by
  obtain ⟨ι,inst,D,hd,hv⟩ := h
  exact ⟨ι,inst,fun i => swap (D i),fun i => swap_law (hd i),fun a => by
    simp only [swap_coset, hv,Finset.mul_sum]⟩

def square (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0*v 0 + v 3*v 3, v 1*v 1 - v 2*v 2, v 2*v 1 + v 1*v 2, v 3*v 0 + v 0*v 3]

theorem mix_square {v : Fin 4 → ℝ} (h : mix m v) :
    mix (Blocks.width 1 m) (square v) := by
  obtain ⟨ι,inst,D,hd,hv⟩ := h
  refine ⟨ι × ι,inferInstance,fun ij => even (D ij.1) (D ij.2),
      fun ij => even_law (hd ij.1) (hd ij.2), fun a => ?_⟩
  fin_cases a <;> simp [square,even_coset,hv,Fintype.sum_prod_type,
    ← Finset.sum_mul,← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem mix_bound {c : ℝ} (hb : ∀ (m : ℕ) (D : Action (m+1)), D.law → edge D ≤ c)
    {v : Fin 4 → ℝ} (h : mix m v) : v 1 + v 3 ≤ 2*c*v 0 := by
  obtain ⟨ι,inst,D,hd,hv⟩ := h
  simp only [hv,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hp := coset_pos (hd i)
  have hi := (div_le_iff₀ (by positivity : 0 < 2*coset (D i) 0)).mp (hb m (D i) (hd i))
  linarith

end
end A40.TwoAxis
