import A40.Cosets

/-!
# Verified Pauli quarter turns

A list of Pauli axes is a compact way to certify the inverse decoder.
Each step sends a Pauli Q to Q when it commutes with P and to iPQ
otherwise. The proof constructs a unitary for the step.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
open scoped Fin.CommRing
namespace A40
variable {n : ℕ}

def turnImage (p s : Labels n) :=
  if twist p s = 0 ∨ twist p s = 2 then s else join p s

def turn (p : Labels n) : Action n :=
  ⟨turnImage p,fun s => decide (twist p s = 1)⟩

def thenDo (D E : Action n) : Action n :=
  ⟨fun s => E.image (D.image s),fun s => D.minus s ^^ E.minus (D.image s)⟩

def circuit : List (Labels n) → Action n
  | [] => ⟨id,fun _ => false⟩
  | p::ps => thenDo (turn p) (circuit ps)

theorem lawful {D : Action n} {U : Register n} (h : D.agrees U)
    (hu : Uᴴ * U = 1) : D.law := by
  exact Action.law_of_agrees h ⟨hu,mul_eq_one_comm.mp hu,fun s => by
    refine ⟨D.image s,?_⟩
    rw [h s]
    split <;> simp⟩

theorem then_law {D E : Action n} (hd : D.law) (he : E.law) : (thenDo D E).law := by
  obtain ⟨U,hu,hU⟩ := Action.realize hd
  obtain ⟨V,hv,hV⟩ := Action.realize he
  apply lawful (U := V*U)
  · intro s
    rw [conjTranspose_mul, Matrix.mul_assoc V U, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U * pauliString s), hU s]
    cases h : D.minus s <;> cases k : E.minus (D.image s) <;>
      simp [thenDo,h,k,← Matrix.mul_assoc, hV (D.image s)]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv.1,one_mul,hu.1]

noncomputable section
def rotor (p : Labels n) := (1 : Register n) + Complex.I • pauliString p

theorem normal_rotor (p : Labels n) :
    (rotor p)ᴴ * rotor p = (2 : ℂ) • (1 : Register n) := by
  simp only [rotor, Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    (string_hermitian _).eq,Complex.star_def,Complex.conj_I]
  simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,two_smul]
  rw [string_square]
  abel

theorem rotor_step (p s : Labels n) :
    rotor p * pauliString s = (turn p).word s * rotor p := by
  have mul := words_mul p s
  have adj := congrArg Matrix.conjTranspose mul
  simp only [conjTranspose_mul,conjTranspose_smul,(string_hermitian _).eq] at adj
  by_cases h : twist p s = 0 ∨ twist p s = 2
  · have same : (turn p).word s = pauliString s := by
      rw [Action.word_eq]
      rcases h with h|h <;> simp [turn,turnImage,h,show (2:Fin 4) ≠ 1 by decide]
    rw [same,rotor, add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,adj,mul]
    rcases h with h|h <;> simp [h, show unitPhase 2 = -1 from rfl]
  · have odd : twist p s = 1 ∨ twist p s = 3 := by
      generalize twist p s = a at *
      fin_cases a <;> simp_all
    have minus : pauliString s * pauliString p = -(pauliString p * pauliString s) := by
      rw [adj,mul]
      rcases odd with h|h <;> rw [h] <;>
        simp [show unitPhase 3 = -Complex.I from rfl, show unitPhase 1 = Complex.I from rfl]
    have other : (turn p).word s = Complex.I • (pauliString p * pauliString s) := by
      rw [Action.word_eq,mul,smul_smul]
      rcases odd with h|h <;> simp [turn,turnImage,h,Complex.I_mul_I,
        show unitPhase 3 = -Complex.I from rfl,show unitPhase 1 = Complex.I from rfl]
    rw [other,rotor,add_mul,one_mul,Matrix.smul_mul,mul_add,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,Matrix.mul_assoc,minus,
      Matrix.mul_neg,← Matrix.mul_assoc,string_square,one_mul,neg_smul,one_smul,neg_neg,
      add_comm]

theorem turn_law (p : Labels n) : (turn p).law := by
  let a : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U := a • rotor p
  have normal : star a * a * 2 = 1 := by
    simp only [a,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hu : Uᴴ * U = 1 := by
    rw [show U = a • rotor p from rfl, Matrix.conjTranspose_smul,Matrix.smul_mul,
        Matrix.mul_smul, normal_rotor,smul_smul,smul_smul,normal,one_smul]
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  apply lawful _ hu
  apply Action.agrees_word.mpr
  intro s
  have h : U * pauliString s = (turn p).word s * U := by
    simp only [U,Matrix.smul_mul,Matrix.mul_smul,rotor_step]
  rw [h,Matrix.mul_assoc,hv,mul_one]

theorem circuit_law (ps : List (Labels n)) : (circuit ps).law := by
  induction ps with
  | nil =>
    apply lawful (U := 1)
    · intro s; simp [circuit]
    · simp
  | cons p ps ih => exact then_law (turn_law p) ih

theorem circuit_wins {m : ℕ} (ps : List (Labels (m+1))) (h : beats (circuit ps)) :
    magicStateThreshold := coset_criterion.mpr ⟨m,_,circuit_law ps,h⟩

#print axioms circuit_wins
end
end A40
