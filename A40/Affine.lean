import A40.Weak

/-!
# Computational words in an arbitrary Clifford basis

An affine change of computational labels is a Clifford. The explicit
involution below sends one specified nonzero difference to another.
-/
open A40 A40.ManyBitPauli A40.Pauli Matrix UnsolvedTargets
open scoped Fin.CommRing
namespace A40.Binary
noncomputable section
variable {m n : ℕ}

theorem cancel (x : Bits n) : x + x = 0 := by
  funext j
  exact (show ∀ a : Fin 2, a + a = 0 by decide) (x j)

theorem move (x y : Bits n) : x + (x+y) = y := by rw [← add_assoc,cancel,zero_add]

def xbit : Fin 4 → Fin 2 := ![0,1,1,0]
def zbit : Fin 4 → Fin 2 := ![0,0,1,1]
def enc : Fin 2 → Fin 2 → Fin 4 := ![![0,3],![1,2]]
def xWord (s : Labels n) : Bits n := fun i => xbit (s i)
def zWord (s : Labels n) : Bits n := fun i => zbit (s i)
def word (x z : Bits n) : Labels n := fun i => enc (x i) (z i)
def twistY (a : Fin 4) : Fin 4 := if a = 2 then 1 else 0
def amp (s : Labels n) := ∏ i, unitPhase (twistY (s i))

theorem enc_left (x z : Bits n) : xWord (word x z) = x := by
  funext j
  exact (show ∀ a b, xbit (enc a b) = a by decide) (x j) (z j)

theorem enc_right (x z : Bits n) : zWord (word x z) = z := by
  funext j
  exact (show ∀ a b, zbit (enc a b) = b by decide) (x j) (z j)

theorem amp_ne (s : Labels n) : amp s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => unitPhase_ne _

def chi (x : Fin 2) : ℂ := if x = 0 then 1 else -1

theorem chi_add (x y : Fin 2) : chi (x+y) = chi x * chi y := by
  fin_cases x <;> fin_cases y <;> norm_num [chi]
  decide

theorem chi_dot (x y : Bits n) : chi (x ⬝ᵥ y) = ∏ i, chi (x i*y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,chi_add,ih]

theorem entry_one (a : Fin 4) (x y : Fin 2) :
    pauli4 a x y =
      if x = xbit a + y then unitPhase (twistY a) * chi (zbit a * y) else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;>
    simp +decide [pauli4,Qubit.σx,Qubit.σy,Qubit.σz,unitPhase,
      twistY,chi]

theorem entry (s : Labels n) (x y : Bits n) :
    pauliString s x y =
      if x = xWord s + y then amp s * chi (zWord s ⬝ᵥ y) else 0 := by
  rw [pauliString,piKron_apply]
  simp only [entry_one,Fintype.prod_ite_zero,Finset.prod_mul_distrib,funext_iff,
    Pi.add_apply,xWord,amp,chi_dot,zWord]

/-- A shear orthogonal to its displacement is its own inverse over the binary field. -/
def shear (c d x : Bits n) : Bits n := x + (c ⬝ᵥ x) • d

theorem shear_add (c d x y : Bits n) : shear c d (x+y) = shear c d x + shear c d y := by
  simp only [shear,dotProduct_add,add_smul]
  abel

theorem shear_dot (c d x y : Bits n) :
    x ⬝ᵥ shear c d y = shear d c x ⬝ᵥ y := by
  simp only [shear,dotProduct_add,dotProduct_smul,add_dotProduct,smul_dotProduct,
    smul_eq_mul]
  rw [dotProduct_comm d x,mul_comm]

theorem shear_twice {c d : Bits n} (hd : c ⬝ᵥ d = 0) :
    Function.Involutive (shear c d) := by
  intro x
  simp only [shear,dotProduct_add,dotProduct_smul,hd,smul_zero,add_zero]
  rw [add_assoc,cancel,add_zero]

def perm (b c d : Bits n) (h : c ⬝ᵥ d = 0) :=
  (shear_twice h).toPerm.trans (Equiv.addRight b)

theorem perm_eq (b c d : Bits n) (h : c ⬝ᵥ d = 0) (x) :
    perm b c d h x = shear c d x + b := rfl

theorem relabel (b c d : Bits n) (h : c ⬝ᵥ d = 0) (s : Labels n) :
    ∃ r, (pauliString s).submatrix (perm b c d h) (perm b c d h) = pauliString r ∨
      (pauliString s).submatrix (perm b c d h) (perm b c d h) = -pauliString r := by
  let e := perm b c d h
  let r := word (shear c d (xWord s)) (shear d c (zWord s))
  let z := amp s * chi (zWord s ⬝ᵥ b) / amp r
  have he : (pauliString s).submatrix e e = z • pauliString r := by
    ext x y
    rw [submatrix_apply,Matrix.smul_apply,smul_eq_mul,entry,entry]
    have eq : e x = xWord s + e y ↔ x = xWord r + y := by
      rw [← e.injective.eq_iff (a:=x) (b:=xWord r + y)]
      change _ ↔ shear c d x + b = shear c d (xWord r + y) + b
      rw [shear_add,show xWord r = _ from enc_left _ _,shear_twice h,add_assoc]
      rfl
    simp only [eq]
    split
    · rw [show zWord r = _ from enc_right _ _, show e y = _ from perm_eq _ _ _ _ y,
        dotProduct_add,shear_dot,chi_add]
      unfold z
      have hr := amp_ne r
      field_simp
    · rw [mul_zero]
  have sq : z*z = 1 := by
    have hs : (z • pauliString r) * (z • pauliString r) = 1 := by
      rw [← he,Matrix.submatrix_mul_equiv (pauliString s) (pauliString s) e e e,
        string_square,Matrix.submatrix_one_equiv]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,string_square] at hs
    simpa using congrArg (fun M : Register n => M 0 0) hs
  refine ⟨r,?_⟩
  rw [he]
  rcases mul_self_eq_one_iff.mp sq with hz|hz <;> simp [hz]

theorem change_basis {U : Register n} (hu : Magic.clifford U)
    (b c d : Bits n) (h : c ⬝ᵥ d = 0) :
    Magic.clifford (U.submatrix (perm b c d h) id) := by
  let e := perm b c d h
  have he : (U.submatrix e id)ᴴ * U.submatrix e id = 1 := by
    rw [conjTranspose_submatrix,Matrix.submatrix_mul_equiv Uᴴ U id e id,
      hu.1,submatrix_id_id]
  refine ⟨he,mul_eq_one_comm.mp he,fun s => ?_⟩
  have ha (A : Register n) :
      (U.submatrix e id) * A * (U.submatrix e id)ᴴ =
      (U * A * Uᴴ).submatrix e e := by
    rw [conjTranspose_submatrix,Matrix.submatrix_mul (U*A) Uᴴ e id e Function.bijective_id,
      Matrix.submatrix_mul U A e id id Function.bijective_id,Matrix.submatrix_id_id]
  obtain ⟨p,hp⟩ := hu.2.2 s
  obtain ⟨r,hr⟩ := relabel b c d h p
  refine ⟨r,?_⟩
  rw [ha]
  rcases hp with hp|hp <;> rcases hr with hr|hr <;>
    simp [hp,Matrix.submatrix_neg,hr,e]

end
end A40.Binary
