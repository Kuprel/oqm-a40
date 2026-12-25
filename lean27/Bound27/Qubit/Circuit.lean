import Bound27.Qubit.Singlet

/-!
# Stabilizer groups of codes, Clifford circuits, and the output formula

Tools for concrete examples of `m3_bound`:

* `ofCode C`: for a finite set `C` of words over `𝔽₄` that contains `0`, is closed under
  addition and is isotropic, the signed Pauli strings `{i^{wt x} P(x) : x ∈ C}` form a
  stabilizer group (`ofCode`); it is cycle invariant when `C` is closed under `ω·`
  (`ofCode_cycle`).
* Circuits of Hadamard, phase, `X` and `CZ` gates (`Gate`, `circMat`). Their action on Pauli
  strings is computed by `circAct` on labels and signs, and `circ_sound` proves that it is
  the conjugation action. So a circuit is Clifford (`circ_clifford`), and whether it decodes a
  code (`decodes_of`) reduces to a finite computation.
* `output_formula`: the output Bloch coordinates are `± t B₁(t) / A(t)`, as in the proof of
  `m3_bound`, for any code length.
-/

namespace Bound27.Qubit
open Matrix Finset Theory.HermitianCode

noncomputable section

variable {n : ℕ}

/-! ### The stabilizer group of an isotropic code -/

/-- `0` for the zero letter, `1` otherwise. -/
def wl (a : Letter) : ℕ := if a = 0 then 0 else 1

theorem weight_eq_sum (x : Fin n → Letter) : weight x = ∑ k, wl (x k) := by
  classical
  rw [weight, card_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : x k = 0 <;> simp [wl, h]

/-- The sign rule on one site: `εZ (ω a² b)`. -/
def qF : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]]

theorem site_sign (a b : Letter) :
    Complex.I ^ wl a * Complex.I ^ wl b * ph a b =
      (εZ (rot * a ^ 2 * b) : ℂ) * Complex.I ^ wl (a + b) := by
  obtain ⟨i, rfl⟩ : ∃ i, toL i = a := ⟨fromL a, toL_fromL a⟩
  obtain ⟨j, rfl⟩ : ∃ j, toL j = b := ⟨fromL b, toL_fromL b⟩
  have hw : ∀ i : Fin 4, wl (toL i) = if i = 0 then 0 else 1 := by decide +kernel
  have hadd : ∀ i j : Fin 4, toL i + toL j = toL (addF i j) := by decide +kernel
  have he : ∀ i j : Fin 4, εZ (rot * toL i ^ 2 * toL j) = qF i j := by decide +kernel
  rw [ph, fromL_toL, fromL_toL, hadd, hw, hw, hw, he]
  fin_cases i <;> fin_cases j <;> simp [phF, addF, qF]

theorem ph_self (a : Letter) : ph a a = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, toL i = a := ⟨fromL a, toL_fromL a⟩
  rw [ph, fromL_toL]
  fin_cases i <;> simp [phF]

/-- **The sign rule.** For orthogonal words, `i^{wt x} i^{wt y} ∏ ph = i^{wt (x + y)}`. -/
theorem sign_mul (x y : Fin n → Letter) (h : Theory.HermitianCode.inner x y = 0) :
    Complex.I ^ weight x * Complex.I ^ weight y * (∏ k, ph (x k) (y k)) =
      Complex.I ^ weight (x + y) := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [site_sign, Pi.add_apply]
  rw [prod_mul_distrib]
  have h1 : ∏ k, (εZ (rot * x k ^ 2 * y k) : ℂ) = 1 := by
    rw [← Int.cast_prod, εZ_sum]
    have e : ∑ k, rot * x k ^ 2 * y k = rot * Theory.HermitianCode.inner x y := by
      rw [Theory.HermitianCode.inner, mul_sum]
      simp only [mul_assoc]
    rw [e, h, mul_zero, εZ_zero, Int.cast_one]
  rw [h1, one_mul]

theorem weight_zero : weight (0 : Fin n → Letter) = 0 := by
  classical
  simp [weight]

theorem I_pow_weight_sq (x : Fin n → Letter) (h : Theory.HermitianCode.inner x x = 0) :
    Complex.I ^ weight x * Complex.I ^ weight x = 1 := by
  have e := sign_mul x x h
  simp only [ph_self, prod_const_one, mul_one] at e
  have h2 : ∀ a : Letter, a + a = 0 := by decide +kernel
  have hx : x + x = 0 := funext fun k => h2 (x k)
  rw [e, hx, weight_zero, pow_zero]

/-- A finite set of words that contains `0`, is closed under addition and is isotropic. -/
structure IsoCode (C : Finset (Fin n → Letter)) : Prop where
  zero_mem : (0 : Fin n → Letter) ∈ C
  add_mem : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  iso : ∀ x ∈ C, ∀ y ∈ C, Theory.HermitianCode.inner x y = 0

/-- The signed Pauli string of a word: `i^{wt x} P(x)`. -/
def elt (x : Fin n → Letter) : Op n := Complex.I ^ weight x • P x

theorem elt_mul (x y : Fin n → Letter) (h : Theory.HermitianCode.inner x y = 0) :
    elt x * elt y = elt (x + y) := by
  rw [elt, elt, elt, smul_mul_smul_comm, P_mul, smul_smul, sign_mul x y h]

theorem elt_inj {x y : Fin n → Letter} (h : elt x = elt y) : x = y :=
  (smul_P_inj h (pow_ne_zero _ Complex.I_ne_zero)).1

theorem elt_sign (x : Fin n → Letter) (h : Theory.HermitianCode.inner x x = 0) :
    elt x = P x ∨ elt x = -P x := by
  rcases mul_self_eq_one_iff.mp (I_pow_weight_sq x h) with e | e
  · left; rw [elt, e, one_smul]
  · right; rw [elt, e, neg_one_smul]

open Classical in
/-- The stabilizer group of an isotropic code: `{i^{wt x} P(x) : x ∈ C}`. -/
def ofCode (C : Finset (Fin n → Letter)) (hC : IsoCode C) : Stabilizer n where
  S := C.image elt
  one_mem := mem_image.mpr ⟨0, hC.zero_mem, by rw [elt, weight_zero, pow_zero, one_smul, P_zero]⟩
  mul_mem g hg h hh := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨x + y, hC.add_mem x hx y hy, (elt_mul x y (hC.iso x hx y hy)).symm⟩
  signed_pauli g hg := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    refine ⟨fromL ∘ x, ?_⟩
    rw [← P_eq_pauliString]
    exact elt_sign x (hC.iso x hx x hx)
  neg_one_not_mem hm := by
    obtain ⟨x, -, he⟩ := mem_image.mp hm
    have e : Complex.I ^ weight x • P x = (-1 : ℂ) • P 0 := by
      rw [← elt, he, P_zero, neg_one_smul]
    obtain ⟨rfl, hc⟩ := smul_P_inj e (by norm_num)
    rw [weight_zero, pow_zero] at hc
    norm_num at hc

section
variable {C : Finset (Fin n → Letter)} {hC : IsoCode C}

theorem mem_ofCode {g : Op n} : g ∈ (ofCode C hC).S ↔ ∃ x ∈ C, elt x = g := by
  classical
  exact mem_image

theorem ofCode_card : (ofCode C hC).S.card = C.card := by
  classical
  exact card_image_of_injOn fun x _ y _ h => elt_inj h

theorem rot_ne_zero : rot ≠ 0 := by decide +kernel

/-- `ofCode C` is cycle invariant if `C` is closed under multiplication by `ω`. -/
theorem ofCode_cycle (hrot : ∀ x ∈ C, rot • x ∈ C) : CycleInvariant (ofCode C hC) := by
  have key : ∀ (ε : ℂ) (s : Fin n → Fin 4), ε ≠ 0 → ε • pauliString s ∈ (ofCode C hC).S →
      ε • pauliString (cycle ∘ s) ∈ (ofCode C hC).S := by
    intro ε s hε hm
    obtain ⟨x, hx, he⟩ := mem_ofCode.mp hm
    rw [elt, pauliString_eq] at he
    obtain ⟨hxs, hc⟩ := smul_P_inj he hε
    refine mem_ofCode.mpr ⟨rot • x, hrot x hx, ?_⟩
    have hcyc : pauliString (cycle ∘ s) = P (rot • (toL ∘ s)) := by
      rw [← cycle_eq (toL ∘ s)]
      congr 2
      funext k
      simp [fromL_toL]
    rw [elt, weight_smul rot_ne_zero, hc, hxs, hcyc]
  intro s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key 1 s one_ne_zero (by rwa [one_smul])
    rwa [one_smul] at this
  · have := key (-1) s (by norm_num) (by rwa [neg_one_smul])
    rwa [neg_one_smul] at this

/-- The code of `ofCode C`, as defined in `Stab`, is `C`. -/
theorem mem_code_ofCode (hcyc : CycleInvariant (ofCode C hC)) (x : Fin n → Letter) :
    x ∈ code (ofCode C hC) hcyc ↔ x ∈ C := by
  rw [mem_code]
  constructor
  · rintro (h | h)
    · obtain ⟨c, hc, he⟩ := mem_ofCode.mp h
      rw [elt, ← one_smul ℂ (P x)] at he
      rw [← (smul_P_inj he one_ne_zero).1]; exact hc
    · obtain ⟨c, hc, he⟩ := mem_ofCode.mp h
      rw [elt, ← neg_one_smul ℂ (P x)] at he
      rw [← (smul_P_inj he (by norm_num)).1]; exact hc
  · intro hx
    have hm : elt x ∈ (ofCode C hC).S := mem_ofCode.mpr ⟨x, hx, rfl⟩
    rcases elt_sign x (hC.iso x hx x hx) with e | e
    · left; rwa [← e]
    · right; rwa [← e]

end

/-! ### Gates -/

/-- The phase gate `diag(1, i)`. -/
def sGate : Mat2 := !![1, 0; 0, Complex.I]

/-- Labels and signs of `H σ H†`, `S σ S†` and `X σ X` (`I, X, Y, Z = 0, 1, 2, 3`). -/
def hTab : Fin 4 → Fin 4 := ![0, 3, 2, 1]
def hSgn : Fin 4 → ℤ := ![1, 1, -1, 1]
def sTab : Fin 4 → Fin 4 := ![0, 2, 1, 3]
def sSgn : Fin 4 → ℤ := ![1, 1, -1, 1]
def xSgn : Fin 4 → ℤ := ![1, 1, -1, -1]

/-- Labels and signs of `CZ (σ ⊗ τ) CZ`. -/
def czTab : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(0, 0), (3, 1), (3, 2), (0, 3)], ![(1, 3), (2, 2), (2, 1), (1, 0)],
    ![(2, 3), (1, 2), (1, 1), (2, 0)], ![(3, 0), (0, 1), (0, 2), (3, 3)]]
def czSgn : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![1, 1, 1, 1]]

theorem cj_h (a : Fin 4) : cj hadamard (pauli a) = (hSgn a : ℂ) • pauli (hTab a) := by
  rw [cj_hadamard_pauli]
  fin_cases a <;> simp [hS, hT, hSgn, hTab]

theorem cj_s (a : Fin 4) : cj sGate (pauli a) = (sSgn a : ℂ) • pauli (sTab a) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cj, sGate, pauli, σX, σY, σZ, sSgn, sTab, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]

theorem cj_x (a : Fin 4) : cj σX (pauli a) = (xSgn a : ℂ) • pauli (id a) := by
  rw [cj_X_pauli]
  fin_cases a <;> simp [xS, xSgn]

theorem sGate_unitary : sGateᴴ * sGate = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sGate, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

/-- A one-qubit gate on qubit `k` acts on Pauli strings through its table. -/
theorem cj_onQubit (k : Fin n) (A : Mat2) (f : Fin 4 → Fin 4) (c : Fin 4 → ℤ)
    (hA : ∀ a, cj A (pauli a) = (c a : ℂ) • pauli (f a)) (s : Fin n → Fin 4) :
    cj (onQubit k A) (pauliString s) =
      (c (s k) : ℂ) • pauliString (Function.update s k (f (s k))) := by
  rw [cj, onQubit, pauliString, tensor_conjTranspose, tensor_mul, tensor_mul, pauliString]
  have e : (fun j => (if j = k then A else 1) * pauli (s j) * (if j = k then A else 1)ᴴ) =
      fun j => (if j = k then (c (s k) : ℂ) else 1) •
        pauli (Function.update s k (f (s k)) j) := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [if_true, Function.update_self]
      exact hA (s j)
    · simp [hj]
  rw [e, tensor_smul]
  simp

theorem onQubit_unitary (k : Fin n) {A : Mat2} (hA : Aᴴ * A = 1) :
    (onQubit k A)ᴴ * onQubit k A = 1 := by
  rw [onQubit, tensor_conjTranspose, tensor_mul, ← tensor_one]
  congr 1
  funext j
  split_ifs <;> simp [hA]

/-- `CZ` on qubits `j` and `k`. -/
def czMat (j k : Fin n) : Op n := Matrix.diagonal fun u => if u j = 1 ∧ u k = 1 then -1 else 1

/-- The diagonal of `CZ` on two bits. -/
def czd (a b : Fin 2) : ℂ := if a = 1 ∧ b = 1 then -1 else 1

theorem cz_site (a b : Fin 4) (u1 u2 v1 v2 : Fin 2) :
    czd u1 u2 * (pauli a u1 v1 * pauli b u2 v2) * czd v1 v2 =
      (czSgn a b : ℂ) * (pauli (czTab a b).1 u1 v1 * pauli (czTab a b).2 u2 v2) := by
  fin_cases a <;> fin_cases b <;> fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;>
    fin_cases v2 <;> simp [czd, czSgn, czTab, pauli, σX, σY, σZ]

theorem prod_split {j k : Fin n} (hjk : j ≠ k) (F : Fin n → ℂ) :
    ∏ m, F m = F j * F k * ∏ m ∈ (univ.erase j).erase k, F m := by
  rw [← mul_prod_erase univ F (mem_univ j),
    ← mul_prod_erase (univ.erase j) F (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩), mul_assoc]

theorem prod_split_pauli {j k : Fin n} (hjk : j ≠ k) (l : Fin n → Fin 4) (u v : Fin n → Fin 2) :
    ∏ m, pauli (l m) (u m) (v m) = pauli (l j) (u j) (v j) * pauli (l k) (u k) (v k) *
      ∏ m ∈ (univ.erase j).erase k, pauli (l m) (u m) (v m) :=
  prod_split hjk _

theorem cj_cz {j k : Fin n} (hjk : j ≠ k) (s : Fin n → Fin 4) :
    cj (czMat j k) (pauliString s) =
      (czSgn (s j) (s k) : ℂ) • pauliString (Function.update (Function.update s j
        (czTab (s j) (s k)).1) k (czTab (s j) (s k)).2) := by
  set s' := Function.update (Function.update s j (czTab (s j) (s k)).1) k (czTab (s j) (s k)).2
  have hj' : s' j = (czTab (s j) (s k)).1 := by
    simp [s', Function.update_of_ne hjk]
  have hk' : s' k = (czTab (s j) (s k)).2 := by simp [s']
  have hrest : ∀ m ∈ (univ.erase j).erase k, s' m = s m := by
    intro m hm
    obtain ⟨hmk, hm'⟩ := mem_erase.mp hm
    have hmj := (mem_erase.mp hm').1
    simp [s', Function.update_of_ne hmk, Function.update_of_ne hmj]
  ext u v
  simp only [cj, czMat, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, pauliString, tensor_apply]
  have hR : ∏ m ∈ (univ.erase j).erase k, pauli (s' m) (u m) (v m) =
      ∏ m ∈ (univ.erase j).erase k, pauli (s m) (u m) (v m) :=
    prod_congr rfl fun m hm => by rw [hrest m hm]
  rw [prod_split_pauli hjk s, prod_split_pauli hjk s', hj', hk', hR]
  have e := cz_site (s j) (s k) (u j) (u k) (v j) (v k)
  simp only [czd] at e
  have hst : star (if v j = 1 ∧ v k = 1 then (-1 : ℂ) else 1) =
      (if v j = 1 ∧ v k = 1 then (-1 : ℂ) else 1) := by
    split_ifs <;> simp
  simp only [Pi.star_apply, hst]
  calc (if u j = 1 ∧ u k = 1 then (-1 : ℂ) else 1) *
        (pauli (s j) (u j) (v j) * pauli (s k) (u k) (v k) *
          ∏ m ∈ (univ.erase j).erase k, pauli (s m) (u m) (v m)) *
        (if v j = 1 ∧ v k = 1 then (-1 : ℂ) else 1)
      = ((if u j = 1 ∧ u k = 1 then (-1 : ℂ) else 1) *
          (pauli (s j) (u j) (v j) * pauli (s k) (u k) (v k)) *
          (if v j = 1 ∧ v k = 1 then (-1 : ℂ) else 1)) *
          ∏ m ∈ (univ.erase j).erase k, pauli (s m) (u m) (v m) := by ring
    _ = _ := by rw [e]; ring

theorem czMat_unitary (j k : Fin n) : (czMat j k)ᴴ * czMat j k = 1 := by
  rw [czMat, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext u
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- Hadamard, phase, `X` and `CZ` gates on `n` qubits. -/
inductive Gate (n : ℕ) where
  | had (k : Fin n)
  | phase (k : Fin n)
  | pauliX (k : Fin n)
  | cz (j k : Fin n)

/-- The matrix of a gate. -/
def Gate.mat : Gate n → Op n
  | .had k => onQubit k hadamard
  | .phase k => onQubit k sGate
  | .pauliX k => onQubit k σX
  | .cz j k => czMat j k

/-- A `CZ` gate must act on two different qubits. -/
def Gate.ok : Gate n → Bool
  | .cz j k => j != k
  | _ => true

/-- The action of a gate on a Pauli string: the sign and the new labels. -/
def Gate.act : Gate n → (Fin n → Fin 4) → ℤ × (Fin n → Fin 4)
  | .had k, l => (hSgn (l k), Function.update l k (hTab (l k)))
  | .phase k, l => (sSgn (l k), Function.update l k (sTab (l k)))
  | .pauliX k, l => (xSgn (l k), Function.update l k (id (l k)))
  | .cz j k, l => (czSgn (l j) (l k),
      Function.update (Function.update l j (czTab (l j) (l k)).1) k (czTab (l j) (l k)).2)

theorem Gate.sound (g : Gate n) (hg : g.ok = true) (s : Fin n → Fin 4) :
    cj g.mat (pauliString s) = ((g.act s).1 : ℂ) • pauliString (g.act s).2 := by
  cases g with
  | had k => exact cj_onQubit k _ _ _ cj_h s
  | phase k => exact cj_onQubit k _ _ _ cj_s s
  | pauliX k => exact cj_onQubit k _ _ _ cj_x s
  | cz j k =>
    have hjk : j ≠ k := by simpa [Gate.ok] using hg
    exact cj_cz hjk s

theorem Gate.unitary (g : Gate n) : g.matᴴ * g.mat = 1 := by
  cases g with
  | had k => exact onQubit_unitary k cl1_hadamard.1
  | phase k => exact onQubit_unitary k sGate_unitary
  | pauliX k => exact onQubit_unitary k cl1_X.1
  | cz j k => exact czMat_unitary j k

theorem Gate.sign (g : Gate n) (s : Fin n → Fin 4) : (g.act s).1 = 1 ∨ (g.act s).1 = -1 := by
  have h1 : ∀ a, hSgn a = 1 ∨ hSgn a = -1 := by decide
  have h2 : ∀ a, sSgn a = 1 ∨ sSgn a = -1 := by decide
  have h3 : ∀ a, xSgn a = 1 ∨ xSgn a = -1 := by decide
  have h4 : ∀ a b, czSgn a b = 1 ∨ czSgn a b = -1 := by decide
  cases g with
  | had k => exact h1 _
  | phase k => exact h2 _
  | pauliX k => exact h3 _
  | cz j k => exact h4 _ _

/-! ### Circuits -/

/-- The matrix of a circuit; the gates act in list order. -/
def circMat : List (Gate n) → Op n
  | [] => 1
  | g :: gs => circMat gs * g.mat

/-- The action of a circuit on a Pauli string: the sign and the new labels. -/
def circAct : List (Gate n) → (Fin n → Fin 4) → ℤ × (Fin n → Fin 4)
  | [], s => (1, s)
  | g :: gs, s => ((g.act s).1 * (circAct gs (g.act s).2).1, (circAct gs (g.act s).2).2)

theorem circ_sound : ∀ (gs : List (Gate n)), (∀ g ∈ gs, g.ok = true) → ∀ s : Fin n → Fin 4,
    cj (circMat gs) (pauliString s) = ((circAct gs s).1 : ℂ) • pauliString (circAct gs s).2
  | [], _, s => by simp [circMat, circAct, cj]
  | g :: gs, h, s => by
    rw [circMat, cj_mul, Gate.sound g (h g List.mem_cons_self) s, cj_smul,
      circ_sound gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) _, smul_smul]
    simp only [circAct, Int.cast_mul]

theorem circ_unitary : ∀ gs : List (Gate n), (circMat gs)ᴴ * circMat gs = 1
  | [] => by simp [circMat]
  | g :: gs => by
    rw [circMat, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circMat gs)ᴴ,
      circ_unitary gs, Matrix.one_mul, g.unitary]

theorem circ_sign : ∀ (gs : List (Gate n)) (s : Fin n → Fin 4),
    (circAct gs s).1 = 1 ∨ (circAct gs s).1 = -1
  | [], s => Or.inl rfl
  | g :: gs, s => by
    simp only [circAct]
    rcases g.sign s with h | h <;> rcases circ_sign gs (g.act s).2 with h' | h' <;>
      simp [h, h']

/-- A circuit of Hadamard, phase, `X` and `CZ` gates is Clifford. -/
theorem circ_clifford (gs : List (Gate n)) (h : ∀ g ∈ gs, g.ok = true) :
    IsClifford (circMat gs) := by
  refine ⟨circ_unitary gs, fun s => ⟨(circAct gs s).2, ?_⟩⟩
  have e : circMat gs * pauliString s * (circMat gs)ᴴ = cj (circMat gs) (pauliString s) := rfl
  rw [e, circ_sound gs h s]
  rcases circ_sign gs s with hs | hs
  · left; rw [hs, Int.cast_one, one_smul]
  · right; rw [hs, Int.cast_neg, Int.cast_one, neg_one_smul]

/-! ### Decoding -/

theorem ket0bra0_eq : ket0bra0 = (1 / 2 : ℂ) • (pauli 0 + pauli 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [ket0bra0, pauli, σZ]; try norm_num)

/-- The labels of the `Z`-strings on the qubits other than `out`. -/
def zset (out : Fin n) : Finset (Fin n → Fin 4) :=
  Fintype.piFinset fun k => if k = out then {0} else {0, 3}

/-- The decoded projector `|0…0⟩⟨0…0| ⊗ I_out` is `2^{-(n-1)} ∑` of the `Z`-strings. -/
theorem target_eq (out : Fin n) :
    (tensor fun k => if k = out then (1 : Mat2) else ket0bra0) =
      ((1 / 2 : ℂ) ^ (n - 1)) • ∑ z ∈ zset out, pauliString z := by
  classical
  ext u v
  simp only [tensor_apply, Matrix.smul_apply, Matrix.sum_apply, pauliString, smul_eq_mul]
  have hfac : ∀ k, (if k = out then (1 : Mat2) else ket0bra0) (u k) (v k) =
      ∑ j ∈ (if k = out then {0} else {0, 3} : Finset (Fin 4)),
        (if k = out then (1 : ℂ) else 1 / 2) * pauli j (u k) (v k) := by
    intro k
    by_cases hk : k = out
    · subst hk; simp [pauli]
    · simp only [hk, if_false, ket0bra0_eq]
      rw [sum_insert (by decide), sum_singleton]
      simp [mul_add]
  rw [prod_congr rfl fun k _ => hfac k, prod_univ_sum, zset, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_ne', card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]

/-- **Decoding by a circuit.** If the circuit maps the signed elements of `C` bijectively onto
the `Z`-strings of the qubits other than `out`, with sign `+`, it decodes `ofCode C`. All
hypotheses are finite computations. -/
theorem decodes_of (C : Finset (Fin n → Letter)) (hC : IsoCode C) (gs : List (Gate n))
    (hok : ∀ g ∈ gs, g.ok = true) (out : Fin n) (hcard : C.card = 2 ^ (n - 1))
    (hsign : ∀ x ∈ C, (weight x % 4 = 0 ∧ (circAct gs (fromL ∘ x)).1 = 1) ∨
      (weight x % 4 = 2 ∧ (circAct gs (fromL ∘ x)).1 = -1))
    (hinj : ∀ x ∈ C, ∀ y ∈ C, (circAct gs (fromL ∘ x)).2 = (circAct gs (fromL ∘ y)).2 → x = y)
    (himg : C.image (fun x => (circAct gs (fromL ∘ x)).2) = zset out) :
    Decodes (ofCode C hC) (circMat gs) out := by
  classical
  have hterm : ∀ x ∈ C, cj (circMat gs) (elt x) = pauliString (circAct gs (fromL ∘ x)).2 := by
    intro x hx
    rw [elt, cj_smul, P_eq_pauliString, circ_sound gs hok, smul_smul]
    have hI : Complex.I ^ weight x * ((circAct gs (fromL ∘ x)).1 : ℂ) = 1 := by
      have h4 : Complex.I ^ 4 = 1 := by norm_num
      rcases hsign x hx with ⟨hw, hs⟩ | ⟨hw, hs⟩
      · rw [hs, ← Nat.div_add_mod (weight x) 4, hw, pow_add, pow_mul, h4]; simp
      · rw [hs, ← Nat.div_add_mod (weight x) 4, hw, pow_add, pow_mul, h4]; simp
    rw [hI, one_smul]
  rw [Decodes, target_eq, projector, ofCode_card, hcard]
  change cj (circMat gs) _ = _
  rw [cj_smul]
  have hsum : cj (circMat gs) (∑ g ∈ (ofCode C hC).S, g) = ∑ z ∈ zset out, pauliString z := by
    have e1 : cj (circMat gs) (∑ g ∈ (ofCode C hC).S, g) =
        ∑ g ∈ (ofCode C hC).S, cj (circMat gs) g := by
      simp only [cj, Matrix.mul_sum, Matrix.sum_mul]
    have e2 : (ofCode C hC).S = C.image elt := rfl
    rw [e1, e2, sum_image fun x _ y _ h => elt_inj h, sum_congr rfl hterm, ← himg,
      sum_image hinj]
  rw [hsum]
  congr 1
  push_cast
  rw [one_div, inv_pow]

/-! ### The output formula -/

open Classical in
/-- **The output formula.** For any code length: each output Bloch coordinate is
`ε t B₁(t) / A(t)` with `|ε| = 1`, for a word `y` of norm one orthogonal to the code. -/
theorem output_formula {G : Stabilizer n} (hk : Module.finrank ℂ (codespace G) = 2)
    (hcyc : CycleInvariant G) {U : Op n} (hU : IsClifford U) {out : Fin n}
    (hdec : Decodes G U out) {t : ℝ} (ht : 3 * t ^ 2 < 1) (a : Fin 3) :
    ∃ (y : Fin n → Letter) (ε : ℝ), |ε| = 1 ∧
      (∀ x ∈ code G hcyc, Theory.HermitianCode.inner y x = 0) ∧
      Theory.HermitianCode.inner y y = 1 ∧
      trace (pauli a.succ * output G U out t) =
        ((ε * t * wOdd (code G hcyc) y t / wEval (code G hcyc) t : ℝ) : ℂ) := by
  have hC := G.code_iso hcyc
  have hA : 0 < wEval (code G hcyc) t := wEval_pos (code G hcyc) hC ht
  have hS : (0 : ℝ) < G.S.card := by exact_mod_cast G.card_pos
  have hp : successProb G t = (((G.S.card : ℝ)⁻¹ * wEval (code G hcyc) t : ℝ) : ℂ) := by
    rw [successProb, trace_proj_input hcyc]
    push_cast
    ring
  obtain ⟨y, c, hc, hL⟩ := logical_eq hU out a
  have horth := logical_orth hcyc hU hdec hc hL
  have hyy := logical_norm hcyc hk hU hdec hc hL
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, |ε| = 1 ∧ c * (-1) ^ (weight y / 2) = (ε : ℂ) := by
    rcases hc with rfl | rfl
    · exact ⟨(-1) ^ (weight y / 2), by simp, by push_cast; ring⟩
    · exact ⟨-(-1) ^ (weight y / 2), by simp, by push_cast; ring⟩
  refine ⟨y, ε, hε, horth, hyy, ?_⟩
  rw [trace_output hU hdec a t, hL, trace_logical_input hcyc t c horth hyy, hp, hεc]
  have hA' : ((wEval (code G hcyc) t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hS' : ((G.S.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  push_cast at hA' hS' ⊢
  field_simp

end

end Bound27.Qubit
