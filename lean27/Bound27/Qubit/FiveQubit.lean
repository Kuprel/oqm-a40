import Bound27.Qubit.Circuit

/-!
# The five-qubit code attains the bound

The five-qubit code `[[5,1,3]]`, with stabilizer generators `XZZXI` and its cyclic shifts, is
`ofCode C` for the `𝔽₄`-linear code `C` spanned by `(1, ω², ω², 1, 0)` and its cyclic shift:
sixteen words, all of weight `0` or `4`, so every element of the group has sign `+`. A circuit
of 22 Hadamard, phase and `CZ` gates decodes it to qubit `3`.

`five_qubit_example` proves that it meets every hypothesis of `m3_bound`, that each output
Bloch coordinate `r` satisfies `|r| = |t| · |6t⁴ - 10t²| / (1 + 15t⁴)` for `7t² ≤ 1`, and so
`|r| = |t|` at the threshold `7t² = 1`. The bound `|r| ≤ |t|` of `m3_bound` is attained.

The weight sums: `A(t) = 1 + 15t⁴`, and `B₁(t) = -10t² + 6t⁴` for every logical word `y`
(each coset `y + C` has ten words of weight 3 and six of weight 5). All finite facts are
checked by `decide +kernel`.
-/

namespace Bound27.Qubit
open Matrix Finset Theory.HermitianCode

noncomputable section

/-- The sixteen words of the five-qubit code, as labels (`I, X, Y, Z = 0, 1, 2, 3`). -/
def fiveL : List (Fin 5 → Fin 4) :=
  [![0, 0, 0, 0, 0], ![0, 1, 3, 3, 1], ![0, 2, 1, 1, 2], ![0, 3, 2, 2, 3],
   ![1, 0, 1, 3, 3], ![1, 1, 2, 0, 2], ![1, 2, 0, 2, 1], ![1, 3, 3, 1, 0],
   ![2, 0, 2, 1, 1], ![2, 1, 1, 2, 0], ![2, 2, 3, 0, 3], ![2, 3, 0, 3, 2],
   ![3, 0, 3, 2, 2], ![3, 1, 0, 1, 3], ![3, 2, 2, 3, 0], ![3, 3, 1, 0, 1]]

/-- The five-qubit code as words over `𝔽₄`. -/
def fiveC : Finset (Fin 5 → Letter) := (fiveL.map fun s => toL ∘ s).toFinset

theorem five_card : fiveC.card = 16 := by decide +kernel

theorem five_isoCode : IsoCode fiveC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem five_rot : ∀ x ∈ fiveC, rot • x ∈ fiveC := by decide +kernel

/-- The stabilizer group of the five-qubit code. -/
def fiveCode : Stabilizer 5 := ofCode fiveC five_isoCode

theorem five_S_card : fiveCode.S.card = 16 := ofCode_card.trans five_card

theorem five_cycle : CycleInvariant fiveCode := ofCode_cycle five_rot

theorem five_codespace : Module.finrank ℂ (codespace fiveCode) = 2 := by
  have h := fiveCode.finrank_eq
  rw [five_S_card] at h
  norm_num at h
  exact_mod_cast h

/-- The decoder: 22 gates, acting in list order. -/
def fiveDecoder : List (Gate 5) :=
  [.cz 0 1, .cz 0 2, .had 3, .cz 0 3, .had 0, .cz 1 2, .had 2, .had 3, .cz 1 3, .had 3, .had 4,
   .cz 1 4, .had 1, .phase 2, .phase 3, .had 3, .cz 2 3, .had 3, .had 4, .cz 2 4, .had 2, .had 4]

theorem five_ok : ∀ g ∈ fiveDecoder, g.ok = true := by decide

theorem five_clifford : IsClifford (circMat fiveDecoder) := circ_clifford _ five_ok

theorem five_sign : ∀ x ∈ fiveC,
    (weight x % 4 = 0 ∧ (circAct fiveDecoder (fromL ∘ x)).1 = 1) ∨
      (weight x % 4 = 2 ∧ (circAct fiveDecoder (fromL ∘ x)).1 = -1) := by
  decide +kernel

theorem five_inj : ∀ x ∈ fiveC, ∀ y ∈ fiveC,
    (circAct fiveDecoder (fromL ∘ x)).2 = (circAct fiveDecoder (fromL ∘ y)).2 → x = y := by
  decide +kernel

theorem five_img : fiveC.image (fun x => (circAct fiveDecoder (fromL ∘ x)).2) = zset 3 := by
  decide +kernel

theorem five_decodes : Decodes fiveCode (circMat fiveDecoder) 3 :=
  decodes_of fiveC five_isoCode fiveDecoder five_ok 3 (by rw [five_card]; rfl) five_sign five_inj
    five_img

/-! ### The weight sums -/

theorem sum_two_values {α : Type*} (s : Finset α) (g : α → ℕ) (f : ℕ → ℝ) {b₁ b₂ : ℕ}
    (hb : b₁ ≠ b₂) (himg : s.image g = {b₁, b₂}) :
    ∑ a ∈ s, f (g a) = (#{a ∈ s | g a = b₁} : ℝ) * f b₁ + (#{a ∈ s | g a = b₂} : ℝ) * f b₂ := by
  classical
  rw [sum_comp, himg, sum_insert (by simpa using hb), sum_singleton, nsmul_eq_mul, nsmul_eq_mul]

theorem five_weights :
    fiveC.image (fun x => weight x / 2) = {0, 2} ∧
      #{x ∈ fiveC | weight x / 2 = 0} = 1 ∧ #{x ∈ fiveC | weight x / 2 = 2} = 15 := by
  decide +kernel

/-- Every word `y` of norm one orthogonal to the code: the coset `y + C` has ten words of
weight 3 and six of weight 5. -/
theorem five_coset_weights : ∀ y : Fin 5 → Letter,
    (∀ x ∈ fiveC, Theory.HermitianCode.inner y x = 0) → Theory.HermitianCode.inner y y = 1 →
      fiveC.image (fun x => weight (y + x) / 2) = {1, 2} ∧
        #{x ∈ fiveC | weight (y + x) / 2 = 1} = 10 ∧
        #{x ∈ fiveC | weight (y + x) / 2 = 2} = 6 := by
  decide +kernel

theorem five_mem_code (x : Fin 5 → Letter) : x ∈ fiveC ↔ x ∈ code fiveCode five_cycle :=
  (mem_code_ofCode five_cycle x).symm

theorem five_wEval [Fintype (code fiveCode five_cycle)] (t : ℝ) :
    wEval (code fiveCode five_cycle) t = 1 + 15 * t ^ 4 := by
  classical
  rw [wEval, ← sum_subtype fiveC five_mem_code (fun x => (-t ^ 2) ^ (weight x / 2)),
    sum_two_values fiveC (fun x => weight x / 2) (fun k => (-t ^ 2) ^ k) (by norm_num)
      five_weights.1, five_weights.2.1, five_weights.2.2]
  ring

theorem five_wOdd [Fintype (code fiveCode five_cycle)] (t : ℝ) {y : Fin 5 → Letter}
    (horth : ∀ x ∈ code fiveCode five_cycle, Theory.HermitianCode.inner y x = 0)
    (hyy : Theory.HermitianCode.inner y y = 1) :
    wOdd (code fiveCode five_cycle) y t = -10 * t ^ 2 + 6 * t ^ 4 := by
  classical
  have horth' : ∀ x ∈ fiveC, Theory.HermitianCode.inner y x = 0 :=
    fun x hx => horth x ((five_mem_code x).mp hx)
  obtain ⟨himg, h1, h2⟩ := five_coset_weights y horth' hyy
  rw [wOdd, ← sum_subtype fiveC five_mem_code (fun x => (-t ^ 2) ^ (weight (y + x) / 2)),
    sum_two_values fiveC (fun x => weight (y + x) / 2) (fun k => (-t ^ 2) ^ k) (by norm_num)
      himg, h1, h2]
  ring

/-! ### The output -/

/-- Each output Bloch coordinate of the five-qubit code: `|r| = |t| |6t⁴ - 10t²| / (1 + 15t⁴)`. -/
theorem five_output {t : ℝ} (ht : 7 * t ^ 2 ≤ 1) (a : Fin 3) :
    ∃ r : ℝ, trace (pauli a.succ * output fiveCode (circMat fiveDecoder) 3 t) = r ∧
      |r| = |t| * |6 * t ^ 4 - 10 * t ^ 2| / (1 + 15 * t ^ 4) := by
  classical
  obtain ⟨y, ε, hε, horth, hyy, htr⟩ :=
    output_formula (t := t) five_codespace five_cycle five_clifford five_decodes
      (by nlinarith [ht, sq_nonneg t]) a
  refine ⟨_, htr, ?_⟩
  rw [five_wEval, five_wOdd t horth hyy,
    show -10 * t ^ 2 + 6 * t ^ 4 = 6 * t ^ 4 - 10 * t ^ 2 by ring]
  have hpos : 0 < 1 + 15 * t ^ 4 := by positivity
  rw [abs_div, abs_of_pos hpos, abs_mul, abs_mul, hε, one_mul]

/-- At the threshold `7t² = 1` the output coordinates equal `t` in absolute value. -/
theorem five_output_threshold {t : ℝ} (ht : 7 * t ^ 2 = 1) (a : Fin 3) :
    ∃ r : ℝ, trace (pauli a.succ * output fiveCode (circMat fiveDecoder) 3 t) = r ∧
      |r| = |t| := by
  obtain ⟨r, hr, habs⟩ := five_output ht.le a
  refine ⟨r, hr, ?_⟩
  have h2 : t ^ 2 = 1 / 7 := by linarith
  have h4 : t ^ 4 = 1 / 49 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  rw [habs, h2, h4]
  norm_num

/-- **The five-qubit code attains the bound.** It meets every hypothesis of `m3_bound` with
the 22-gate decoder `fiveDecoder` and output qubit `3`; each output Bloch coordinate `r`
satisfies `|r| = |t| |6t⁴ - 10t²| / (1 + 15t⁴)` for `7t² ≤ 1`, so `|r| = |t|` at the
threshold `7t² = 1`. -/
theorem five_qubit_example :
    ∃ (G : Stabilizer 5) (U : Op 5) (out : Fin 5),
      Module.finrank ℂ (codespace G) = 2 ∧ CycleInvariant G ∧ IsClifford U ∧
      Decodes G U out ∧ G.S.card = 16 ∧
      (∀ t : ℝ, 7 * t ^ 2 ≤ 1 → ∀ a : Fin 3, ∃ r : ℝ,
        trace (pauli a.succ * output G U out t) = r ∧
          |r| = |t| * |6 * t ^ 4 - 10 * t ^ 2| / (1 + 15 * t ^ 4)) ∧
      (∀ t : ℝ, 7 * t ^ 2 = 1 → ∀ a : Fin 3, ∃ r : ℝ,
        trace (pauli a.succ * output G U out t) = r ∧ |r| = |t|) :=
  ⟨fiveCode, circMat fiveDecoder, 3, five_codespace, five_cycle, five_clifford, five_decodes,
    five_S_card, fun _ ht a => five_output ht a, fun _ ht a => five_output_threshold ht a⟩

end

end Bound27.Qubit
