import Bound27.DesignCheck
import Bound27.Decomp
import Bound27.Standard

/-!
# Letter codes, packed words and their combinations

Auxiliary facts for `Design.lean`. Letter codes `0, 1, 2, 3` stand for
`0, 1, ω, ω²`; `L4` is `codeLetter` of `Design.lean`. A packed word stores the
code of site `j` in byte `j`; `dec x j` reads the letter of site `j` off the
two low bits of byte `j`, so XOR of packed words is addition of letters.
-/

namespace Bound27.DesignAux
open Theory.HermitianCode Check Design

/-- The letter of a code (same as `codeLetter`). -/
def L4 (a : ℕ) : Letter := ofNat4 ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩

lemma L4_mod (a : ℕ) : L4 (a % 4) = L4 a := by simp [L4]

lemma L4_fin : ∀ x : Fin 4, L4 x.val = ofNat4 x := by decide

lemma L4_zero : L4 0 = 0 := rfl

lemma L4_one : L4 1 = 1 := rfl

lemma xor_mod4 (a b : ℕ) : (a ^^^ b) % 4 = (a % 4) ^^^ (b % 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h4 : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h4]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  cases decide (i < 2) <;> simp

lemma L4_xor4 : ∀ x y : Fin 4, L4 (x.val ^^^ y.val) = L4 x.val + L4 y.val := by decide

lemma L4_xor (a b : ℕ) : L4 (a ^^^ b) = L4 a + L4 b := by
  rw [← L4_mod, xor_mod4, ← L4_mod a, ← L4_mod b]
  exact L4_xor4 ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 4, Nat.mod_lt _ (by norm_num)⟩

lemma mul4_lt4 : ∀ x y : Fin 4, mul4 x.val y.val < 4 := by decide

lemma L4_mul4 : ∀ x y : Fin 4, L4 (mul4 x.val y.val) = L4 x.val * L4 y.val := by decide

lemma mul4_lt {a b : ℕ} (ha : a < 4) (hb : b < 4) : mul4 a b < 4 :=
  mul4_lt4 ⟨a, ha⟩ ⟨b, hb⟩

lemma L4_mul {a b : ℕ} (ha : a < 4) (hb : b < 4) : L4 (mul4 a b) = L4 a * L4 b :=
  L4_mul4 ⟨a, ha⟩ ⟨b, hb⟩

lemma mul4_zero (c : ℕ) : mul4 c 0 = 0 := by
  unfold mul4; split <;> simp_all

lemma L4_eq_zero4 : ∀ x : Fin 4, L4 x.val = 0 ↔ x.val = 0 := by decide

lemma L4_eq_zero (a : ℕ) : L4 a = 0 ↔ a % 4 = 0 := by
  rw [← L4_mod]
  exact L4_eq_zero4 ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩

lemma L4_surj4 : ∀ c : Letter, ∃ x : Fin 4, L4 x.val = c := by decide

lemma L4_surj (c : Letter) : ∃ a < 4, L4 a = c := by
  obtain ⟨x, hx⟩ := L4_surj4 c
  exact ⟨x.val, x.isLt, hx⟩

/-! ## Vectors of codes -/

/-- The word of a list of codes on `n` sites. -/
def vec (n : ℕ) (v : List ℕ) : Fin n → Letter := fun j => L4 (v.getD j.val 0)

/-- The letter of site `j` of a packed word. -/
def dec (x j : ℕ) : Letter := L4 (x >>> (8 * j))

/-- The word of a packed word on `n` sites. -/
def decV (n x : ℕ) : Fin n → Letter := fun j => dec x j.val

lemma dec_xor (x y j : ℕ) : dec (x ^^^ y) j = dec x j + dec y j := by
  simp only [dec, Nat.shiftRight_xor_distrib, L4_xor]

lemma decV_xor (n x y : ℕ) : decV n (x ^^^ y) = decV n x + decV n y := by
  funext j; exact dec_xor x y j

lemma dec_zero (j : ℕ) : dec 0 j = 0 := by simp [dec, Nat.zero_shiftRight, L4_zero]

lemma decV_zero (n : ℕ) : decV n 0 = 0 := by funext j; exact dec_zero j

lemma pack8_cons (a : ℕ) (v : List ℕ) : pack8 (a :: v) = a + 256 * pack8 v := rfl

lemma pack8_nil : pack8 [] = 0 := rfl

lemma dec_pack8 (v : List ℕ) (hv : ∀ a ∈ v, a < 256) (j : ℕ) :
    dec (pack8 v) j = L4 (v.getD j 0) := by
  induction v generalizing j with
  | nil => simp [pack8_nil, dec_zero, L4_zero]
  | cons a v ih =>
    have ha := hv a List.mem_cons_self
    cases j with
    | zero =>
      simp only [dec, Nat.mul_zero, Nat.shiftRight_zero, pack8_cons, List.getD_cons_zero]
      rw [← L4_mod, ← L4_mod a]
      congr 1
      omega
    | succ j =>
      have := ih (fun b hb => hv b (List.mem_cons_of_mem _ hb)) j
      simp only [dec, pack8_cons, List.getD_cons_succ] at this ⊢
      rw [← this, Nat.mul_succ, Nat.add_comm (8 * j) 8, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]
      norm_num
      omega

lemma getD_map_mul4 (c : ℕ) (v : List ℕ) (j : ℕ) :
    (v.map (mul4 c)).getD j 0 = mul4 c (v.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[j]? <;> simp [mul4_zero]

/-- A combination step adds `c • v` for each code `c`. -/
def stepC (acc : List ℕ) (v : List ℕ) : List ℕ :=
  acc.flatMap fun w => ((List.range 4).map fun c => pack8 (v.map (mul4 c))).map (w ^^^ ·)

lemma combos_eq (vs : List (List ℕ)) : combos vs = vs.foldl stepC [0] := rfl

/-- A list of codes. -/
def Codes (v : List ℕ) : Prop := ∀ a ∈ v, a < 4

lemma decV_pack8_mul4 (n c : ℕ) (hc : c < 4) (v : List ℕ) (hv : Codes v) :
    decV n (pack8 (v.map (mul4 c))) = L4 c • vec n v := by
  funext j
  have h256 : ∀ a ∈ v.map (mul4 c), a < 256 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := mul4_lt hc (hv b hb)
    omega
  simp only [decV, dec_pack8 _ h256, getD_map_mul4, Pi.smul_apply, smul_eq_mul, vec]
  have hj : v.getD j.val 0 < 4 := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : v[j.val]? with
    | none => simp
    | some b => exact hv b (List.mem_of_getElem? h)
  exact L4_mul hc hj

lemma mem_stepC {acc v : List ℕ} {x : ℕ} :
    x ∈ stepC acc v ↔ ∃ w ∈ acc, ∃ c < 4, x = w ^^^ pack8 (v.map (mul4 c)) := by
  simp only [stepC, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨w, hw, y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨w, hw, c, hc, rfl⟩
  · rintro ⟨w, hw, c, hc, rfl⟩
    exact ⟨w, hw, _, ⟨c, hc, rfl⟩, rfl⟩

lemma length_stepC (acc v : List ℕ) : (stepC acc v).length = acc.length * 4 := by
  simp only [stepC, List.length_flatMap, List.length_map, List.length_range]
  induction acc with
  | nil => simp
  | cons a acc ih => simp; ring

lemma length_foldl_stepC (vs : List (List ℕ)) (acc : List ℕ) :
    (vs.foldl stepC acc).length = acc.length * 4 ^ vs.length := by
  induction vs generalizing acc with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, length_stepC, List.length_cons, pow_succ]
    ring

lemma length_combos (vs : List (List ℕ)) : (combos vs).length = 4 ^ vs.length := by
  rw [combos_eq, length_foldl_stepC]; simp

/-- The span of the words of a list of code lists. -/
noncomputable def spanV (n : ℕ) (vs : List (List ℕ)) : Submodule Letter (Fin n → Letter) :=
  Submodule.span Letter (vec n '' {v | v ∈ vs})

lemma spanV_cons (n : ℕ) (v : List ℕ) (vs : List (List ℕ)) :
    spanV n (v :: vs) = Submodule.span Letter (insert (vec n v) (vec n '' {v | v ∈ vs})) := by
  unfold spanV
  rw [show {x | x ∈ v :: vs} = insert v {x | x ∈ vs} from by ext; simp, Set.image_insert_eq]

/-- Every packed combination decodes to a word of the span (shifted by the start). -/
lemma foldl_stepC_sound (n : ℕ) (vs : List (List ℕ)) (hvs : ∀ v ∈ vs, Codes v)
    (acc : List ℕ) (x : ℕ) (hx : x ∈ vs.foldl stepC acc) :
    ∃ w ∈ acc, ∃ z ∈ spanV n vs, decV n x = decV n w + z := by
  induction vs generalizing acc with
  | nil => exact ⟨x, hx, 0, Submodule.zero_mem _, by simp⟩
  | cons v vs ih =>
    rw [List.foldl_cons] at hx
    obtain ⟨w', hw', z, hz, he⟩ :=
      ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) _ hx
    obtain ⟨w, hw, c, hc, rfl⟩ := mem_stepC.mp hw'
    refine ⟨w, hw, L4 c • vec n v + z, ?_, ?_⟩
    · rw [spanV_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert _ _))) ?_
      exact Submodule.span_mono (Set.subset_insert _ _) hz
    · rw [he, decV_xor, decV_pack8_mul4 n c hc v (hvs v List.mem_cons_self)]
      abel

/-- Every word of the span is decoded from some packed combination. -/
lemma foldl_stepC_complete (n : ℕ) (vs : List (List ℕ)) (hvs : ∀ v ∈ vs, Codes v)
    (acc : List ℕ) (w : ℕ) (hw : w ∈ acc) (z : Fin n → Letter) (hz : z ∈ spanV n vs) :
    ∃ x ∈ vs.foldl stepC acc, decV n x = decV n w + z := by
  induction vs generalizing acc w z with
  | nil =>
    have : z = 0 := by
      have h : spanV n [] = ⊥ := by simp [spanV]
      rw [h] at hz
      exact (Submodule.mem_bot _).mp hz
    exact ⟨w, hw, by simp [this]⟩
  | cons v vs ih =>
    rw [spanV_cons, Submodule.mem_span_insert] at hz
    obtain ⟨a, z', hz', rfl⟩ := hz
    obtain ⟨c, hc, rfl⟩ := L4_surj a
    have hw' : w ^^^ pack8 (v.map (mul4 c)) ∈ stepC acc v := mem_stepC.mpr ⟨w, hw, c, hc, rfl⟩
    obtain ⟨x, hx, he⟩ := ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) _ _ hw' z' hz'
    refine ⟨x, by rw [List.foldl_cons]; exact hx, ?_⟩
    rw [he, decV_xor, decV_pack8_mul4 n c hc v (hvs v List.mem_cons_self)]
    abel

lemma combos_sound (n : ℕ) (vs : List (List ℕ)) (hvs : ∀ v ∈ vs, Codes v) (x : ℕ)
    (hx : x ∈ combos vs) : decV n x ∈ spanV n vs := by
  rw [combos_eq] at hx
  obtain ⟨w, hw, z, hz, he⟩ := foldl_stepC_sound n vs hvs [0] x hx
  rw [List.mem_singleton.mp hw, decV_zero, zero_add] at he
  rw [he]; exact hz

lemma combos_complete (n : ℕ) (vs : List (List ℕ)) (hvs : ∀ v ∈ vs, Codes v)
    (z : Fin n → Letter) (hz : z ∈ spanV n vs) : ∃ x ∈ combos vs, decV n x = z := by
  rw [combos_eq]
  obtain ⟨x, hx, he⟩ := foldl_stepC_complete n vs hvs [0] 0 List.mem_cons_self z hz
  exact ⟨x, hx, by rw [he, decV_zero, zero_add]⟩

/-! ## The Hermitian form on codes -/

lemma foldl_inner4 (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < 4 ∧ p.2 < 4) (s : ℕ) :
    L4 (l.foldl (fun s p => s ^^^ mul4 (mul4 p.1 p.1) p.2) s) =
      L4 s + (l.map fun p => L4 p.1 ^ 2 * L4 p.2).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    have hp := hl p List.mem_cons_self
    rw [L4_xor, L4_mul (mul4_lt hp.1 hp.1) hp.2, L4_mul hp.1 hp.1, List.map_cons, List.sum_cons]
    ring

lemma sum_zip_map (f : ℕ → ℕ → Letter) (x y : List ℕ) (m : ℕ) (hx : x.length = m)
    (hy : y.length = m) :
    ((x.zip y).map fun p => f p.1 p.2).sum = ∑ j ∈ Finset.range m, f (x.getD j 0) (y.getD j 0) := by
  induction x generalizing y m with
  | nil =>
    subst hx
    simp
  | cons a x ih =>
    cases y with
    | nil => simp at hy hx; omega
    | cons b y =>
      subst hx
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at hy ⊢
      rw [Finset.sum_range_succ', ih y x.length rfl (by omega)]
      simp [add_comm]

lemma L4_inner4 (n : ℕ) (x y : List ℕ) (hx : x.length = n) (hy : y.length = n)
    (hx4 : Codes x) (hy4 : Codes y) : L4 (inner4 x y) = inner (vec n x) (vec n y) := by
  unfold inner4
  rw [foldl_inner4 _ ?_ 0, L4_zero, zero_add,
    sum_zip_map (fun a b => L4 a ^ 2 * L4 b) x y n hx hy]
  · unfold Theory.HermitianCode.inner vec
    rw [Fin.sum_univ_eq_sum_range (fun j => L4 (x.getD j 0) ^ 2 * L4 (y.getD j 0)) n]
  · intro p hp
    exact ⟨hx4 _ (List.of_mem_zip hp).1, hy4 _ (List.of_mem_zip hp).2⟩

lemma inner_of_inner4 (n : ℕ) (x y : List ℕ) (hx : x.length = n) (hy : y.length = n)
    (hx4 : Codes x) (hy4 : Codes y) (h : inner4 x y = 0) : inner (vec n x) (vec n y) = 0 := by
  rw [← L4_inner4 n x y hx hy hx4 hy4, h, L4_zero]

end Bound27.DesignAux
