import Bound27.DesignAux1

/-!
# The profile code of a packed word and the packed histograms

`code n (low n) (groupTerms 0 1 dims) x` is the mixed-radix code of the group
weights of the word `x` (the support read off the low two bits of each byte),
and a packed histogram with fields below `2^B` determines its fields.
-/

namespace Bound27.DesignAux
open Theory.HermitianCode Check Design Finset

/-! ## Bits of packed words -/

lemma testBit_pack8 (v : List ℕ) (hv : ∀ a ∈ v, a < 256) (p : ℕ) :
    (pack8 v).testBit p = (v.getD (p / 8) 0).testBit (p % 8) := by
  induction v generalizing p with
  | nil => simp [pack8_nil]
  | cons a v ih =>
    have ha : a < 2 ^ 8 := by have := hv a List.mem_cons_self; norm_num; omega
    rw [pack8_cons, Nat.add_comm, show (256 : ℕ) = 2 ^ 8 from rfl,
      Nat.testBit_two_pow_mul_add _ ha]
    split_ifs with hp
    · rw [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]; simp
    · rw [ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 8 := ⟨p - 8, by omega⟩
      have h1 : (q + 8) / 8 = q / 8 + 1 := by omega
      have h2 : (q + 8) % 8 = q % 8 := by omega
      rw [h1, h2, List.getD_cons_succ, Nat.add_sub_cancel]

lemma testBit_ite01 (P : Prop) [Decidable P] (i : ℕ) :
    (if P then 1 else 0 : ℕ).testBit i = decide (P ∧ i = 0) := by
  split_ifs with h
  · cases i with
    | zero => simp [h]
    | succ i => simp [Nat.testBit_succ]
  · simp [h]

lemma testBit_pair (x j : ℕ) :
    (x.testBit (8 * j) || x.testBit (8 * j + 1)) = decide ((x >>> (8 * j)) % 4 ≠ 0) := by
  have h0 : x.testBit (8 * j) = (x >>> (8 * j)).testBit 0 := by
    rw [Nat.testBit_shiftRight]; rfl
  have h1 : x.testBit (8 * j + 1) = (x >>> (8 * j)).testBit 1 := by
    rw [Nat.testBit_shiftRight]
  rw [h0, h1, Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero, ← Bool.decide_or]
  apply decide_eq_decide.mpr
  omega

lemma getD_range_map (n : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    ((List.range n).map b).getD j 0 = if j < n then b j else 0 := by
  by_cases h : j < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma getD_replicate_one (n j : ℕ) :
    (List.replicate n 1).getD j 0 = if j < n then 1 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

lemma getD_mask (off d j : ℕ) :
    (List.replicate off 0 ++ List.replicate d 1).getD j 0 =
      if off ≤ j ∧ j < off + d then 1 else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < off
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_replicate]
    simp [hj]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
    simp only [List.length_replicate]
    split_ifs <;> simp <;> omega

lemma lt256_replicate_one (n : ℕ) : ∀ a ∈ List.replicate n 1, a < 256 := by
  intro a ha; rw [List.eq_of_mem_replicate ha]; norm_num

lemma lt256_mask (off d : ℕ) : ∀ a ∈ List.replicate off 0 ++ List.replicate d 1, a < 256 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h <;> rw [List.eq_of_mem_replicate h] <;> norm_num

lemma lt256_range_map01 (n : ℕ) (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) :
    ∀ a ∈ (List.range n).map b, a < 256 := by
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  have := hb j; omega

/-- The bits of a group's nonzero sites. -/
def wbit (off d x j : ℕ) : ℕ := if off ≤ j ∧ j < off + d ∧ (x >>> (8 * j)) % 4 ≠ 0 then 1 else 0

lemma window_eq (n off d x : ℕ) :
    Nat.land (Nat.land (Nat.lor x (Nat.shiftRight x 1)) (low n))
        (pack8 (List.replicate off 0 ++ List.replicate d 1)) =
      pack8 ((List.range n).map (wbit off d x)) := by
  apply Nat.eq_of_testBit_eq
  intro p
  have hb : ∀ j, wbit off d x j ≤ 1 := fun j => by unfold wbit; split_ifs <;> omega
  change ((x ||| x >>> 1) &&& low n &&& pack8 _).testBit p = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, low,
    testBit_pack8 _ (lt256_replicate_one n), testBit_pack8 _ (lt256_mask off d),
    testBit_pack8 _ (lt256_range_map01 n _ hb), getD_replicate_one, getD_mask,
    getD_range_map]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 8 ∧ p = 8 * j + r :=
    ⟨p / 8, p % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  have hj : (8 * j + r) / 8 = j := by omega
  have hr' : (8 * j + r) % 8 = r := by omega
  rw [hj, hr']
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.add_zero, Nat.add_comm 1]
    rw [testBit_pair]
    by_cases hjn : j < n
    · simp only [hjn, if_true, wbit, testBit_ite01]
      by_cases hw : off ≤ j ∧ j < off + d
      · simp [hw]
      · have : ¬ off ≤ j ∨ ¬ j < off + d := by tauto
        rcases this with h | h <;> simp [h]
    · simp [hjn]
  · simp only [testBit_ite01, hr0, and_false, decide_false, Bool.and_false]
    split_ifs <;> simp [wbit, testBit_ite01, hr0]

/-! ## Reading a byte off a product -/

lemma pack8_eq_sum (l : List ℕ) : pack8 l = ∑ j ∈ range l.length, l.getD j 0 * 256 ^ j := by
  induction l with
  | nil => simp [pack8_nil]
  | cons a l ih =>
    rw [pack8_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

lemma digit (X : ℕ) (hX : 0 < X) (M : ℕ) (a : ℕ → ℕ) (ha : ∀ c < M, a c < X) (k : ℕ)
    (hk : k < M) : (∑ c ∈ range M, a c * X ^ c) / X ^ k % X = a k := by
  induction M generalizing a k with
  | zero => omega
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ c ∈ range M, a (c + 1) * X ^ (c + 1) = X * ∑ c ∈ range M, a (c + 1) * X ^ c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, pow_zero, mul_one]
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (ha 0 (by omega))
    | succ k =>
      rw [pow_succ, mul_comm (X ^ k) X, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hX,
        Nat.div_eq_of_lt (ha 0 (by omega)), add_zero]
      exact ih (fun c => a (c + 1)) (fun c hc => ha (c + 1) (by omega)) k (by omega)

lemma packed_eq (X M : ℕ) (hX : 0 < X) (a b : ℕ → ℕ) (ha : ∀ c < M, a c < X)
    (hb : ∀ c < M, b c < X) (h : ∑ c ∈ range M, a c * X ^ c = ∑ c ∈ range M, b c * X ^ c)
    (k : ℕ) (hk : k < M) : a k = b k := by
  rw [← digit X hX M a ha k hk, h, digit X hX M b hb k hk]

lemma weight_extract (n : ℕ) (hn0 : 0 < n) (hn : n < 256) (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) :
    (pack8 ((List.range n).map b) * low n) / 256 ^ (n - 1) % 256 = ∑ j ∈ range n, b j := by
  have hX : pack8 ((List.range n).map b) = ∑ j ∈ range n, b j * 256 ^ j := by
    rw [pack8_eq_sum, List.length_map, List.length_range]
    exact Finset.sum_congr rfl fun j hj => by
      rw [getD_range_map, if_pos (Finset.mem_range.mp hj)]
  have hlo : low n = ∑ i ∈ range n, 256 ^ i := by
    rw [low, pack8_eq_sum, List.length_replicate]
    exact Finset.sum_congr rfl fun j hj => by
      rw [getD_replicate_one, if_pos (Finset.mem_range.mp hj), one_mul]
  let c : ℕ → ℕ := fun m => ∑ j ∈ range n, ∑ i ∈ range n, if i + j = m then b j else 0
  have key : pack8 ((List.range n).map b) * low n = ∑ m ∈ range (2 * n), c m * 256 ^ m := by
    symm
    calc ∑ m ∈ range (2 * n), c m * 256 ^ m
        = ∑ m ∈ range (2 * n), ∑ j ∈ range n, ∑ i ∈ range n,
            (if i + j = m then b j * 256 ^ m else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [c, Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ j ∈ range n, ∑ i ∈ range n, ∑ m ∈ range (2 * n),
            (if i + j = m then b j * 256 ^ m else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ j ∈ range n, ∑ i ∈ range n, b j * 256 ^ j * 256 ^ i := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_ite_eq, if_pos (by simp at hi hj ⊢; omega), pow_add]
          ring
      _ = pack8 ((List.range n).map b) * low n := by
          rw [hX, hlo, Finset.sum_mul_sum]
  have hc : ∀ m < 2 * n, c m < 256 := by
    intro m _
    have h1 : ∀ j ∈ range n, (∑ i ∈ range n, if i + j = m then b j else 0) ≤ 1 := by
      intro j _
      calc (∑ i ∈ range n, if i + j = m then b j else 0)
          ≤ ∑ i ∈ range n, if m - j = i then 1 else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h1 h2 <;> first | omega | exact hb j
        _ ≤ 1 := by rw [Finset.sum_ite_eq]; split_ifs <;> omega
    have := Finset.sum_le_sum h1
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
    show (∑ j ∈ range n, ∑ i ∈ range n, if i + j = m then b j else 0) < 256
    omega
  have hcn : c (n - 1) = ∑ j ∈ range n, b j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Finset.sum_congr rfl (g := fun i => if n - 1 - j = i then b j else 0)
      (fun i _ => by congr 1; apply propext; omega), Finset.sum_ite_eq,
      if_pos (by simp; omega)]
  rw [key, digit 256 (by norm_num) (2 * n) c hc (n - 1) (by omega), hcn]

/-! ## The profile code -/

/-- Group weights of a support `S`, groups consecutive of sizes `ds` from `off`. -/
def FP : List ℕ → ℕ → Finset ℕ → List ℕ
  | [], _, _ => []
  | d :: ds, off, S => (S.filter fun j => off ≤ j ∧ j < off + d).card :: FP ds (off + d) S

/-- The support of a packed word on `n` sites. -/
def suppN (n x : ℕ) : Finset ℕ := (range n).filter fun j => (x >>> (8 * j)) % 4 ≠ 0

lemma group_weight (n : ℕ) (hn0 : 0 < n) (hn : n < 256) (off d x : ℕ) :
    Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.land (Nat.lor x (Nat.shiftRight x 1))
        (low n)) (pack8 (List.replicate off 0 ++ List.replicate d 1))) (low n))
        (8 * (n - 1))) 255 =
      ((suppN n x).filter fun j => off ≤ j ∧ j < off + d).card := by
  rw [window_eq]
  have hb : ∀ j, wbit off d x j ≤ 1 := fun j => by unfold wbit; split_ifs <;> omega
  change (pack8 _ * low n) >>> (8 * (n - 1)) &&& 2 ^ 8 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul,
    show (2 : ℕ) ^ 8 = 256 from rfl, weight_extract n hn0 hn _ hb, Finset.card_filter]
  unfold suppN
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold wbit
  by_cases h1 : off ≤ j ∧ j < off + d <;> by_cases h2 : (x >>> (8 * j)) % 4 ≠ 0 <;> simp [h1, h2]

lemma codeAux_eq (n : ℕ) (hn0 : 0 < n) (hn : n < 256) (x : ℕ) (ds : List ℕ) (off pl s : ℕ) :
    codeAux (8 * (n - 1)) (low n) (Nat.land (Nat.lor x (Nat.shiftRight x 1)) (low n))
        (groupTerms off pl ds) s = s + pl * keyCode ds (FP ds off (suppN n x)) := by
  induction ds generalizing off pl s with
  | nil => simp [groupTerms, codeAux, keyCode]
  | cons d ds ih =>
    simp only [groupTerms, codeAux]
    rw [ih, group_weight n hn0 hn]
    simp only [FP, keyCode]
    change s + _ * pl + _ = _
    ring

lemma code_eq (n : ℕ) (hn0 : 0 < n) (hn : n < 256) (dims : List ℕ) (x : ℕ) :
    code n (low n) (groupTerms 0 1 dims) x = keyCode dims (FP dims 0 (suppN n x)) := by
  unfold code
  rw [codeAux_eq n hn0 hn]
  ring

/-! ## Keys -/

lemma keyOK_cons (d a : ℕ) (ds u : List ℕ) :
    keyOK (d :: ds) (a :: u) = true ↔ a ≤ d ∧ keyOK ds u = true := by
  simp [keyOK]
  tauto

lemma keyOK_length {ds u : List ℕ} (h : keyOK ds u = true) : u.length = ds.length := by
  simp only [keyOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma keyCode_lt (ds u : List ℕ) (h : keyOK ds u = true) : keyCode ds u < numPos ds := by
  induction ds generalizing u with
  | nil => simp [keyCode, numPos]
  | cons d ds ih =>
    cases u with
    | nil => have := keyOK_length h; simp at this
    | cons a u =>
      rw [keyOK_cons] at h
      have h2 := ih u h.2
      simp only [keyCode, numPos]
      nlinarith

lemma keyCode_inj (ds u u' : List ℕ) (h : keyOK ds u = true) (h' : keyOK ds u' = true)
    (he : keyCode ds u = keyCode ds u') : u = u' := by
  induction ds generalizing u u' with
  | nil =>
    have := keyOK_length h; have := keyOK_length h'
    simp_all
  | cons d ds ih =>
    cases u with
    | nil => have := keyOK_length h; simp at this
    | cons a u =>
      cases u' with
      | nil => have := keyOK_length h'; simp at this
      | cons a' u' =>
        rw [keyOK_cons] at h h'
        simp only [keyCode] at he
        have h1 : a = a' := by
          have := congrArg (· % (d + 1)) he
          simp only [Nat.add_mul_mod_self_left] at this
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        subst h1
        have h2 : keyCode ds u = keyCode ds u' :=
          Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (Nat.add_left_cancel he)
        rw [ih u u' h.2 h'.2 h2]

lemma FP_length (ds : List ℕ) (off : ℕ) (S : Finset ℕ) : (FP ds off S).length = ds.length := by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih => simp [FP, ih]

lemma keyOK_FP (ds : List ℕ) (off : ℕ) (S : Finset ℕ) : keyOK ds (FP ds off S) = true := by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    rw [FP, keyOK_cons]
    refine ⟨?_, ih _⟩
    calc (S.filter fun j => off ≤ j ∧ j < off + d).card
        ≤ (Finset.Ico off (off + d)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter] at hj
          simp [hj.2.1, hj.2.2]
      _ = d := by simp

/-! ## Packed histograms -/

lemma histAux_eq (B n lo : ℕ) (gt : List (ℕ × ℕ)) (rep : ℕ) (ws : List ℕ) (h : ℕ) :
    histAux B n lo gt rep ws h = h + (ws.map fun w => 2 ^ (B * code n lo gt (rep ^^^ w))).sum := by
  induction ws generalizing h with
  | nil => simp [histAux]
  | cons w ws ih =>
    simp only [histAux]
    rw [ih]
    simp only [List.map_cons, List.sum_cons]
    change h + 1 <<< (B * code n lo gt (rep ^^^ w)) + _ = _
    rw [Nat.shiftLeft_eq, one_mul]
    ring

lemma hist_eq (B n lo : ℕ) (gt : List (ℕ × ℕ)) (ws : List ℕ) (rep : ℕ) :
    hist B n lo gt ws rep = (ws.map fun w => 2 ^ (B * code n lo gt (rep ^^^ w))).sum := by
  unfold hist; rw [histAux_eq, zero_add]

lemma foldl_add_eq {α : Type*} (f : α → ℕ) (l : List α) (s : ℕ) :
    l.foldl (fun h x => h + f x) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp; ring

lemma typeHist_eq (B : ℕ) (p : Part) (t : ℕ) :
    typeHist B p t =
      ((p.keys.zip p.counts).map fun x => x.2.getD t 0 * 2 ^ (B * keyCode p.dims x.1)).sum := by
  unfold typeHist
  have := foldl_add_eq (fun x : List ℕ × List ℕ => x.2.getD t 0 * 2 ^ (B * keyCode p.dims x.1))
    (p.keys.zip p.counts) 0
  rw [zero_add] at this
  rw [← this]
  simp only [Nat.shiftLeft_eq]

lemma sum_pack {α : Type*} (l : List α) (f g : α → ℕ) (X M : ℕ) (hf : ∀ x ∈ l, f x < M) :
    (l.map fun x => g x * X ^ f x).sum =
      ∑ c ∈ range M, (l.map fun x => if f x = c then g x else 0).sum * X ^ c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hf a List.mem_cons_self))]

lemma sum_ite_eq_zero {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≠ c) :
    (l.map fun x => if f x = c then g x else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  simp [h x hx]

lemma sum_ite_lt {α : Type*} (l : List α) (f g : α → ℕ) (X : ℕ) (hX : 0 < X)
    (hl : (l.map f).Nodup) (hg : ∀ x ∈ l, g x < X) (c : ℕ) :
    (l.map fun x => if f x = c then g x else 0).sum < X := by
  induction l with
  | nil => simpa using hX
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases ha : f a = c
    · rw [if_pos ha, sum_ite_eq_zero l f g c]
      · simpa using hg a List.mem_cons_self
      · intro x hx hxc
        exact hl.1 (List.mem_map.mpr ⟨x, hx, hxc.trans ha.symm⟩)
    · rw [if_neg ha, zero_add]
      exact ih hl.2 (fun x hx => hg x (List.mem_cons_of_mem _ hx))

lemma sum_ite_one_le {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => if f x = c then 1 else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

end Bound27.DesignAux
