import A40.Rotations

/-!
# Parallel Clifford blocks and an outer decoder

All maps are inverse decoder tables. A layout names a register wire
by a pair of indices. Its first index selects the block and its second
selects a position in that block.
-/
open A40.ManyBitPauli
open scoped Fin.CommRing
namespace A40.Blocks
noncomputable section
variable {m k n : ℕ}

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem bit_xor (a b : Bool) : signBit (a ^^ b) = signBit a + signBit b := by
  cases a <;> cases b <;> rfl

theorem hasParity {ι : Type} [Fintype ι] (p : ι → Bool) :
    ∃ b, signBit b = ∑ i, signBit (p i) ∧ sign b = ∏ i, sign (p i) := by
  classical
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨false, by simp [signBit], by simp [sign]⟩
  | @insert i s h ih =>
    obtain ⟨b,he,hf⟩ := ih
    exact ⟨p i ^^ b, by rw [bit_xor,he,Finset.sum_insert h],
      by rw [sign_xor,hf,Finset.prod_insert h]⟩

def parity {ι : Type} [Fintype ι] (p : ι → Bool) := Classical.choose (hasParity p)

theorem parity_bit {ι : Type} [Fintype ι] (p : ι → Bool) :
    signBit (parity p) = ∑ i, signBit (p i) :=
  (Classical.choose_spec (hasParity p)).1

theorem parity_sign {ι : Type} [Fintype ι] (p : ι → Bool) :
    sign (parity p) = ∏ i, sign (p i) :=
  (Classical.choose_spec (hasParity p)).2

structure Layout (m k n : ℕ) where
  e : Fin (m+1) × Fin (k+1) ≃ Fin (n+1)
  origin : e (0,0) = 0

def width (m k : ℕ) := m+(m+1)*k

def layout (m k : ℕ) : Layout m k (width m k) :=
  let f : Fin (m+1) × Fin (k+1) ≃ Fin (width m k+1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,width]; ring)
  ⟨f.trans (Equiv.swap (f (0,0)) 0),Equiv.swap_apply_left _ _⟩

variable (l : Layout m k n)
def row (s : Labels (n+1)) (i : Fin (m+1)) : Labels (k+1) := fun j => s (l.e (i,j))

def head (s : Labels (n+1)) : Labels (m+1) := fun i => row l s i 0

def flat (x : Fin (m+1) → Labels (k+1)) : Labels (n+1) :=
  fun j => x (l.e.symm j).1 (l.e.symm j).2

@[simp] theorem row_flat (x : Fin (m+1) → Labels (k+1)) (i) :
    row l (flat l x) i = x i := by
  funext j
  simp [row,flat]

theorem row_ext {s r : Labels (n+1)} (h : ∀ i, row l s i = row l r i) : s = r := by
  funext j
  obtain ⟨⟨a,b⟩,rfl⟩ := l.e.surjective j
  exact congrFun (h a) b

theorem twist_sum (s r : Labels (n+1)) :
    twist s r = ∑ i, twist (row l s i) (row l r i) := by
  unfold twist
  rw [← Equiv.sum_comp l.e (fun j => exponent (s j) (r j)), Fintype.sum_prod_type]
  rfl

def parallel (E : Fin (m+1) → Action (k+1)) : Action (n+1) where
  image s := flat l (fun i => (E i).image (row l s i))
  minus s := parity (fun i => (E i).minus (row l s i))

@[simp] theorem parallel_row (E : Fin (m+1) → Action (k+1)) (s) (i) :
    row l ((parallel l E).image s) i = (E i).image (row l s i) := by simp [parallel]

@[simp] theorem row_zero (i) : row l 0 i = 0 := rfl
@[simp] theorem row_join (s r) (i) :
    row l (join s r) i = join (row l s i) (row l r i) := rfl

theorem parallel_law {E : Fin (m+1) → Action (k+1)} (he : ∀ i, (E i).law) :
    (parallel l E).law := by
  refine ⟨row_ext l (fun i => ?_),?_,fun s r => ⟨row_ext l (fun i => ?_),?_⟩⟩
  · simp only [parallel_row,row_zero,(he i).1]
  · have hf : signBit ((parallel l E).minus 0) = 0 := by
      rw [parallel,parity_bit]
      simp only [row_zero,fun i => (he i).2.1]
      simp [signBit]
    cases h : (parallel l E).minus 0
    · rfl
    · rw [h] at hf; exact False.elim (by revert hf; decide)
  · simp only [parallel_row,row_join,((he i).2.2 _ _).1]
  · have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => ((he i).2.2 (row l s i) (row l r i)).2)
    rw [twist_sum l,twist_sum l ((parallel l E).image s)]
    simp only [parallel_row, Finset.sum_add_distrib] at h ⊢
    simpa only [parallel,parity_bit,row_join] using h

def outer (D : Action (m+1)) : Action (n+1) where
  image s := flat l (fun i => Fin.cons (D.image (head l s) i) (fun j => row l s i j.succ))
  minus s := D.minus (head l s)

@[simp] theorem outer_head (D : Action (m+1)) (s) (i) :
    row l ((outer l D).image s) i 0 = D.image (head l s) i := by
  simp [outer]
@[simp] theorem outer_tail (D : Action (m+1)) (s) (i) (j : Fin k) :
    row l ((outer l D).image s) i j.succ = row l s i j.succ := by
  simp [outer]

theorem twist_outer (D : Action (m+1)) (s r : Labels (n+1)) :
    twist ((outer l D).image s) ((outer l D).image r) + twist (head l s) (head l r) =
    twist s r + twist (D.image (head l s)) (D.image (head l r)) := by
  rw [twist_sum l,twist_sum l s r]
  simp only [twist, Fin.sum_univ_succ (n:=k),outer_head,outer_tail,Finset.sum_add_distrib,head]
  abel

theorem outer_law {D : Action (m+1)} (hd : D.law) : (outer l D).law := by
  refine ⟨row_ext l (fun i => ?_),hd.2.1,fun s r => ⟨row_ext l (fun i => ?_),?_⟩⟩
  · funext j
    cases j using Fin.cases with
    | zero => rw [outer_head,show head l 0 = 0 from rfl,hd.1]; rfl
    | succ j => rw [outer_tail]
  · funext j
    cases j using Fin.cases with
    | zero =>
      rw [row_join,outer_head,show head l (join s r) = join (head l s) (head l r) from rfl,
        (hd.2.2 _ _).1]
      simp only [join,outer_head]
    | succ j =>
      simp only [row_join,outer_tail]
      simp only [join,outer_tail]
  · have hf := (hd.2.2 (head l s) (head l r)).2
    change twist s r + signBit (D.minus (join (head l s) (head l r))) =
      signBit (D.minus (head l s)) + signBit (D.minus (head l r)) +
        twist ((outer l D).image s) ((outer l D).image r)
    apply add_right_cancel (b := twist (head l s) (head l r))
    rw [add_assoc _ (twist ((outer l D).image s) _),twist_outer l]
    rw [add_assoc (twist s r),add_comm (signBit _) (twist _ _),hf]
    abel
end
end A40.Blocks
