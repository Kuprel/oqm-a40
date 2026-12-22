import Mathlib.Tactic
/-!
# Eliminating input checks of weight three
Coordinates are expectations in the fixed ZZZ parity sector. After
averaging over permutations and simultaneous X/Y interchange, the
independent Pauli coordinates are I, XX, XY and Z. The identity below
works for any linear score in these four coordinates, without dividing
by the probability of the branch.
-/
namespace A40.Parity
noncomputable section

/-- Coordinates of two uncorrelated logical qubits encoded by appending
the parity of their bits (flipped for negative parity). -/
def encoded (s a b c d e f : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  L 1 ((a*d+b*e+a+d-s*(a*f+c*d))/6) ((a*e+b*d+b+e+s*(b*f+c*e))/6)
    ((c+f+s*c*f)/3)

/-- Twice the unnormalized postselection of three identical inputs. -/
def projected (s t : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  L (1+s*t^3) (t^2-s*t^3) (t^2+s*t^3) (t+s*t^2)

def score (r x y z : ℝ) := fun p a b c : ℝ => r*p + x*a + y*b + z*c

variable {t : ℝ} (r x y z : ℝ)

theorem even (ht : 7*t^2 = 1) :
    let L := score r x y z
    projected 1 t L =
      (3/14-t/2) * encoded 1 1 0 0 1 0 0 L +
      (3/14-3*t/14) * encoded 1 0 1 0 1 0 0 L +
      (1/7+6*t/7) * encoded 1 0 0 1 0 0 1 L +
      3/7 * encoded 1 t t t 0 1 0 L := by
  dsimp [projected,score,encoded]
  linear_combination (r*t/7 + x*(1-t)/7 + y*(1+t)/7 + z/7) * ht

theorem odd (ht : 7*t^2 = 1) :
    let L := score r x y z
    projected (-1) t L =
      (5/7-5*t/7) * encoded (-1) 0 0 1 1 0 0 L +
      (-6/7+18*t/7) * encoded (-1) 0 0 1 0 0 1 L +
      (8/7-2*t) * encoded (-1) t t t 0 1 0 L := by
  dsimp [projected,score,encoded]
  linear_combination (-r*t/7 + x*(5/3+t)/7 + y*(4/3-t)/7 - z/21) * ht

theorem eliminate (s : ℝ) (hs : s = 1 ∨ s = -1)
    (h0 : 0 < t) (ht : 7*t^2 = 1) :
    let L := score r x y z
    0 < projected s t L →
      0 < encoded s 1 0 0 1 0 0 L ∨
      0 < encoded s 0 1 0 1 0 0 L ∨
      0 < encoded s 0 0 1 0 0 1 L ∨
      0 < encoded s 0 0 1 1 0 0 L ∨
      0 < encoded s t t t 0 1 0 L := by
  have lo : 1/3 < t := by nlinarith
  have hi : t < 3/7 := by nlinarith
  intro L hp
  by_contra! h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  rcases hs with rfl | rfl
  · rw [even r x y z ht] at hp
    exact hp.not_ge (add_nonpos (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h2))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h3))
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h5))
  · rw [odd r x y z ht] at hp
    exact hp.not_ge (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h4)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h3))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h5))

theorem at_threshold (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let t := 1 / Real.sqrt 7
    let L := score r x y z
    0 < projected s t L →
      0 < encoded s 1 0 0 1 0 0 L ∨
      0 < encoded s 0 1 0 1 0 0 L ∨
      0 < encoded s 0 0 1 0 0 1 L ∨
      0 < encoded s 0 0 1 1 0 0 L ∨
      0 < encoded s t t t 0 1 0 L :=
  eliminate (t := 1 / Real.sqrt 7) r x y z s hs (by positivity)
    (by rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]; norm_num)

#print axioms at_threshold
end
end A40.Parity
