import Mhd.Hall.Layer.Data
import Mathlib.Tactic.FinCases

/-!
# A four-site midpoint trajectory with an invisible restart state

The transverse components are the real and imaginary parts of a complex
field. The first Fourier mode registers the even and odd amplitudes with
a quarter-turn offset. Their Cayley multipliers differ by a quarter turn.
-/

namespace Mhd.HallLayer.Locked

open Complex (I normSq)

noncomputable section

abbrev State := Fin 4 → ℂ

def k : Fin 4 → ℝ := ![1, 6, 1, 6]

/-- The native midpoint equations with `h g / (8 dx²) = 1/8`. -/
def Step (u v : State) : Prop :=
  ∃ m : State, (∀ j,
    (m j).re - bend k (fun i ↦ (m i).im) j / 8 = (u j).re ∧
    (m j).im + bend k (fun i ↦ (m i).re) j / 8 = (u j).im) ∧
    ∀ j, v j = 2 * m j - u j

def mode (e o : ℂ) : State := ![e, I * o, -e, -(I * o)]

/-- The first coefficient uses the four weights exp(-2πij/4). -/
def low (u : State) : ℂ := (u 0 - I * u 1 - u 2 + I * u 3) / 4

/-- The complementary coefficient at frequency three. -/
def high (u : State) : ℂ := (u 0 + I * u 1 - u 2 - I * u 3) / 4

def energy (u : State) : ℝ := (∑ i, normSq (u i)) / 4

def oddFactor : ℂ := ⟨3 / 5, 4 / 5⟩

def state (n : ℕ) : State := mode ((I * oddFactor) ^ n) (oddFactor ^ n)

private theorem bend_four (u : Fin 4 → ℝ) :
    bend k u = ![6 * (u 2 - u 0) - 6 * (u 0 - u 2), 1 * (u 3 - u 1) - 1 * (u 1 - u 3),
      6 * (u 0 - u 2) - 6 * (u 2 - u 0), 1 * (u 1 - u 3) - 1 * (u 3 - u 1)] := by
  funext i
  fin_cases i <;> rfl

theorem mode_step (e o : ℂ) :
    Step (mode e o) (mode ((I * oddFactor) * e) (oddFactor * o)) := by
  let u := mode e o
  let v := mode ((I * oddFactor) * e) (oddFactor * o)
  refine ⟨fun i ↦ ⟨((u i).re + (v i).re) / 2, ((u i).im + (v i).im) / 2⟩, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [bend_four, u, v, mode, oddFactor] <;>
      constructor <;> ring
  · intro j
    apply Complex.ext <;> simp [u, v] <;> ring

theorem low_fourier (u : State) :
    low u = (∑ j : Fin 4, (-I) ^ j.val * u j) / 4 := by
  rw [Fin.sum_univ_four]
  change low u = ((-I) ^ 0 * u 0 + (-I) ^ 1 * u 1 + (-I) ^ 2 * u 2 + (-I) ^ 3 * u 3) / 4
  have h₂ : (-I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have h₃ : (-I) ^ 3 = I := by rw [pow_succ, h₂, neg_one_mul, neg_neg]
  simp only [low, pow_zero, pow_one, h₂, h₃, one_mul, neg_mul, sub_eq_add_neg]

theorem coefficients (e o : ℂ) :
    low (mode e o) = (e + o) / 2 ∧ high (mode e o) = (e - o) / 2 := by
  simp [low, high, mode, ← mul_assoc]
  constructor <;> ring

private theorem odd_unit : normSq oddFactor = 1 := by
  norm_num [oddFactor, Complex.normSq_apply]

/-- The full mass norm is constant while the first Fourier mode disappears
into frequency three at step two and returns at step four. -/
theorem hidden_mode :
    state 0 = ![1, I, -1, -I] ∧
    (∀ n, Step (state n) (state (n + 1))) ∧ (∀ n, energy (state n) = 1) ∧
    low (state 0) = 1 ∧ low (state 2) = 0 ∧ normSq (high (state 2)) = 1 ∧
    normSq (low (state 4)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [state, mode]
  · intro n
    unfold state
    rw [pow_succ', pow_succ']
    exact mode_step _ _
  · intro n
    simp [state, energy, mode, Fin.sum_univ_four, odd_unit]
    norm_num
  · rw [state, (coefficients _ _).1, pow_zero, pow_zero]
    ring
  · rw [state, (coefficients _ _).1, mul_pow, Complex.I_sq]
    ring
  · rw [state, (coefficients _ _).2, mul_pow, Complex.I_sq,
      show (-1 * oddFactor ^ 2 - oddFactor ^ 2) / 2 = -(oddFactor ^ 2) by ring]
    simp [odd_unit]
  · rw [state, (coefficients _ _).1, mul_pow, Complex.I_pow_four,
      show (1 * oddFactor ^ 4 + oddFactor ^ 4) / 2 = oddFactor ^ 4 by ring]
    simp [odd_unit]

/-- No rule using just the first Fourier coefficient predicts it two steps later. -/
theorem no_restart :
    ¬ ∃ f : ℂ → ℂ, ∀ u v w, Step u v → Step v w → f (low u) = low w := by
  rintro ⟨f, hf⟩
  have hz : Step 0 0 := by
    exact ⟨0, by simp [bend, flux], by simp⟩
  obtain ⟨_, hs, _, _, h₂, _, h₄⟩ := hidden_mode
  have hzero : f 0 = 0 := by simpa [low] using hf _ _ _ hz hz
  have h := hf _ _ _ (hs 2) (hs 3)
  change f (low (state 2)) = low (state 4) at h
  rw [h₂, hzero] at h
  rw [← h, Complex.normSq_zero] at h₄
  exact zero_ne_one h₄

end

end Mhd.HallLayer.Locked
