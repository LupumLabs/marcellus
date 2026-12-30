import Navier.RK3Capture.DivergenceEstimate

/-! Work from signed cells or peaks, invariant to constant offsets. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Kinetic Weighted

namespace DivergenceEstimate

variable {C : Type} [Fintype C] {d : C → ℝ}

def centered (p : C → ℝ) (i : C) := p i - mean p

theorem sum_centered (p : C → ℝ) : ∑ i, centered p i = 0 := by
  cases isEmpty_or_nonempty C with
  | inl e => simp
  | inr e =>
    have n : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold centered
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mean, mul_div_cancel₀ _ n, sub_self]

/-- Both changes are in real arithmetic on the decoded words. -/
theorem drop_level (p f : C → ℝ) (k : ℝ) :
    pairing (centered p) (fun i => f i + k) = pairing (centered p) f := by
  rw [pairing, pairing]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_centered, zero_mul, add_zero]

theorem gauge (p : C → ℝ) (k : ℝ) : centered (fun i => p i + k) = centered p := by
  funext i
  have n : (Fintype.card C : ℝ) ≠ 0 := by
    letI : Nonempty C := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [centered, mean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ k n, add_sub_add_right_eq_sub]

variable (e : DivergenceEstimate d) (p : C → ℝ)

def value := pairing (centered p) e.reading

def cost := ∑ i, |centered p i| * e.radius i

/-- Center the coefficient once. This discards even a poorly
estimated level while preserving the signed part of the work. -/
theorem bound (closed : ∑ i, d i = 0) : |pairing p d - e.value p| ≤ e.cost p := by
  obtain ⟨k, hk⟩ := e.error
  have exact : pairing (centered p) d = pairing p d := by
    simp only [pairing, centered, sub_mul, sum_sub_distrib, ← mul_sum, closed, mul_zero, sub_zero]
  rw [← exact, value, ← drop_level p e.reading k, pairing, pairing, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)

end DivergenceEstimate

namespace Binary64.Projection

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  {x : Projection A C} {w : Walls m} {dt : Sample}

def sampleWork (e : x.Samples w dt) :=
  writes fun s => (e s).value (x.coefficient w dt s)

def sampleCost (e : x.Samples w dt) :=
  writes fun s => (e s).cost (x.coefficient w dt s)

theorem sample_error (e : x.Samples w dt) :
    |x.divergenceTerm w dt (x.divergence w dt) - sampleWork e| ≤ sampleCost e := by
  have each (s : Stage) := (e s).bound (x.coefficient w dt s)
    (total_zero (m := m) (velocity (x.step w dt) s))
  have bound := writes_bound _ _ each
  rw [divergenceTerm, sampleWork, sampleCost]
  rw [show ∀ a b : Stage → ℝ, writes a - writes b = writes (fun s => a s - b s) by
    intros; unfold writes; ring]
  exact bound

/-- For peak-only observations every signed reading is zero.
There is one peak charge per stage. -/
theorem peaks_work (r : x.Readings w) (run : x.Run w dt) (last : x.Finite)
    {a b : Sample} (p : r.Peaks a b) :
    sampleWork (r.peaks run last p) = 0 := by
  simp [sampleWork, writes, DivergenceEstimate.value, pairing, Readings.peaks,
    stages, DivergenceEstimate.maximum, Stencil.maximum]

end Binary64.Projection

/-- info: 'Navier.RK3Capture.DivergenceEstimate.drop_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DivergenceEstimate.drop_level

/-- info: 'Navier.RK3Capture.DivergenceEstimate.gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DivergenceEstimate.gauge

/-- info: 'Navier.RK3Capture.DivergenceEstimate.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DivergenceEstimate.bound

/-- info: 'Navier.RK3Capture.Binary64.Projection.sample_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.sample_error

/-- info: 'Navier.RK3Capture.Binary64.Projection.peaks_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.peaks_work

end
end Navier.RK3Capture
