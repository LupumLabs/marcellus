import Navier.RK3Capture.Inflow

/-! Separate error in the area and the mean held gradient from
rounding of the integrated wall flux. Both end faces point inward. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted

namespace Inflow

variable {A C : Type} {k : Sample}

namespace End

/-- Error in the sampled mean gradient, multiplied by the number of
faces and diffusivity. This also handles a zero face count. -/
def gradientError (s : Stage) (g : ℝ) (seam : Finset C) (c : C → ℝ) : End k → ℝ
  | .held wall gradient =>
    if pos : 0 < k.value then
      k.value * (seam.card * (gradient pos s).value -
        2 * g * ∑ i ∈ seam, (wall.value - c i))
    else 0
  | _ => 0

theorem intensity_sum (s : Stage) (g : ℝ) (seam : Finset C) (c : C → ℝ)
    (e : End k) (hk : 0 ≤ k.value) :
    (seam.card:ℝ) * e.intensity s = (∑ i ∈ seam, e.side.inward k.value g (c i)) +
      e.gradientError s g seam c := by
  cases e with
  | insulated => simp [intensity, side, Side.inward, gradientError]
  | flux q => simp [intensity, side, Side.inward, gradientError, nsmul_eq_mul]
  | held wall gradient =>
    by_cases pos : 0 < k.value
    · simp only [intensity, side, Side.inward, gradientError, dif_pos pos, ← mul_sum]
      ring
    · have zero := le_antisymm (not_lt.mp pos) hk
      simp [intensity, side, Side.inward, gradientError, zero]

end End

variable [Fintype C] {m : Mesh A C} (w : Walls m)

def seam (a : A) : Finset C := univ.filter (fun i => w.cut a i)

variable (v : ℝ) (c : Step C) (s : Stage)

def areaError (a : A) : Axis k → ℝ
  | none => 0
  | some p => (p.area.value - v * m.g a * (seam w a).card) *
      (p.lower.intensity s + p.upper.intensity s)

def gradientError (a : A) : Axis k → ℝ
  | none => 0
  | some p => v * m.g a *
      (p.lower.gradientError s (m.g a) (seam w a) (c.sample s) +
       p.upper.gradientError s (m.g a) (seam w a) (fun i => c.sample s (m.prev a i)))

variable (boundary : A → Axis k)

theorem link_sum (a : A) :
    (∑ i, (w.scalarLinks (sides ∘ boundary) a i).mass k.value (m.g a)
      (c.sample s (m.prev a i)) (c.sample s i)) =
      m.g a * ((∑ i ∈ seam w a, (sides (boundary a)).1.inward k.value (m.g a) (c.sample s i)) +
        ∑ i ∈ seam w a, (sides (boundary a)).2.inward k.value (m.g a)
          (c.sample s (m.prev a i))) := by
  rw [← sum_add_distrib, mul_sum, seam, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  cases h : w.cut a i <;> simp [Walls.scalarLinks, h, Link.mass]

theorem axis_rate (hk : 0 ≤ k.value) (a : A) :
    rate s (boundary a) =
      v * (∑ i, (w.scalarLinks (sides ∘ boundary) a i).mass k.value (m.g a)
        (c.sample s (m.prev a i)) (c.sample s i)) +
      (areaError w v s a (boundary a) + gradientError w v c s a (boundary a)) := by
  rw [link_sum]
  cases h : boundary a with
  | none => simp [rate, sides, Side.inward, areaError, gradientError]
  | some p =>
    have lower := p.lower.intensity_sum s (m.g a) (seam w a) (c.sample s) hk
    have upper := p.upper.intensity_sum s (m.g a) (seam w a)
      (fun i => c.sample s (m.prev a i)) hk
    simp only [rate, sides, areaError, gradientError]
    rw [show p.area.value *
        (p.lower.intensity s + p.upper.intensity s) =
        (p.area.value - v * m.g a * (seam w a).card) *
          (p.lower.intensity s + p.upper.intensity s) +
        v * m.g a * ((seam w a).card * p.lower.intensity s +
          (seam w a).card * p.upper.intensity s) by ring, lower, upper]
    ring

variable [Fintype A]

def evaluation (stage : Stage) : ℝ :=
  ∑ a, (areaError w v stage a (boundary a) + gradientError w v c stage a (boundary a))

theorem rate_eq (hk : 0 ≤ k.value) :
    rates boundary s = v * wallMass c w (sides ∘ boundary) k.value s +
      evaluation w v c boundary s := by
  rw [rates, wallMass, Mesh.linkSum, evaluation, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun a _ => axis_rate w v c s boundary hk a)

theorem integrated (hk : 0 ≤ k.value) (dt : ℝ) :
    integrate dt (rates boundary) = v * integrate dt (wallMass c w (sides ∘ boundary) k.value) +
      integrate dt (evaluation w v c boundary) := by
  simp only [integrate, rate_eq w v c _ boundary hk]
  ring

/-- Integration of evaluated wall inputs, with the residual relative
to the discrete mass law split into wall evaluation and conversion. -/
theorem word_error (hk : 0 ≤ k.value) (dt : U64) (ht : exponent dt < 2047)
    (order : List A) (visits : order.Perm (univ : Finset A).toList)
    (count : Fintype.card A < 2^61) (word : U64)
    (scratch : Navier.ExactSumCapture.Report.Scratch)
    (actual : Weighted.converted (run boundary order) dt one scratch = ok word)
    (finite : exponent word < 2047) :
    |realValue word - v * integrate (realValue dt) (wallMass c w (sides ∘ boundary) k.value)| ≤
      errorBound (integrate (realValue dt) (rates boundary)) +
        |integrate (realValue dt) (evaluation w v c boundary)| := by
  obtain ⟨result, correct, eq⟩ := converted boundary order order visits visits count dt ht
  obtain rfl := Result.ok.inj ((eq scratch).1.symm.trans actual)
  refine (abs_sub_le _ _ _).trans (add_le_add (correct.error finite) ?_)
  rw [integrated w v c boundary hk, add_sub_cancel_left]

end Inflow

/-- info: 'Navier.RK3Capture.Inflow.End.intensity_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.End.intensity_sum

/-- info: 'Navier.RK3Capture.Inflow.axis_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.axis_rate

/-- info: 'Navier.RK3Capture.Inflow.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.integrated

/-- info: 'Navier.RK3Capture.Inflow.word_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.word_error

end
end Navier.RK3Capture
