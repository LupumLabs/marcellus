import Navier.Stokes3PressureStepCapture.Pressure
import Navier.Stokes3Analytic.Observation.HeatRowPhase

/-! Raw coordinate interpretation of the normalized shifted pressure row. -/

open Aeneas Aeneas.Std
open Navier.Stokes3ProjectionBoxCapture (Frequency word)

namespace Navier.Stokes3PressureStepCapture

open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase
open Navier.Stokes3Analytic.Pressure (complexify)

set_option autoImplicit false

noncomputable def pressureContribution (g : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ((2 * s : ℝ) : ℂ) • pressureSymbol g v

/-- Splitting the actual analytic normal row into its viscous term and the
sum of the single-shift contributions used by the native fold. -/
theorem normalizedRow_eq_viscous_add_pressure_sum (nu D : ℝ) (c : Fin 3 → ℤ)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (S : Finset Mode) (l : Mode) :
    let g := wave c l
    let viscous := (Complex.I * (nu * (2 * Real.pi / D) : ℝ) * (symbol L P l : ℂ)) •
      ((g P.axis : ℂ) • EuclideanSpace.single P.axis 1 + (g P.axis : ℂ) • EuclideanSpace.single P.axis 1)
    normalizedRow nu D c L P v S P.axis l = viscous +
      ∑ m ∈ S, pressureContribution (wave c (l + m)) (symbol L P (l + m)) (shifted L P v m) := by
  intro g viscous
  rw [normalizedRow, if_pos rfl]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pressureContribution, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem coordinate_formula (g : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    pressureContribution g s v i =
      ((2 * s * g i / (∑ j : Fin 3, (g j)^2) : ℝ) : ℂ) * ∑ j : Fin 3, (g j : ℂ) * v j := by
  have normSq : ‖g‖^2 = ∑ j : Fin 3, (g j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [pressureContribution, pressureSymbol, normSq, dotWave, PiLp.smul_apply, smul_eq_mul]
  change ((2 * s : ℝ) : ℂ) * (((∑ j : Fin 3, (g j : ℂ) * v j) /
    (((∑ j : Fin 3, (g j)^2) : ℝ) : ℂ)) * (g i : ℂ)) = _
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem re_dot (g : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    (∑ j : Fin 3, (g j : ℂ) * v j).re =
      (g 0 * (v 0).re + g 1 * (v 1).re + g 2 * (v 2).re) := by
  simp [Fin.sum_univ_three, Complex.mul_re]

private theorem im_dot (g : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    (∑ j : Fin 3, (g j : ℂ) * v j).im =
      (g 0 * (v 0).im + g 1 * (v 1).im + g 2 * (v 2).im) := by
  simp [Fin.sum_univ_three, Complex.mul_im]

private theorem raw_coordinate (g : Frequency) (wave : EuclideanSpace ℝ (Fin 3))
    (hg : ∀ j : Fin 3, wave j = (word g j).val)
    (s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    correction g ((2 : ℝ)^48 * s) (fun j => (2 : ℝ)^48 * v j) i =
      (2 : ℝ)^48 * (2 * s * wave i / (∑ j : Fin 3, (wave j)^2) *
        (wave 0 * v 0 + wave 1 * v 1 + wave 2 * v 2)) := by
  unfold correction
  change (2 : ℝ)^48 * s * (((2 : ℝ)^48 * v 0) * (word g (0 : Fin 3)).val +
    ((2 : ℝ)^48 * v 1) * (word g (1 : Fin 3)).val +
    ((2 : ℝ)^48 * v 2) * (word g (2 : Fin 3)).val) /
    ((((word g (0 : Fin 3)).val^2 + (word g (1 : Fin 3)).val^2 + (word g (2 : Fin 3)).val^2 : Int) : ℝ) * (2 : ℝ)^48) *
    (2 * (word g i).val) = _
  push_cast
  have h₀ := hg 0
  have h₁ := hg 1
  have h₂ := hg 2
  simp only [Fin.sum_univ_three, ← h₀, ← h₁, ← h₂, ← hg i]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have grid : (2 : ℝ)^48 * ((2 : ℝ)^48)⁻¹ = 1 := by norm_num
  calc
    _ = ((2 : ℝ)^48 * ((2 : ℝ)^48)⁻¹) *
        ((2 : ℝ)^48 * (2 * s * wave i * (wave 0^2 + wave 1^2 + wave 2^2)⁻¹ *
          (wave 0 * v 0 + wave 1 * v 1 + wave 2 * v 2))) := by ring
    _ = _ := by rw [grid, one_mul]

/-- The raw coordinate formula used in the native pressure enclosure, applied
to the two exact sinc factors and the phase-shifted reference coefficient,
is exactly the corresponding summand in the analytic normalized row. -/
theorem correction_eq_normalized_term (g : Frequency) (c : Fin 3 → ℤ) (l m : Mode)
    (hg : ∀ j : Fin 3, (word g j).val = c j * (l + m) j)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (i : Fin 3) :
    let s := symbol L P (l + m)
    let z := shifted L P v m
    let term := pressureContribution (wave c (l + m)) s z i
    correction g ((2 : ℝ)^48 * s) (fun j => (2 : ℝ)^48 * (z j).re) i =
      (2 : ℝ)^48 * term.re ∧
    correction g ((2 : ℝ)^48 * s) (fun j => (2 : ℝ)^48 * (z j).im) i =
      (2 : ℝ)^48 * term.im := by
  intro s z term
  have w (j : Fin 3) : wave c (l + m) j = (word g j).val := by
    change (↑(c j * (l + m) j) : ℝ) = (word g j).val
    rw [hg j]
  have formula := coordinate_formula (wave c (l + m)) s z i
  have tre : term.re = (2 * s * wave c (l + m) i / (∑ j : Fin 3, (wave c (l + m) j)^2) *
      (wave c (l + m) 0 * (z 0).re + wave c (l + m) 1 * (z 1).re + wave c (l + m) 2 * (z 2).re)) := by
    change (pressureContribution (wave c (l + m)) s z i).re = _
    rw [formula, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_dot]
  have tim : term.im = (2 * s * wave c (l + m) i / (∑ j : Fin 3, (wave c (l + m) j)^2) *
      (wave c (l + m) 0 * (z 0).im + wave c (l + m) 1 * (z 1).im + wave c (l + m) 2 * (z 2).im)) := by
    change (pressureContribution (wave c (l + m)) s z i).im = _
    rw [formula, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, im_dot]
  exact ⟨by rw [tre]; exact raw_coordinate g _ w s _ i,
    by rw [tim]; exact raw_coordinate g _ w s _ i⟩

open NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Row Endpoints boxBound encloses rowPart)
open Aeneas.Std.Result

/-- Composition of the actual emitted step and the analytic single-shift
pressure term. The three box premises are the interface to the accumulator,
shifted coefficient producer, and sinc table lookup. -/
theorem pressure_step_encloses_normalized_term
    (x : Row) (vWords : Words) (sinc : Endpoints) (g : Frequency)
    {A : ℤ} (hA : A ≤ (2 : ℤ)^111)
    (hx : ∀ (i : Fin 3) (k : Fin 4), |(word (word x i) k).val| ≤ A)
    (hv : ∀ (i : Fin 3) (k : Fin 4), |(word (word vWords i) k).val| ≤ (2 : ℤ)^56)
    (hSinc : boxBound sinc ((2 : ℤ)^48))
    (hg : ∀ i : Fin 3, |(word g i).val| ≤ (2 : ℤ)^20)
    (c : Fin 3 → ℤ) (l m : Mode)
    (frequency : ∀ j : Fin 3, (word g j).val = c j * (l + m) j)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (acc : EuclideanSpace ℂ (Fin 3))
    (ar : ∀ i : Fin 3, encloses (word (rowPart x 0 1) i) ((2 : ℝ)^48 * (acc i).re))
    (ai : ∀ i : Fin 3, encloses (word (rowPart x 2 3) i) ((2 : ℝ)^48 * (acc i).im))
    (vr : ∀ i : Fin 3, encloses (word (coefficientRe vWords) i) ((2 : ℝ)^48 * (shifted L P v m i).re))
    (vi : ∀ i : Fin 3, encloses (word (coefficientIm vWords) i) ((2 : ℝ)^48 * (shifted L P v m i).im))
    (hs : encloses sinc ((2 : ℝ)^48 * symbol L P (l + m))) :
    let term := pressureContribution (wave c (l + m)) (symbol L P (l + m)) (shifted L P v m)
    ∃ out, kernel.pressure_step x vWords sinc g = ok out ∧
      (∀ (i : Fin 3) (k : Fin 4), |(word (word out i) k).val| ≤
        A + 6 * (2 : ℤ)^56 * ((2 : ℤ)^20)^2 + 2 * (2 : ℤ)^20) ∧
      ∀ i : Fin 3, encloses (word (rowPart out 0 1) i) ((2 : ℝ)^48 * ((acc i).re + (term i).re)) ∧
        encloses (word (rowPart out 2 3) i) ((2 : ℝ)^48 * ((acc i).im + (term i).im)) := by
  intro term
  obtain ⟨out, called, range, enclose⟩ := pressure_step_encloses x vWords sinc g hA hx hv hSinc hg
  refine ⟨out, called, ?_, ?_⟩
  · intro i j
    have bound := range i j
    change |(word (word out i) j).val| ≤ A + (6 * (2 : ℤ)^56 * ((2 : ℤ)^20)^2 + 2 * (2 : ℤ)^20) at bound
    linarith
  · have hp (row : Row) (lo hi : Fin 4) (i : Fin 3) :
        word (rowPart row lo hi) i = Array.make 2#usize [word (word row i) lo, word (word row i) hi] := by
      fin_cases i <;> rfl
    intro i
    have h := enclose (fun j => (2 : ℝ)^48 * (acc j).re) (fun j => (2 : ℝ)^48 * (acc j).im)
      (fun j => (2 : ℝ)^48 * (shifted L P v m j).re) (fun j => (2 : ℝ)^48 * (shifted L P v m j).im)
      ((2 : ℝ)^48 * symbol L P (l + m))
      (fun j => by have hj := ar j; rw [hp] at hj; exact hj)
      (fun j => by have hj := ai j; rw [hp] at hj; exact hj) vr vi hs i
    obtain ⟨re, im⟩ := correction_eq_normalized_term g c l m frequency L P v i
    rw [re, im, ← mul_add, ← mul_add] at h
    rw [hp, hp]
    exact h

end Stokes3PressureStepCapture

/-- info: 'Navier.Stokes3PressureStepCapture.correction_eq_normalized_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PressureStepCapture.correction_eq_normalized_term

/-- info: 'Navier.Stokes3PressureStepCapture.normalizedRow_eq_viscous_add_pressure_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PressureStepCapture.normalizedRow_eq_viscous_add_pressure_sum

/-- info: 'Navier.Stokes3PressureStepCapture.pressure_step_encloses_normalized_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PressureStepCapture.pressure_step_encloses_normalized_term
