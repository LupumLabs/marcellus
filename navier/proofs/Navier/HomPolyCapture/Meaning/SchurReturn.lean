import Navier.HomPolyCapture.StreamingAndGateRefinement
import Navier.QuadraticShearReturn
import Navier.SourceAwareSchurReturnHypotheses

/-!
# Meaning of captured shifted products for Fourier Schur returns

The general correction shares the strong response cap and one grid. Only the comparison
against the remaining defect budget is strict. Operator estimates and the
linear part of the energy inequality must be bound to the decoded values.
The quadratic shear model uses one independent non-strict comparison.
-/

namespace Navier.HomPolyCapture.Meaning.SchurReturn

open Aeneas Aeneas.Std NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)
open Navier.HomPolyCapture.StreamingAndGateRefinement (check_u512_product_lt_shifted_sound)
open Navier.SourceAwareSchurReturnHypotheses

set_option autoImplicit false

abbrev Word := Array U64 4#usize

/-- Operands at the existing capture boundary. No serialized record is assumed. -/
structure Budget where
  grid : Word
  weakResponse : Word
  strongResponse : Word
  linearMargin : Word
  energyShift : U32
  dual : Word
  allowance : Word

namespace Budget

variable (p : Budget)

def Accepted : Prop :=
  hom_poly.kernel.check_u512_product_lt_shifted p.weakResponse p.weakResponse p.energyShift
    p.strongResponse p.linearMargin 0#u32 false = Result.ok hom_poly.kernel.HomStatus.Ok ∧
  hom_poly.kernel.check_u512_product_lt_shifted p.dual p.strongResponse 0#u32
    p.allowance p.grid 0#u32 true = Result.ok hom_poly.kernel.HomStatus.Ok

noncomputable def value (word : Word) : ℝ := (mag4Val word : ℝ) / mag4Val p.grid

theorem value_nonneg (word : Word) : 0 ≤ p.value word := by
  unfold value
  positivity

/-- The strict product also excludes a zero denominator. -/
theorem accepted_real (h : p.Accepted) :
    0 < mag4Val p.grid ∧
    (2 : ℝ) ^ p.energyShift.val * p.value p.weakResponse ^ 2 ≤
      p.value p.strongResponse * p.value p.linearMargin ∧
    p.value p.dual * p.value p.strongResponse < p.value p.allowance := by
  have hq := check_u512_product_lt_shifted_sound _ _ _ _ _ _ false h.1
  have hr := check_u512_product_lt_shifted_sound _ _ _ _ _ _ true h.2
  have hz : (0#u32).val = 0 := rfl
  simp only [Bool.false_eq_true, if_false, if_true, hz, pow_zero, mul_one] at hq hr
  have hg : 0 < mag4Val p.grid := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hr
  have hg' : (0 : ℝ) < mag4Val p.grid := by exact_mod_cast hg
  refine ⟨hg, ?_, ?_⟩
  · unfold value
    rw [div_pow, ← mul_div_assoc, div_mul_div_comm, sq (mag4Val p.grid : ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq, mul_comm]
    exact_mod_cast hq
  · unfold value
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hg']
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hr) hg'

/-- The decoded comparison budget controls the actual Schur defect in the strong metric. -/
theorem schur_defect_lt {W T S : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (H : Tail W T) (P : Trial S T S) (A D : S →L[ℝ] S) (B : T →L[ℝ] S)
    (C : S →L[ℝ] T) (target : ℝ) (h : p.Accepted)
    (henergy : ∀ x, H.ν * ‖x‖ ^ 2 ≤ ‖H.strong x‖ * ‖x‖ +
      (2 : ℝ) ^ p.energyShift.val * ‖H.lower x‖ ^ 2)
    (hweak : ‖H.weak.symm.toContinuousLinearMap‖ * ‖H.lower.comp (P.primal H.strong C)‖ ≤
      p.value p.weakResponse)
    (hlinear : ‖P.primal H.strong C‖ + p.value p.linearMargin ≤ H.ν * p.value p.strongResponse)
    (hdual : ‖P.dual H.strong (A.comp B)‖ ≤ p.value p.dual)
    (hfinite : ‖ContinuousLinearMap.id ℝ S - A.comp D +
      P.corrected H.strong (A.comp B) C‖ + p.value p.allowance ≤ target) :
    ‖ContinuousLinearMap.id ℝ S -
      A.comp (D - B.comp (H.strong.symm.toContinuousLinearMap.comp C))‖ < target := by
  obtain ⟨_, hq, hr⟩ := p.accepted_real h
  exact schur_defect H P A D B C (by positivity) henergy hweak
    (p.value_nonneg _) (p.value_nonneg _) hlinear hq hdual hr hfinite

end Budget

/-- Amplification and tolerance use the same units. The positive frequency
comes from the requested channel, independent of any trial coefficients. -/
theorem shear_model_error (frequency gain tolerance : Word)
    (hn : 0 < mag4Val frequency)
    (h : hom_poly.kernel.check_u512_product_lt_shifted gain
      (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) 0#u32
      frequency tolerance 1#u32 false = Result.ok hom_poly.kernel.HomStatus.Ok) :
    let n : ℝ := mag4Val frequency
    (mag4Val gain : ℝ) *
      |QuadraticShearReturn.schur n (Nat.cast_pos.mpr hn) - (n + 1 / (2 * n))| ≤
      mag4Val tolerance := by
  intro n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hp := check_u512_product_lt_shifted_sound _ _ _ _ _ _ false h
  have hone : mag4Val (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) = 1 := rfl
  simp only [Bool.false_eq_true, if_false, hone, show (0#u32).val = 0 from rfl,
    show (1#u32).val = 1 from rfl, pow_zero, pow_one, mul_one] at hp
  have hreal : (mag4Val gain : ℝ) ≤ n * mag4Val tolerance * 2 := by
    unfold n
    exact_mod_cast hp
  apply (mul_le_mul_of_nonneg_left (QuadraticShearReturn.schur_radius hn')
    (Nat.cast_nonneg (mag4Val gain))).trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hreal]

end Navier.HomPolyCapture.Meaning.SchurReturn

/-- info: 'Navier.HomPolyCapture.Meaning.SchurReturn.Budget.schur_defect_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.SchurReturn.Budget.schur_defect_lt

/-- info: 'Navier.HomPolyCapture.Meaning.SchurReturn.shear_model_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.SchurReturn.shear_model_error
