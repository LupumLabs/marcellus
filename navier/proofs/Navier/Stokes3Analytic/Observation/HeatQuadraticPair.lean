import Navier.Stokes3Analytic.Observation.HeatMixedColumn

/-! Ordered pairs give the diagonal source half of the mixed multiplier price. -/

namespace Navier.Stokes3Analytic.Observation.HeatQuadraticPair

open Bilinear Mild Trace HeatRow HeatMixedColumn HeatMixedProjected

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

/-- The ordered input involution includes zero inputs and zero outputs. -/
def reflection (l : Mode) : Mode ≃ Mode where
  toFun m := l - m
  invFun m := l - m
  left_inv m := by simp
  right_inv m := by simp

theorem paired_output {L : Lengths} {a b : Coeff}
    (sa : Solenoidal L a) (sb : Solenoidal L b)
    (fa : InX 0 L a) (fb : InX 0 L b) (l : Mode) :
    ‖(B L a b + B L b a) l‖ ≤
      ‖kappa L l‖ * ∑' m, ‖a (l - m)‖ * ‖b m‖ := by
  have plain : Summable (fun m => ‖a (l - m)‖ * ‖b m‖) := by
    simpa only [weight_zero, one_mul] using (convolution fa fb).1.prod_factor l
  have reverse : Summable (fun m => ‖b (l - m)‖ * ‖a m‖) := by
    simpa only [weight_zero, one_mul] using (convolution fb fa).1.prod_factor l
  have first := (norm_B_le_output sa b l plain).1.of_norm
  have second := (norm_B_le_output sb a l reverse).1.of_norm
  have shifted : Summable (fun m => term L b a l (l - m)) :=
    (reflection l).summable_iff.mpr second
  have identity : (B L a b + B L b a) l =
      ∑' m, leray L l (term L a b l m + term L b a l (l - m)) := by
    rw [Pi.add_apply, B, B, ← leray_add, convolve, convolve,
      ← (reflection l).tsum_eq (fun m => term L b a l m),
      reflection, Equiv.coe_fn_mk, ← first.tsum_add shifted, leray_tsum L l (first.add shifted)]
  have term_bound (m : Mode) :
      ‖leray L l (term L a b l m + term L b a l (l - m))‖ ≤
        ‖kappa L l‖ * (‖a (l - m)‖ * ‖b m‖) := by
    have paired := norm_leray_mixed_terms_le sb sa l m
    simpa only [add_comm, mul_assoc, mul_comm, mul_left_comm] using paired
  have finite := (plain.mul_left ‖kappa L l‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) term_bound
  rw [identity]
  exact (norm_tsum_le_tsum_norm finite).trans
    ((finite.tsum_le_tsum term_bound (plain.mul_left _)).trans_eq tsum_mul_left)

/-- A complete output multiplier charges both ordered mixed terms only once. -/
theorem paired_multiplier {L : Lengths} {a b : Coeff} {c : Mode → ℝ} {K : ℝ}
    (sa : Solenoidal L a) (sb : Solenoidal L b)
    (fa : InX 0 L a) (fb : InX 0 L b)
    (nonneg : ∀ l, 0 ≤ c l) (bound : ∀ l, c l * ‖kappa L l‖ ≤ K) :
    Summable (fun l => c l * ‖(B L a b + B L b a) l‖) ∧
      (∑' l, c l * ‖(B L a b + B L b a) l‖) ≤
        K * (normRho 0 L a * normRho 0 L b) := by
  have conv := convolution fa fb
  have finite : Summable (fun p : Mode × Mode => ‖a (p.1 - p.2)‖ * ‖b p.2‖) := by
    simpa only [weight_zero, one_mul] using conv.1
  have total : (∑' p : Mode × Mode, ‖a (p.1 - p.2)‖ * ‖b p.2‖) =
      normRho 0 L a * normRho 0 L b := by
    simpa only [weight_zero, one_mul] using conv.2
  have point (l : Mode) : c l * ‖(B L a b + B L b a) l‖ ≤
      K * ∑' m, ‖a (l - m)‖ * ‖b m‖ := by
    calc
      _ ≤ c l * (‖kappa L l‖ * ∑' m, ‖a (l - m)‖ * ‖b m‖) :=
        mul_le_mul_of_nonneg_left (paired_output sa sb fa fb l) (nonneg l)
      _ = (c l * ‖kappa L l‖) * ∑' m, ‖a (l - m)‖ * ‖b m‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound l)
        (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have majorant := finite.prod.mul_left K
  have member := majorant.of_nonneg_of_le
    (fun l => mul_nonneg (nonneg l) (norm_nonneg _)) point
  refine ⟨member, ?_⟩
  calc
    _ ≤ ∑' l, K * ∑' m, ‖a (l - m)‖ * ‖b m‖ := member.tsum_le_tsum point majorant
    _ = _ := by rw [tsum_mul_left, ← finite.tsum_prod, total]

/-- The factor one half belongs to the actual diagonal bilinear source. -/
theorem quadratic_multiplier {L : Lengths} {e : Coeff} {c : Mode → ℝ} {K : ℝ}
    (se : Solenoidal L e) (fe : InX 0 L e)
    (nonneg : ∀ l, 0 ≤ c l) (bound : ∀ l, c l * ‖kappa L l‖ ≤ K) :
    Summable (fun l => c l * ‖B L e e l‖) ∧
      (∑' l, c l * ‖B L e e l‖) ≤ K * normRho 0 L e ^ 2 / 2 := by
  have pair := paired_multiplier se se fe fe nonneg bound
  have twice (l : Mode) : c l * ‖(B L e e + B L e e) l‖ =
      2 * (c l * ‖B L e e l‖) := by
    rw [Pi.add_apply, ← two_smul ℝ, norm_smul]
    norm_num
    ring
  have finite : Summable (fun l => c l * ‖B L e e l‖) := by
    have scaled := pair.1.mul_left (1 / 2 : ℝ)
    simpa only [twice, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using scaled
  refine ⟨finite, ?_⟩
  have estimate := pair.2
  simp only [twice, tsum_mul_left] at estimate
  nlinarith only [estimate]

/-- A nonnegative output weight respects addition without exchanging infinite sums. -/
theorem weighted_add {c : Mode → ℝ} {x y : Coeff}
    (nonneg : ∀ l, 0 ≤ c l)
    (fx : Summable (fun l => c l * ‖x l‖))
    (fy : Summable (fun l => c l * ‖y l‖)) :
    Summable (fun l => c l * ‖(x + y) l‖) ∧
      (∑' l, c l * ‖(x + y) l‖) ≤
        (∑' l, c l * ‖x l‖) + ∑' l, c l * ‖y l‖ := by
  have point (l : Mode) : c l * ‖(x + y) l‖ ≤ c l * ‖x l‖ + c l * ‖y l‖ := by
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (nonneg l)
  have finite := (fx.add fy).of_nonneg_of_le
    (fun l => mul_nonneg (nonneg l) (norm_nonneg _)) point
  exact ⟨finite, (finite.tsum_le_tsum point (fx.add fy)).trans_eq (fx.tsum_add fy)⟩

/-- The same complete multiplier prices the full nonlinear error source. -/
theorem nonlinear_multiplier {L : Lengths} {v e : Coeff} {c : Mode → ℝ} {K V r : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (fv : InX 0 L v) (fe : InX 0 L e)
    (nonneg : ∀ l, 0 ≤ c l) (knonneg : 0 ≤ K)
    (bound : ∀ l, c l * ‖kappa L l‖ ≤ K)
    (velocity : normRho 0 L v ≤ V) (radius : normRho 0 L e ≤ r) :
    Summable (fun l => c l * ‖(-(B L e e + B L e v + B L v e)) l‖) ∧
      (∑' l, c l * ‖(-(B L e e + B L e v + B L v e)) l‖) ≤
        K * (V * r + r ^ 2 / 2) := by
  obtain ⟨fq, bq⟩ := quadratic_multiplier se fe nonneg bound
  obtain ⟨fm, bm⟩ := paired_multiplier se sv fe fv nonneg bound
  obtain ⟨fs, bs⟩ := weighted_add nonneg fq fm
  have identity : -(B L e e + B L e v + B L v e) =
      -(B L e e + (B L e v + B L v e)) := by abel
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L e) radius 2
  have product : normRho 0 L e * normRho 0 L v ≤ r * V :=
    mul_le_mul radius velocity (normRho_nonneg 0 L v)
      ((normRho_nonneg 0 L e).trans radius)
  rw [identity]
  simp only [Pi.neg_apply, norm_neg]
  refine ⟨fs, bs.trans ?_⟩
  have quadratic := bq.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left square knonneg) (by norm_num))
  have mixed := bm.trans (mul_le_mul_of_nonneg_left product knonneg)
  nlinarith only [quadratic, mixed]

/-- The all-output frozen-row bound keeps the terminal pressure charge separate. -/
theorem quadratic_rowMass_half {L : Lengths} {h e : Coeff} {nu lag K r : ℝ}
    (se : Solenoidal L e) (fe : InX 0 L e) (knonneg : 0 ≤ K)
    (check : MultiplierBound ⊤ L h 0 nu lag 1 K) (radius : normRho 0 L e ≤ r) :
    Summable (fun l => rowWeight ⊤ L h l * ‖S nu lag L (B L e e) l‖) ∧
      rowMass ⊤ L h (S nu lag L (B L e e)) ≤ K * r ^ 2 / 2 := by
  let c l := ‖dampedRow L h nu lag l‖
  have pair := quadratic_multiplier (c := c) se fe (fun _ => norm_nonneg _)
    (derivativeBound_of_multiplier knonneg check)
  have term (l : Mode) : c l * ‖B L e e l‖ =
      rowWeight ⊤ L h l * ‖S nu lag L (B L e e) l‖ := by
    simp [c, dampedRow, rowWeight, norm_S, norm_smul,
      Real.norm_of_nonneg (heat_pos _ _ _ _).le, mul_assoc, mul_left_comm, mul_comm]
  refine ⟨by simpa only [term] using pair.1, ?_⟩
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L e) radius 2
  exact (show rowMass ⊤ L h (S nu lag L (B L e e)) ≤
    K * normRho 0 L e ^ 2 / 2 by simpa only [term, rowMass] using pair.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left square knonneg) (by norm_num))

end
end Navier.Stokes3Analytic.Observation.HeatQuadraticPair

/-- info: 'Navier.Stokes3Analytic.Observation.HeatQuadraticPair.paired_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatQuadraticPair.paired_multiplier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatQuadraticPair.quadratic_rowMass_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatQuadraticPair.quadratic_rowMass_half

/-- info: 'Navier.Stokes3Analytic.Observation.HeatQuadraticPair.nonlinear_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatQuadraticPair.nonlinear_multiplier
