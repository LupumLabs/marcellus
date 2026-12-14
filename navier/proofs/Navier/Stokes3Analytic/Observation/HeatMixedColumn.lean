import Navier.Stokes3Analytic.Observation.HeatMixedProjectedBounds

/-! Complete complex mixed columns for a finite reference and an arbitrary error. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedColumn

open Bilinear Mild Trace HeatRow Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

abbrev Vector := EuclideanSpace ℂ (Fin 3)

/-- Bilinear contraction, with Hermitian norms on its two arguments. -/
def contract (x y : Vector) : ℂ := ∑ k, x k * y k

theorem contract_comm (x y : Vector) : contract x y = contract y x := by
  simp only [contract, mul_comm]

theorem contract_add_left (x y z : Vector) :
    contract (x + y) z = contract x z + contract y z := by
  simp [contract, add_mul, Finset.sum_add_distrib]

theorem contract_add_right (x y z : Vector) :
    contract x (y + z) = contract x y + contract x z := by
  rw [contract_comm, contract_add_left, contract_comm y, contract_comm z]

theorem contract_smul_left (c : ℂ) (x y : Vector) :
    contract (c • x) y = c * contract x y := by
  simp [contract, mul_assoc, Finset.mul_sum]

theorem contract_smul_right (c : ℂ) (x y : Vector) :
    contract x (c • y) = c * contract x y := by
  rw [contract_comm, contract_smul_left, contract_comm y]

theorem norm_contract (x y : Vector) : ‖contract x y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_contract_le x y

theorem contract_sum_left (J : Finset Mode) (f : Mode → Vector) (z : Vector) :
    contract (∑ m ∈ J, f m) z = ∑ m ∈ J, contract (f m) z := by
  simp only [contract, contract_eq_inner, ← innerSL_apply_apply, map_sum]

theorem contract_sum_right (J : Finset Mode) (f : Mode → Vector) (z : Vector) :
    contract z (∑ m ∈ J, f m) = ∑ m ∈ J, contract z (f m) := by
  rw [contract_comm, contract_sum_left]
  exact Finset.sum_congr rfl fun m _ => contract_comm _ _

theorem contract_kappaC (L : Lengths) (l : Mode) (z : Vector) :
    contract (kappaC L l) z = dot L l z := by
  simp [contract, kappaC, dot]

/-- The Fourier Leray matrix is symmetric for the bilinear contraction. -/
theorem contract_leray_swap (L : Lengths) (l : Mode) (x y : Vector) :
    contract x (leray L l y) = contract (leray L l x) y := by
  by_cases zero : l = 0
  · simp [zero, leray, contract]
  simp only [contract, leray_apply L zero, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [show (∑ k, x k * (dot L l y / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) *
      ((kappa L l k : ℝ) : ℂ))) =
      (dot L l y / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ)) * dot L l x by
        simp only [dot, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  rw [show (∑ k, dot L l x / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) *
      ((kappa L l k : ℝ) : ℂ) * y k) =
      (dot L l x / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ)) * dot L l y by
        simp only [dot, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  ring

/-- Actual projected output row after heat propagation. -/
def dampedRow (L : Lengths) (h : Coeff) (nu lag : ℝ) (l : Mode) : Vector :=
  (heat nu lag L l : ℂ) • leray L l (h l)

/-- A complete-output legality bound, independent of the signed column price. -/
def DerivativeBound (L : Lengths) (h : Coeff) (nu lag A : ℝ) : Prop :=
  ∀ l, ‖dampedRow L h nu lag l‖ * ‖kappa L l‖ ≤ A

theorem derivativeBound_of_multiplier {L : Lengths} {h : Coeff} {nu lag A : ℝ}
    (nonneg : 0 ≤ A) (check : MultiplierBound ⊤ L h 0 nu lag 1 A) :
    DerivativeBound L h nu lag A := by
  intro l
  by_cases zero : l = 0
  · simpa [zero, dampedRow, leray] using nonneg
  simpa [dampedRow, norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _ _ _).le,
    pow_one, weight_zero, mul_comm, mul_left_comm, mul_assoc] using check l (by trivial) zero

/-- One complex reference shift. No norm is taken until the complete sum is formed. -/
def shift (L : Lengths) (h v : Coeff) (nu lag : ℝ) (j m : Mode) : Vector :=
  Complex.I • (dot L (j + m) (v m) • dampedRow L h nu lag (j + m) +
    contract (dampedRow L h nu lag (j + m)) (v m) • kappaC L (j + m))

/-- Both ordered mixed terms, including outputs outside the reference carrier. -/
def column (L : Lengths) (h v : Coeff) (nu lag : ℝ) (J : Finset Mode) (j : Mode) : Vector :=
  leray L j (∑ m ∈ J, shift L h v nu lag j m)

theorem norm_shift_le {L : Lengths} {h v : Coeff} {nu lag A : ℝ}
    (bound : DerivativeBound L h nu lag A) (j m : Mode) :
    ‖shift L h v nu lag j m‖ ≤ (2 * A) * ‖v m‖ := by
  rw [shift, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖dot L (j + m) (v m) • dampedRow L h nu lag (j + m)‖ +
        ‖contract (dampedRow L h nu lag (j + m)) (v m) • kappaC L (j + m)‖ := norm_add_le _ _
    _ ≤ (‖kappa L (j + m)‖ * ‖v m‖) * ‖dampedRow L h nu lag (j + m)‖ +
        (‖dampedRow L h nu lag (j + m)‖ * ‖v m‖) * ‖kappa L (j + m)‖ := by
      simp only [norm_smul, norm_kappaC]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (norm_dot_le _ _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_contract _ _) (norm_nonneg _))
    _ = 2 * (‖dampedRow L h nu lag (j + m)‖ * ‖kappa L (j + m)‖) * ‖v m‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bound (j + m)) (by norm_num)) (norm_nonneg _)

theorem shift_pair_summable {L : Lengths} {h v e : Coeff} {nu lag A : ℝ}
    (finite : InX 0 L e) (bound : DerivativeBound L h nu lag A) (m : Mode) :
    Summable (fun j => contract (shift L h v nu lag j m) (e j)) := by
  refine Summable.of_norm_bounded ((summable_norm finite).mul_left ((2 * A) * ‖v m‖)) fun j => ?_
  exact (norm_contract _ _).trans
    (mul_le_mul_of_nonneg_right (norm_shift_le bound j m) (norm_nonneg _))

/-- The identity at one output retains the bilinear Fourier signs. -/
theorem output_identity {L : Lengths} {h v e : Coeff} {J : Finset Mode} {nu lag : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (support : OnCarrier J v) (l : Mode) :
    contract (h l) (S nu lag L (B L v e + B L e v) l) =
      ∑ m ∈ J, contract (shift L h v nu lag (l - m) m) (e (l - m)) := by
  rw [S, HeatMixedProjected.mixed_eq_projected_sum support,
    contract_smul_right, contract_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  change (heat nu lag L l : ℂ) * contract (h l)
    (leray L l (term L v e l (l - m) + term L e v l m)) = _
  rw [contract_leray_swap, term, term, dot_output_frequency sv,
    dot_output_frequency se, sub_sub_cancel]
  simp only [shift, sub_add_cancel, dampedRow, contract_add_right, contract_smul_right,
    contract_smul_left, contract_add_left, contract_kappaC]
  ring

theorem column_contract {L : Lengths} {h v e : Coeff} {J : Finset Mode} {nu lag : ℝ}
    (se : Solenoidal L e) (mean : MeanZero e) (j : Mode) :
    contract (column L h v nu lag J j) (e j) =
      ∑ m ∈ J, contract (shift L h v nu lag j m) (e j) := by
  by_cases zero : j = 0
  · simp [zero, column, show e 0 = 0 from mean, contract]
  rw [column, show contract (leray L j (∑ m ∈ J, shift L h v nu lag j m)) (e j) =
      contract (∑ m ∈ J, shift L h v nu lag j m) (e j) from
        contract_leray L zero _ (se j)]
  exact contract_sum_left J _ _

/-- Absolute summability comes from the complete-output multiplier, not the desired price. -/
theorem mixed_pairing_eq {L : Lengths} {h v e : Coeff} {J : Finset Mode} {nu lag A : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (mean : MeanZero e)
    (support : OnCarrier J v) (finite : InX 0 L e)
    (bound : DerivativeBound L h nu lag A) :
    pairing h (S nu lag L (B L v e + B L e v)) =
      pairing (column L h v nu lag J) e := by
  classical
  have fibers (m : Mode) : Summable (fun j => contract (shift L h v nu lag j m) (e j)) :=
    shift_pair_summable finite bound m
  have shifted (m : Mode) : Summable (fun l => contract (shift L h v nu lag (l - m) m) (e (l - m))) :=
    (Equiv.subRight m).summable_iff.mpr (fibers m)
  change (∑' l, contract (h l) (S nu lag L (B L v e + B L e v) l)) =
    ∑' j, contract (column L h v nu lag J j) (e j)
  simp only [output_identity sv se support, column_contract se mean]
  rw [Summable.tsum_finsetSum (fun m _ => shifted m),
    Summable.tsum_finsetSum (fun m _ => fibers m)]
  exact Finset.sum_congr rfl fun m _ =>
    (Equiv.subRight m).tsum_eq (fun j => contract (shift L h v nu lag j m) (e j))

theorem mixed_pair_summable {L : Lengths} {h v e : Coeff} {J : Finset Mode} {nu lag A : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (support : OnCarrier J v)
    (finite : InX 0 L e) (bound : DerivativeBound L h nu lag A) :
    Summable (fun l => contract (h l) (S nu lag L (B L v e + B L e v) l)) := by
  classical
  simp only [output_identity sv se support]
  exact (hasSum_sum fun m (_ : m ∈ J) =>
    ((Equiv.subRight m).summable_iff.mpr (shift_pair_summable finite bound m)).hasSum).summable

/-- The complete column controls the signed pairing for every supported input. -/
theorem norm_mixed_pairing_le {Λ : AddSubgroup Mode} {L : Lengths} {h v e : Coeff}
    {J : Finset Mode} {nu lag A M : ℝ} (sv : Solenoidal L v) (se : Solenoidal L e)
    (mean : MeanZero e) (supported : Lattice.Supported Λ e) (support : OnCarrier J v)
    (finite : InX 0 L e) (bound : DerivativeBound L h nu lag A)
    (price : ∀ j ∈ Λ, j ≠ 0 → ‖column L h v nu lag J j‖ ≤ M) :
    ‖pairing h (S nu lag L (B L v e + B L e v))‖ ≤ M * normRho 0 L e := by
  classical
  rw [mixed_pairing_eq sv se mean support finite bound, normRho, ← tsum_mul_left]
  refine tsum_of_norm_bounded (finite.mul_left M).hasSum fun j => ?_
  by_cases inside : j ∈ Λ
  · by_cases zero : j = 0
    · simp [zero, show e 0 = 0 from mean]
    · simpa only [weight_zero, one_mul, contract] using
        (norm_contract (column L h v nu lag J j) (e j)).trans
          (mul_le_mul_of_nonneg_right (price j inside zero) (norm_nonneg _))
  · simp [supported j inside]

end
end Navier.Stokes3Analytic.Observation.HeatMixedColumn

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumn.derivativeBound_of_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumn.derivativeBound_of_multiplier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumn.mixed_pairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumn.mixed_pairing_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumn.norm_mixed_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumn.norm_mixed_pairing_le
