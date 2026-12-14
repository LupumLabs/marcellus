import Navier.Stokes3Analytic.Observation.HeatSignedCollar
import Navier.Stokes3Analytic.Observation.HeatMixedProjectedBounds
import Navier.Stokes3Analytic.Observation.HeatIntegralAE

/-! Whole-lattice row allowances for the signed collar remainder. The source
majorant is integrable and is checked a.e.; no finite zero-lag price is assumed. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollar

open Set Filter MeasureTheory Bilinear Mild Local Trace HeatIntegral HeatTerminal HeatRow
open Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

private theorem row_heat_le {Λ : AddSubgroup Mode} {L : Lengths} {row : Coeff}
    {nu lag K : ℝ} {p : ℕ} (nonneg : 0 ≤ K)
    (check : MultiplierBound Λ L row 0 nu lag p K) (l : Mode) :
    rowWeight Λ L row l * ‖kappa L l‖ ^ p * heat nu lag L l ≤ K := by
  classical
  by_cases member : l ∈ Λ
  · by_cases zero : l = 0
    · simpa [rowWeight, zero, leray] using nonneg
    · simpa only [rowWeight, Set.indicator_of_mem member, weight_zero, mul_one]
        using check l member zero
  · simpa [rowWeight, member] using nonneg

/-- A complete damped row prices the inherited error without assuming its support finite. -/
theorem incoming_rowMass_le {Λ : AddSubgroup Mode} {L : Lengths} {row e : Coeff}
    {nu lag K r : ℝ} (finite : InX 0 L e) (nonneg : 0 ≤ K)
    (check : MultiplierBound Λ L row 0 nu lag 0 K) (radius : normRho 0 L e ≤ r) :
    Summable (fun l => rowWeight Λ L row l * ‖S nu lag L e l‖) ∧
      rowMass Λ L row (S nu lag L e) ≤ K * r := by
  have point (l : Mode) : rowWeight Λ L row l * ‖S nu lag L e l‖ ≤ K * ‖e l‖ := by
    rw [norm_S, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using row_heat_le nonneg check l) (norm_nonneg _)
  have plain : Summable (fun l => ‖e l‖) := by simpa only [InX, weight_zero, one_mul] using finite
  have bound := plain.mul_left K
  have member := bound.of_nonneg_of_le
    (fun l => mul_nonneg (rowWeight_nonneg Λ L row l) (norm_nonneg _)) point
  refine ⟨member, ?_⟩
  calc
    _ ≤ ∑' l, K * ‖e l‖ := Summable.tsum_le_tsum point member bound
    _ = K * normRho 0 L e := by simp only [normRho, weight_zero, one_mul, tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left radius nonneg

/-- Conservative all-input quadratic evolution price. The existing pressure
half-factor is unrelated and is not used here. -/
theorem quadratic_rowMass_le {Λ : AddSubgroup Mode} {L : Lengths} {row e : Coeff}
    {nu lag K r : ℝ} (solenoidal : Solenoidal L e) (finite : InX 0 L e)
    (nonneg : 0 ≤ K) (check : MultiplierBound Λ L row 0 nu lag 1 K)
    (radius : normRho 0 L e ≤ r) :
    Summable (fun l => rowWeight Λ L row l * ‖S nu lag L (B L e e) l‖) ∧
      rowMass Λ L row (S nu lag L (B L e e)) ≤ K * r ^ 2 := by
  let c l := rowWeight Λ L row l * heat nu lag L l
  have c0 (l : Mode) : 0 ≤ c l :=
    mul_nonneg (rowWeight_nonneg Λ L row l) (heat_pos _ _ _ _).le
  have c1 (l : Mode) : c l * ‖kappa L l‖ ≤ K := by
    simpa only [c, pow_one, mul_right_comm] using row_heat_le nonneg check l
  obtain ⟨_, member, bound⟩ := multiplier_bound le_rfl solenoidal finite finite c0 c1
  have identify (l : Mode) : weight 0 L l * (c l * ‖B L e e l‖) =
      rowWeight Λ L row l * ‖S nu lag L (B L e e) l‖ := by
    rw [weight_zero, one_mul, norm_S]
    dsimp only [c]
    ring
  simp only [identify] at member bound
  refine ⟨member, bound.trans ?_⟩
  have squared : normRho 0 L e * normRho 0 L e ≤ r * r :=
    mul_le_mul radius radius (normRho_nonneg 0 L e) ((normRho_nonneg 0 L e).trans radius)
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_two] using squared) nonneg

/-- Both mixed orders use the same input-column bound; every quadratic
output remains covered by the complete derivative multiplier. -/
theorem nonlinear_rowMass_le {Λ : AddSubgroup Mode} {L : Lengths} {row v e : Coeff}
    {nu lag C K r : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (sv : Solenoidal L v) (se : Solenoidal L e) (finite : InX 0 L e)
    (mean : MeanZero e) (supported : Lattice.Supported Λ e)
    (amplitude : ∀ m ∈ J, ‖v m‖ ≤ amp m) (support : OnCarrier J v)
    (cnonneg : 0 ≤ C) (knonneg : 0 ≤ K)
    (mixed : ∀ j ∈ Λ, j ≠ 0 →
      HeatMixedProjected.projectedCoeff Λ L row 0 nu lag amp J j ≤ C)
    (quadratic : MultiplierBound Λ L row 0 nu lag 1 K)
    (radius : normRho 0 L e ≤ r) :
    let z := S nu lag L (-(B L e e + B L e v + B L v e))
    Summable (fun l => rowWeight Λ L row l * ‖z l‖) ∧
      rowMass Λ L row z ≤ C * r + K * r ^ 2 := by
  obtain ⟨fq, bq⟩ := quadratic_rowMass_le se finite knonneg quadratic radius
  obtain ⟨fm, bm⟩ := HeatMixedProjected.selected_projected_rowMass sv se supported mean finite
    amplitude support mixed
  have fm' : Summable (fun l => rowWeight Λ L row l *
      ‖S nu lag L (B L e v + B L v e) l‖) := by
    simpa only [add_comm (B L e v) (B L v e)] using fm
  have bm' : rowMass Λ L row (S nu lag L (B L e v + B L v e)) ≤ C * r := by
    simpa only [add_comm (B L e v) (B L v e)] using
      bm.trans (mul_le_mul_of_nonneg_left radius cnonneg)
  obtain ⟨fsum, bsum⟩ := rowMass_add fq fm'
  have identify (l : Mode) :
      ‖S nu lag L (-(B L e e + B L e v + B L v e)) l‖ =
        ‖(S nu lag L (B L e e) + S nu lag L (B L e v + B L v e)) l‖ := by
    simp only [S, Pi.neg_apply, Pi.add_apply, smul_neg, smul_add, norm_neg, add_assoc]
  simp only [identify, rowMass] at fsum bsum ⊢
  exact ⟨fsum, bsum.trans ((add_le_add bq bm').trans_eq (add_comm _ _))⟩

/-- Suppliers for one original time cell. The checks are a.e., including
all input columns and the complete output lattice. -/
structure RowCell {L : Lengths} (Λ : AddSubgroup Mode) (row : Coeff) (nu T b c : ℝ)
    (u : ℝ → Coeff) (v : FinitePiece L) where
  radius : ℝ → ℝ
  mixedPrice : ℝ → ℝ
  derivativePrice : ℝ → ℝ
  amplitude : ℝ → Mode → ℝ
  radius_bound : ∀ᵐ t ∂volume.restrict (Icc b c), normRho 0 L (u t - v.value t) ≤ radius t
  mean : ∀ᵐ t ∂volume.restrict (Icc b c), MeanZero (u t - v.value t)
  supported : ∀ᵐ t ∂volume.restrict (Icc b c), Lattice.Supported Λ (u t - v.value t)
  amplitudes : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ m ∈ v.carrier, ‖v.value t m‖ ≤ amplitude t m
  mixed_nonneg : ∀ᵐ t ∂volume.restrict (Icc b c), 0 ≤ mixedPrice t
  derivative_nonneg : ∀ᵐ t ∂volume.restrict (Icc b c), 0 ≤ derivativePrice t
  mixed : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 →
    HeatMixedProjected.projectedCoeff Λ L row 0 nu (T - t) (amplitude t) v.carrier j ≤ mixedPrice t
  derivative : ∀ᵐ t ∂volume.restrict (Icc b c),
    MultiplierBound Λ L row 0 nu (T - t) 1 (derivativePrice t)
  integrable : IntervalIntegrable
    (fun t => mixedPrice t * radius t + derivativePrice t * radius t ^ 2) volume b c

def RowCell.majorant {L : Lengths} {Λ : AddSubgroup Mode} {row : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : RowCell Λ row nu T b c u v) (t : ℝ) : ℝ :=
  cell.mixedPrice t * cell.radius t + cell.derivativePrice t * cell.radius t ^ 2

theorem RowCell.control {L : Lengths} {Λ : AddSubgroup Mode} {row : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : RowCell Λ row nu T b c u v)
    (start : 0 ≤ b) (order : b ≤ c) (finish : c ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) :
    let z := heatIntegral nu L T b c (HeatReference.nonlinear L u v.value)
    Summable (fun l => rowWeight Λ L row l * ‖z l‖) ∧
      rowMass Λ L row z ≤ ∫ t in b..c, cell.majorant t := by
  have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
  refine weighted_integral_le_ae order (rowWeight_nonneg Λ L row)
    (integrableOn_of_continuous order
      (fun l => (v.continuousOn_nonlinear path solenoidal l).mono inside)) cell.integrable ?_
  filter_upwards [cell.radius_bound, cell.mean, cell.supported, cell.amplitudes,
    cell.mixed_nonneg, cell.derivative_nonneg, cell.mixed, cell.derivative,
    ae_restrict_mem measurableSet_Icc] with t hr hm hs ha hc hk hmc hqc ht
  exact nonlinear_rowMass_le (v.solenoidal t)
    (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t))
    ((path.inX (inside ht)).sub (inX (v.finite t) 0 L)) hm hs ha (v.finite t)
    hc hk hmc hqc hr

/-- The allowance prices only the unknown remainder. The signed known
correction is retained in the left-hand side. -/
theorem remainder_rowMass_le {nu a s T K r : ℝ} {L : Lengths} {U : Coeff}
    {Λ : AddSubgroup Mode} {row : Coeff} (left right : FinitePiece L) {u : ℝ → Coeff}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (incoming : normRho 0 L (u a - left.value a) ≤ r) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound Λ L row 0 nu (T - a) 0 K)
    (cell0 : RowCell Λ row nu T a s u left) (cell1 : RowCell Λ row nu T s T u right) :
    let w := u T - right.value T - correction nu U a s T left right
    Summable (fun l => rowWeight Λ L row l * ‖w l‖) ∧
      rowMass Λ L row w ≤ K * r + (∫ t in a..s, cell0.majorant t) +
        ∫ t in s..T, cell1.majorant t := by
  have aT : a ∈ Icc 0 T := ⟨start, first.trans second⟩
  obtain ⟨fi, bi⟩ := incoming_rowMass_le
    ((path.inX aT).sub (inX (left.finite a) 0 L)) knonneg incoming_price incoming
  obtain ⟨f0, b0⟩ := cell0.control start first second path solenoidal
  obtain ⟨f1, b1⟩ := cell1.control (start.trans first) second le_rfl path solenoidal
  obtain ⟨fleft, bleft⟩ := rowMass_add fi f0
  obtain ⟨finite, bound⟩ := rowMass_add fleft f1
  dsimp only
  rw [two_piece_error_eq left right start first second path solenoidal evolution]
  exact ⟨finite, bound.trans (add_le_add (bleft.trans (add_le_add bi b0)) b1)⟩

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollar
