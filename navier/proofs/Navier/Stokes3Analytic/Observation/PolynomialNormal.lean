import Navier.Stokes3Analytic.Error
import Navier.Stokes3Analytic.Observation.PolynomialBarrier
import Navier.Stokes3Analytic.Observation.UnweightedNormal

/-! A polynomial residual majorant and an unweighted terminal normal traction bound. -/

namespace Navier.Stokes3Analytic.Observation.PolynomialNormal

open Set Filter Topology MeasureTheory Bilinear Mild Continuation Pressure Trace
  PolynomialBarrier UnweightedNormal
open scoped ENNReal

/-- The same polynomial envelope controls the whole error trajectory and supplies an upper
radius for the oriented true normal traction on the terminal patch. `V` controls the reference
path in the comparison rate, and `M` bounds its terminal unweighted norm for the pressure. -/
theorem physical_traction_le_of_slope {nu D V T b M r : ℝ} {L : Lengths} {S : Finset ℕ}
    {δ : ℕ → ℝ} {u v : ℝ → Coeff} {f : Scalar} (P : Patch) (viscous : 0 < nu)
    (damping : 0 ≤ D) (velocity : 0 ≤ V) (time : 0 ≤ T) (initial : u 0 = v 0)
    (continuous : ContinuousOn (fun t => normRho 0 L (u t - v t)) (Icc 0 T))
    (slope_bound : ∀ t ∈ Ico 0 T, ∀ a,
      polynomial nu D V (residual S δ t) (normRho 0 L (u t - v t)) < a →
      ∃ᶠ z in 𝓝[>] t, slope (fun x => normRho 0 L (u x - v x)) t z < a)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - rate nu D V b * T / ((q : ℝ) + 2))
    (check : envelope (rate nu D V b) S δ T < b) (radius : envelope (rate nu D V b) S δ T ≤ r)
    (fu : InX 0 L (u T)) (fv : InX 0 L (v T)) (hu : InH 0 L (u T)) (hv : InH 0 L (v T))
    (su : Solenoidal L (u T)) (sv : Solenoidal L (v T)) (forcing : InS 0 L f)
    (size : normRho 0 L (v T) ≤ M) :
    (∀ t ∈ Icc 0 T, normRho 0 L (u t - v t) ≤ envelope (rate nu D V b) S δ t ∧
      normRho 0 L (u t - v t) < b) ∧
    ‖(Physical.physicalTrue nu L P (u T) (pressure L (u T) (u T) + f) -
      Physical.physicalTrue nu L P (v T) (pressure L (v T) (v T) + f)) P.axis‖ ≤
      (viscousConstant nu P + 2 * P.area * M) * r + P.area * r ^ 2 := by
  have error := le_envelope_of_polynomial viscous damping velocity time nonneg denominators check
    continuous (by simp [initial, normRho]) (fun t _ => normRho_nonneg 0 L (u t - v t)) slope_bound
  exact ⟨error, physical_traction_le P viscous.le fu fv hu hv su sv forcing size
    ((error T ⟨time, le_rfl⟩).1.trans radius)⟩

/-- Matched mild solution and reference with a polynomial bound on the defect. The same force
`g` enters both evolutions, and the terminal scalar `f` is common to both pressures. -/
theorem physical_traction_le_of_mild {nu D V T b M r : ℝ} {L : Lengths} {S : Finset ℕ}
    {δ : ℕ → ℝ} {u₀ : Coeff} {g u v d : ℝ → Coeff} {f : Scalar} (P : Patch)
    (viscous : 0 < nu) (time : 0 ≤ T) (initial : u 0 = v 0)
    (pu : PathIn 0 L T u) (pv : PathIn 0 L T v)
    (su : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) (sv : ∀ t ∈ Icc 0 T, Solenoidal L (v t))
    (cg : ∀ l, ContinuousOn (fun t => g t l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = Local.mild nu L u₀ g u t)
    (cd : ∀ l, ContinuousOn (fun t => d t l) (Icc 0 T)) (fd : ∀ t ∈ Icc 0 T, InX 0 L (d t))
    (reference : Error.Duhamel nu L 0 T v (fun t => g t - B L (v t) (v t) + d t))
    (velocity : ∀ t ∈ Icc 0 T, normRho 0 L (v t) ≤ V) (hv : ∀ t ∈ Icc 0 T, InH 0 L (v t))
    (damping : ∀ t ∈ Icc 0 T, H 0 L (v t) ≤ D)
    (residual_bound : ∀ t ∈ Icc 0 T, normRho 0 L (d t) ≤ residual S δ t)
    (finite_u : ∫⁻ t in Ioc 0 T, Dissipation.dissipation 0 L (u t) ≠ ∞)
    (finite_v : ∫⁻ t in Ioc 0 T, Dissipation.dissipation 0 L (v t) ≠ ∞)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - rate nu D V b * T / ((q : ℝ) + 2))
    (check : envelope (rate nu D V b) S δ T < b) (radius : envelope (rate nu D V b) S δ T ≤ r)
    (hu : InH 0 L (u T)) (forcing : InS 0 L f) (size : normRho 0 L (v T) ≤ M) :
    (∀ t ∈ Icc 0 T, normRho 0 L (u t - v t) ≤ envelope (rate nu D V b) S δ t ∧
      normRho 0 L (u t - v t) < b) ∧
    ‖(Physical.physicalTrue nu L P (u T) (pressure L (u T) (u T) + f) -
      Physical.physicalTrue nu L P (v T) (pressure L (v T) (v T) + f)) P.axis‖ ≤
      (viscousConstant nu P + 2 * P.area * M) * r + P.area * r ^ 2 := by
  have at_end : T ∈ Icc 0 T := ⟨time, le_rfl⟩
  have hv0 := (normRho_nonneg 0 L (v T)).trans (velocity T at_end)
  have hd0 := (tsum_nonneg (Regularity.moment_term_nonneg 0 L (v T))).trans (damping T at_end)
  obtain ⟨continuous, slope_bound⟩ := Error.dini_of_reference_time_residual viscous pu pv su sv
    cg eu cd fd reference velocity hv damping (continuous_residual S δ).continuousOn
    residual_bound finite_u finite_v
  exact physical_traction_le_of_slope P viscous hd0 hv0 time initial continuous slope_bound nonneg
    denominators check radius (pu.inX at_end) (pv.inX at_end) hu (hv T at_end) (su T at_end)
    (sv T at_end) forcing size

end Navier.Stokes3Analytic.Observation.PolynomialNormal

/-- info: 'Navier.Stokes3Analytic.Observation.PolynomialNormal.physical_traction_le_of_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.PolynomialNormal.physical_traction_le_of_slope

/-- info: 'Navier.Stokes3Analytic.Observation.PolynomialNormal.physical_traction_le_of_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.PolynomialNormal.physical_traction_le_of_mild
