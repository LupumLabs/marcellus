import Navier.Analysis.ShearColumnBlockMatrix

/-!
# Uniform conditional bounds on the coupled launch block

The hypotheses concern the four axes and their pairwise products
only. The responses are the actual linear maps of the jet and the
products are in the full residual spaces. The measurements are input
enclosures, separate from the verified integer matrix calculation.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

open BranchWork
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W}
  {u : Fin 4 → V} {w : V}

/-- Squared column sums and entrywise signed work. The residual at
launch includes the rounding of the irrational initial coefficients. -/
structure Measurements (j : Jet H V X W) (c : Trial H V X W) (u : Fin 4 → V) : Prop where
  basis : Orthonormal ℝ u
  interval : ∀ i k, |1000000 * measured j c u i k + M i k| ≤ 1
  trace : ∑ i, ‖j.l₀ (u i)‖^2 ≤ 1.01^2
  adjoint : ∑ i, ‖j.l (u i)‖^2 ≤ 1.01^2
  detector : ∑ i, ‖j.r₀ (u i)‖^2 ≤ 0.21^2
  path : ∑ i, ‖j.r (u i)‖^2 ≤ 0.21^2
  forward : ∑ i, ‖j.a (u i)‖^2 ≤ 2.3^2
  tangent : ∑ i, ‖j.t (u i)‖^2 ≤ 2^2
  start : ∑ i, ‖u i-j.t₀ (u i)‖^2 ≤ 0.000000000001^2
  launch : ∑ i, ‖j.mismatch (u i)‖^2 ≤ 0.000000000001^2
  velocity : ∑ i, ‖j.RB (u i)‖^2 ≤ 0.000000021^2
  reverse : ∑ i, ‖j.Rp (u i)‖^2 ≤ 0.00000002^2
  scalar : ∑ i, ‖j.RU (u i)‖^2 ≤ 0.00000027^2
  defect : ∑ i, ‖j.Radj (u i)‖^2 ≤ 0.00000019^2
  NB : products j.NB u ≤ 0.73^2
  Np : products j.Np u ≤ 0.196^2
  NU : products j.NU u ≤ 1.68^2
  Nadj : products j.Nadj u ≤ 0.445^2

/-- Homogeneous bounds at an arbitrary real linear combination. -/
structure Bounds (j : Jet H V X W) (c : Trial H V X W) (w : V) : Prop where
  slope : Slope j w
  trace : ‖j.l₀ w‖ ≤ 1.01*‖w‖
  start : ‖w-j.t₀ w‖ ≤ 0.000000000001*‖w‖
  launch : ‖j.mismatch w‖ ≤ 0.000000000001*‖w‖
  velocity : ‖j.RB w‖ ≤ 0.000000021*‖w‖
  reverse : ‖j.Rp w‖ ≤ 0.00000002*‖w‖
  scalar : ‖j.RU w‖ ≤ 0.00000027*‖w‖
  defect : ‖j.Radj w‖ ≤ 0.00000019*‖w‖
  NB : ‖j.NB w w‖ ≤ 0.73*‖w‖^2
  Np : ‖j.Np w w‖ ≤ 0.196*‖w‖^2
  NU : ‖j.NU w w‖ ≤ 1.68*‖w‖^2
  Nadj : ‖j.Nadj w w‖ ≤ 0.445*‖w‖^2
  form : j.form c w w ≤ -0.16*‖w‖^2
  cubic : |j.cubic w| ≤ 1.1*‖w‖^3

private theorem Measurements.responses (m : Measurements j c u) (x : Fin 4 → ℝ)
    (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2) :
    Slope j w ∧ ‖j.l₀ w‖ ≤ 1.01*‖w‖ ∧ ‖j.l w‖ ≤ 1.01*‖w‖ ∧ ‖j.r w‖ ≤ 0.21*‖w‖ := by
  have trace := linear j.l₀ x assemble mass (by norm_num) m.trace
  have adj := linear j.l x assemble mass (by norm_num) m.adjoint
  have det := linear j.r₀ x assemble mass (by norm_num) m.detector
  have path := linear j.r x assemble mass (by norm_num) m.path
  have fwd := linear j.a x assemble mass (by norm_num) m.forward
  have slope : Slope j w :=
    ⟨trace.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      adj.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      det.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      path.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      fwd.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      linear j.t x assemble mass (by norm_num) m.tangent⟩
  exact ⟨slope,trace,adj,path⟩

private theorem cubic_bound (adj : ‖j.l w‖ ≤ 1.01*‖w‖) (path : ‖j.r w‖ ≤ 0.21*‖w‖)
    (nb : ‖j.NB w w‖ ≤ 0.73*‖w‖^2) (nu : ‖j.NU w w‖ ≤ 1.68*‖w‖^2) :
    |j.cubic w| ≤ 1.1*‖w‖^3 := by
  rw [Jet.cubic,abs_le]
  have b := abs_le.mp (pair adj nb)
  have a := abs_le.mp (pair path nu)
  constructor <;> linarith only [a.1,a.2,b.1,b.2,pow_nonneg (norm_nonneg w) 3]

private theorem Measurements.endpoint (m : Measurements j c u) (x : Fin 4 → ℝ)
    (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2) :
    ‖w-j.t₀ w‖ ≤ 0.000000000001*‖w‖ ∧ ‖j.mismatch w‖ ≤ 0.000000000001*‖w‖ := by
  constructor
  · have a := linear (LinearMap.id-j.t₀) x assemble mass
      (by norm_num : (0:ℝ) ≤ 0.000000000001)
    simp only [LinearMap.sub_apply,LinearMap.id_apply] at a
    exact a m.start
  · have b := linear (j.a₀-(0.384:ℝ)⁻¹ • j.r₀) x assemble mass
      (by norm_num : (0:ℝ) ≤ 0.000000000001)
    simp only [LinearMap.sub_apply,LinearMap.smul_apply] at b
    exact b m.launch

/-- The same measurement set works for every combination, with no
sign or size restrictions on any of the four real coordinates. -/
theorem Measurements.bounds (m : Measurements j c u) (x : Fin 4 → ℝ)
    (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2) :
    Bounds j c w := by
  obtain ⟨slope,trace,adj,path⟩ := m.responses x assemble mass
  obtain ⟨start,launch⟩ := m.endpoint x assemble mass
  have vel := linear j.RB x assemble mass (by norm_num) m.velocity
  have scalar := linear j.RU x assemble mass (by norm_num) m.scalar
  have nb := quadratic j.NB x assemble mass (by norm_num) m.NB
  have nu := quadratic j.NU x assemble mass (by norm_num) m.NU
  refine ⟨slope,trace,start,launch,vel,linear j.Rp x assemble mass (by norm_num) m.reverse,
    scalar,linear j.Radj x assemble mass (by norm_num) m.defect,nb,
    quadratic j.Np x assemble mass (by norm_num) m.Np,nu,
    quadratic j.Nadj x assemble mass (by norm_num) m.Nadj,
    curvature m.basis m.interval x assemble mass slope start vel scalar launch,?_⟩
  exact cubic_bound adj path nb nu

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds
