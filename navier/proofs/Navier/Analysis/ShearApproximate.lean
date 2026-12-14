import Navier.Analysis.ShearNonlinear
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A global value certificate from an approximate optimal input

An admissible reference and its full adjoint suffice. The adjoint need
not be radial at time zero. The quadratic comparison has a computable
maximizing direction, and the error in physical energy is quadratic in
the component of the initial adjoint tangent to the reference sphere.
The sharpness statements concern the comparison bound itself.
-/

namespace Navier.Shear.Nonlinear

open NormedSpace Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {h k p : H} {ε Q : ℝ}

/-- Linear part of the comparison on the unit sphere. -/
def tilt (p h : H) (ε Q : ℝ) := p - (2 * ε * Q) • h

private theorem tilt_expand (unit : ‖h‖ = 1) :
    ⟪p, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2 =
      ε * (⟪tilt p h ε Q, k⟫_ℝ - ⟪tilt p h ε Q, h⟫_ℝ) -
        ε ^ 2 * Q * (1 - ‖k‖ ^ 2) := by
  rw [← smul_sub, real_inner_smul_right, inner_sub_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, real_inner_comm h k,
    tilt, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, unit]
  ring

/-- The exact loss about the maximizing direction of the quadratic
majorant retains the entire cost of unused energy. -/
theorem tilt_identity (unit : ‖h‖ = 1) (hne : tilt p h ε Q ≠ 0) :
    let a := tilt p h ε Q
    ⟪p, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2 +
      ε * ‖a‖ / 2 * ‖k - normalize a‖ ^ 2 +
      ε * (‖a‖ / 2 + ε * Q) * (1 - ‖k‖ ^ 2) = ε * (‖a‖ - ⟪a, h⟫_ℝ) := by
  intro a
  have e : ‖a‖ * ⟪k, normalize a⟫_ℝ = ⟪a, k⟫_ℝ := by
    rw [← real_inner_smul_right, norm_smul_normalize, real_inner_comm]
  rw [tilt_expand unit, norm_sub_sq_real, norm_normalize hne]
  change ε * (⟪a, k⟫_ℝ - ⟪a, h⟫_ℝ) - _ + _ + _ = _
  linear_combination -ε * e

/-- Valid even when the linear part on the unit sphere vanishes. -/
theorem tilt_support (unit : ‖h‖ = 1) (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (ball : ‖k‖ ≤ 1) :
    ⟪p, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2 ≤
      ε * (‖tilt p h ε Q‖ - ⟪tilt p h ε Q, h⟫_ℝ) := by
  rw [tilt_expand unit]
  have slack := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg k) ball (n := 2))
  refine (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) hε)
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ball)

/-- No smaller uniform upper bound follows from this quadratic majorant. -/
theorem tilt_sharp (unit : ‖h‖ = 1) (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (p : H) :
    IsGreatest ((fun k : H => ⟪p, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2) ''
      {k | ‖k‖ ≤ 1}) (ε * (‖tilt p h ε Q‖ - ⟪tilt p h ε Q, h⟫_ℝ)) := by
  refine ⟨?_, ?_⟩
  · by_cases hzero : tilt p h ε Q = 0
    · exact ⟨h, unit.le, by simp [hzero]⟩
    · refine ⟨normalize (tilt p h ε Q), (norm_normalize hzero).le, ?_⟩
      simpa [norm_normalize hzero] using
        (tilt_identity (k := normalize (tilt p h ε Q)) unit hzero)
  · rintro _ ⟨k, hk, rfl⟩
    exact tilt_support unit hε hQ hk

/-- Tangential component of the initial adjoint. -/
def defect (p h : H) := p - ⟪p, h⟫_ℝ • h

theorem tilt_inner (unit : ‖h‖ = 1) :
    ⟪tilt p h ε Q, h⟫_ℝ = ⟪p, h⟫_ℝ - 2 * ε * Q := by
  rw [tilt, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit]
  ring

/-- Exact rationalization of the amplitude surplus. The tangent
component is invariant under every radial shift. -/
theorem tilt_surplus (unit : ‖h‖ = 1) :
    let a := tilt p h ε Q
    (‖a‖ - ⟪a, h⟫_ℝ) * (‖a‖ + ⟪a, h⟫_ℝ) = ‖defect p h‖ ^ 2 := by
  dsimp only
  rw [mul_comm, ← sq_sub_sq, tilt_inner unit, tilt, defect, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, unit]
  ring

/-- A radial approximation suffices. For a normalized tangent seed
one can use its unnormalized numerator. -/
theorem defect_le (unit : ‖h‖ = 1) (μ : ℝ) :
    ‖defect p h‖ ≤ ‖p - μ • h‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [defect, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, unit]
  linarith only [sq_nonneg (μ - ⟪p, h⟫_ℝ)]

variable {S : Set (ℝ → H)} {C : H → ℂ} {W ψ v : ℝ → H} {t θ D : ℝ}

/-- The comparison is the conclusion of `AdjointComparison.endpoint_abs`.
The zero perturbation gives a scale for the reference observation. -/
structure Approximate (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ) (W ψ : ℝ → H)
    (h : H) (Q : ℝ) : Prop where
  radius : 0 ≤ ε
  stress : 0 ≤ Q
  witness : W ∈ S
  zero : (0 : ℝ → H) ∈ S
  ref : W 0 = ε • h
  unit : ‖h‖ = 1
  terminal : ∀ x, ⟪ψ t, x⟫_ℝ = (C x).re
  align : ∀ v ∈ S, ∃ u ∈ S, ‖C (v t)‖ = ⟪ψ t, u t⟫_ℝ
  ball : ∀ v ∈ S, ∃ k : H, v 0 = ε • k ∧ ‖k‖ ≤ 1
  compare : ∀ v ∈ S, |⟪ψ t, v t - W t⟫_ℝ - ⟪ψ 0, v 0 - W 0⟫_ℝ| ≤ Q * ‖v 0 - W 0‖ ^ 2

namespace Approximate

variable (r : Approximate S C ε t W ψ h Q)
include r

/-- Only the competitor is phase aligned. The input is that of the
aligned path and the reference is evaluated in real amplitude. -/
theorem input_gap (hne : tilt (ψ 0) h ε Q ≠ 0) (hv : v ∈ S) :
    let a := tilt (ψ 0) h ε Q
    ∃ u ∈ S, ∃ k : H, u 0 = ε • k ∧ ‖k‖ ≤ 1 ∧ ‖C (v t)‖ = ⟪ψ t, u t⟫_ℝ ∧
      ‖C (v t)‖ - ⟪ψ t, W t⟫_ℝ + ε * ‖a‖ / 2 * ‖k - normalize a‖ ^ 2 +
        ε * (‖a‖ / 2 + ε * Q) * (1 - ‖k‖ ^ 2) ≤ ε * (‖a‖ - ⟪a, h⟫_ℝ) := by
  intro a
  obtain ⟨u, hu, phase⟩ := r.align v hv
  obtain ⟨k, init, ball⟩ := r.ball u hu
  refine ⟨u, hu, k, init, ball, phase, ?_⟩
  have stress := (abs_le.mp (r.compare u hu)).2
  rw [inner_sub_right, init, r.ref, ← phase] at stress
  have eq := tilt_identity (k := k) r.unit hne
  dsimp only at eq
  unfold a
  linarith only [stress, eq]

theorem amplitude_upper (hv : v ∈ S) :
    let a := tilt (ψ 0) h ε Q
    ‖C (v t)‖ ≤ ⟪ψ t, W t⟫_ℝ + ε * (‖a‖ - ⟪a, h⟫_ℝ) := by
  obtain ⟨u, hu, phase⟩ := r.align v hv
  obtain ⟨k, init, ball⟩ := r.ball u hu
  have stress := (abs_le.mp (r.compare u hu)).2
  rw [inner_sub_right, init, r.ref, ← phase] at stress
  dsimp only
  linarith only [stress, tilt_support (p := ψ 0) r.unit r.radius r.stress ball]

theorem reference_bound :
    |⟪ψ t, W t⟫_ℝ - ε * ⟪ψ 0, h⟫_ℝ| ≤ Q * ε ^ 2 := by
  have stress := r.compare 0 r.zero
  simp only [Pi.zero_apply, zero_sub, inner_neg_right, norm_neg, r.ref, norm_smul,
    Real.norm_eq_abs, r.unit, mul_one, sq_abs, real_inner_smul_right] at stress
  rw [neg_sub_neg, abs_sub_comm] at stress
  exact stress

/-- Uniform upper bound on every solution selection. -/
theorem energy_upper :
    let a := tilt (ψ 0) h ε Q
    (⟪ψ t, W t⟫_ℝ + ε * (‖a‖ - ⟪a, h⟫_ℝ)) ^ 2 ∈ upperBounds (energies S C t) := by
  intro a
  rintro _ ⟨u, hu, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (r.amplitude_upper hu) 2

/-- The real part gives a lower bound for the modulus at the witness,
even if the witness has not been rotated to positive real phase. -/
theorem sup_bounds :
    let a := tilt (ψ 0) h ε Q
    sSup (energies S C t) ∈ Icc (⟪ψ t, W t⟫_ℝ ^ 2)
      ((⟪ψ t, W t⟫_ℝ + ε * (‖a‖ - ⟪a, h⟫_ℝ)) ^ 2) := by
  intro a
  have ub := r.energy_upper
  have mem : ‖C (W t)‖ ^ 2 ∈ energies S C t := ⟨W, r.witness, rfl⟩
  refine ⟨le_trans ?_ (le_csSup ⟨_, ub⟩ mem), csSup_le ⟨_, mem⟩ ub⟩
  rw [r.terminal, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Squaring either shifted support value leaves the same leading
correction. Comparing with the zero path bounds the cross term. -/
private theorem support_energy {q : ℝ} (hq : |q| ≤ Q) (hθ : 0 ≤ θ)
    (margin : 3 * ε * Q ≤ θ * (⟪ψ 0, h⟫_ℝ - 2 * ε * Q)) :
    let a := tilt (ψ 0) h ε q
    |(⟪ψ t, W t⟫_ℝ + ε * (‖a‖ - ⟪a, h⟫_ℝ)) ^ 2 - ⟪ψ t, W t⟫_ℝ ^ 2 -
      ε ^ 2 * ‖defect (ψ 0) h‖ ^ 2| ≤ θ * ε ^ 2 * ‖defect (ψ 0) h‖ ^ 2 := by
  intro a
  have he := r.radius
  have proj : ⟪a, h⟫_ℝ ≤ ‖a‖ := by simpa only [r.unit, mul_one] using real_inner_le_norm a h
  have tilt_eq : ⟪a, h⟫_ℝ = ⟪ψ 0, h⟫_ℝ - 2 * ε * q := tilt_inner r.unit
  obtain ⟨lo, hi⟩ := abs_le.mp hq
  have wide : 6 * ε * Q ≤ θ * (‖a‖ + ⟪a, h⟫_ℝ) := by
    have small : ⟪ψ 0, h⟫_ℝ - 2 * ε * Q ≤ ⟪a, h⟫_ℝ := by
      linarith only [tilt_eq, mul_le_mul_of_nonneg_left hi he]
    linarith only [margin, mul_le_mul_of_nonneg_left small hθ, mul_le_mul_of_nonneg_left proj hθ]
  have cross : |2 * (⟪ψ t, W t⟫_ℝ - ε * ⟪a, h⟫_ℝ)| ≤ ε * (θ * (‖a‖ + ⟪a, h⟫_ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left wide he)
    rw [tilt_eq]
    obtain ⟨x, y⟩ := abs_le.mp r.reference_bound
    apply abs_le.mpr
    constructor <;> linarith only [x, y, mul_le_mul_of_nonneg_left lo (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hi (sq_nonneg ε)]
  have eq : (‖a‖ - ⟪a, h⟫_ℝ) * (‖a‖ + ⟪a, h⟫_ℝ) = ‖defect (ψ 0) h‖ ^ 2 := tilt_surplus r.unit
  rw [← eq]
  have pos := mul_nonneg he (sub_nonneg.mpr proj)
  obtain ⟨left, right⟩ := abs_le.mp cross
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left left pos,
    mul_le_mul_of_nonneg_left right pos]

/-- The reference is feasible, so only the upper endpoint needs a
correction. This applies even if no optimal input exists. -/
theorem energy_bounds (hθ : 0 ≤ θ)
    (margin : 3 * ε * Q ≤ θ * (⟪ψ 0, h⟫_ℝ - 2 * ε * Q)) :
    sSup (energies S C t) - ⟪ψ t, W t⟫_ℝ ^ 2 ∈
      Icc 0 ((1 + θ) * ε ^ 2 * ‖defect (ψ 0) h‖ ^ 2) := by
  have b := r.support_energy (le_of_eq (abs_of_nonneg r.stress)) hθ margin
  obtain ⟨lo, hi⟩ := r.sup_bounds
  exact ⟨sub_nonneg.mpr lo, by linarith only [hi, (abs_le.mp b).2]⟩

/-- One more feasible input, aimed along the opposite radial shift,
also gives a lower bound with the same leading constant. In particular,
at zero stress the energy correction is exactly the squared defect
times the squared radius. -/
theorem corrected_energy (hθ : 0 ≤ θ)
    (margin : 3 * ε * Q ≤ θ * (⟪ψ 0, h⟫_ℝ - 2 * ε * Q))
    (positive : 2 * ε * Q < ⟪ψ 0, h⟫_ℝ)
    (hv : v ∈ S) (init : v 0 = ε • normalize (tilt (ψ 0) h ε (-Q))) :
    |sSup (energies S C t) - ⟪ψ t, W t⟫_ℝ ^ 2 - ε ^ 2 * ‖defect (ψ 0) h‖ ^ 2| ≤
      θ * ε ^ 2 * ‖defect (ψ 0) h‖ ^ 2 := by
  let a := tilt (ψ 0) h ε (-Q)
  have he := r.radius
  have hQ := r.stress
  have pos : 0 < ⟪a, h⟫_ℝ := by
    unfold a
    rw [tilt_inner r.unit]
    linarith only [positive, mul_nonneg he hQ]
  have hne : a ≠ 0 := by
    intro hz
    rw [hz, inner_zero_left] at pos
    exact lt_irrefl _ pos
  have eq := tilt_identity (k := normalize a) r.unit hne
  unfold a at eq hne
  simp [norm_normalize hne] at eq
  have lower : ⟪ψ t, W t⟫_ℝ + ε * (‖a‖ - ⟪a, h⟫_ℝ) ≤ ‖C (v t)‖ := by
    have stress := (abs_le.mp (r.compare v hv)).1
    rw [inner_sub_right, init, r.ref] at stress
    apply le_trans _ (Complex.re_le_norm (C (v t)))
    rw [← r.terminal]
    unfold a
    linarith only [stress, eq]
  have refpos : 0 ≤ ⟪ψ t, W t⟫_ℝ := by
    linarith only [(abs_le.mp r.reference_bound).1,
      mul_le_mul_of_nonneg_left positive.le he, mul_nonneg hQ (sq_nonneg ε)]
  have proj : ⟪a, h⟫_ℝ ≤ ‖a‖ := by simpa only [r.unit, mul_one] using real_inner_le_norm a h
  have candidate := pow_le_pow_left₀ (add_nonneg refpos (mul_nonneg he (sub_nonneg.mpr proj))) lower 2
  have bdd : BddAbove (energies S C t) := ⟨_, r.energy_upper⟩
  have mem : ‖C (v t)‖ ^ 2 ∈ energies S C t := ⟨v, hv, rfl⟩
  have lb := r.support_energy (q := -Q) (by rw [abs_neg, abs_of_nonneg hQ]) hθ margin
  apply abs_le.mpr
  constructor
  · unfold a at candidate
    linarith only [candidate, le_csSup bdd mem, (abs_le.mp lb).1]
  · linarith only [(r.energy_bounds hθ margin).2]

/-- A second-order defect costs sixth order in physical energy. -/
theorem sixth_order (hθ : 0 ≤ θ)
    (margin : 3 * ε * Q ≤ θ * (⟪ψ 0, h⟫_ℝ - 2 * ε * Q))
    (small : ‖defect (ψ 0) h‖ ≤ D * ε ^ 2) :
    sSup (energies S C t) - ⟪ψ t, W t⟫_ℝ ^ 2 ∈ Icc 0 ((1 + θ) * D ^ 2 * ε ^ 6) := by
  obtain ⟨lo, hi⟩ := r.energy_bounds hθ margin
  refine ⟨lo, hi.trans ?_⟩
  have sq := pow_le_pow_left₀ (norm_nonneg _) small 2
  linear_combination ((1 + θ) * ε ^ 2) * sq

end Approximate

/-- Under the report's radius and stress cap a defect bound
`D ε²` uses at most `7 D² / 6` of the upper sixth-order budget.
The lower budget is unchanged. The constant D may vary with time. -/
theorem timewise_of_approximate (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9))
    (branch : ∀ t ∈ Icc (0 : ℝ) 1, ∃ W ψ h D,
      Approximate S C ε t W ψ h 3000000 ∧ 1 / 16 ≤ ⟪ψ 0, h⟫_ℝ ∧
      ‖defect (ψ 0) h‖ ≤ D * ε ^ 2 ∧
      ⟪ψ t, W t⟫_ℝ ^ 2 - ε ^ 2 * G t - ε ^ 4 * quartic t ∈
        Icc (-(16 / 3 * 10^36 * ε ^ 6)) ((16 / 3 * 10^36 - 7 / 6 * D ^ 2) * ε ^ 6)) :
    Timewise (fun t => sSup (energies S C t)) ε := by
  intro t ht
  obtain ⟨W, ψ, h, D, r, hμ, small, lo, hi⟩ := branch t ht
  have margin : 3 * ε * 3000000 ≤ 1 / 6 * (⟪ψ 0, h⟫_ℝ - 2 * ε * 3000000) := by
    linarith only [hε.2, hμ]
  obtain ⟨left, right⟩ := r.sixth_order (by norm_num : (0 : ℝ) ≤ 1 / 6) margin small
  exact abs_le.mpr ⟨by linarith only [left, lo], by linarith only [right, hi]⟩

/-- At zero time a nonreal witness can already maximize the modulus
while its real observation still loses the full defect correction.
Replacing the squared real observation by the squared modulus in the
two-sided correction would therefore be false. -/
theorem phase_example :
    let S := {v : ℝ → ℂ | ‖v 0‖ ≤ 1}
    ∃ h : ℂ, Approximate S id 1 0 (fun _ => h) (fun _ => 1) h 0 ∧ 0 < h.re ∧
      sSup (energies S id 0) = ‖h‖ ^ 2 ∧
      sSup (energies S id 0) - h.re ^ 2 = ‖defect 1 h‖ ^ 2 ∧ ‖defect 1 h‖ ^ 2 = 16 / 25 := by
  intro S
  let h : ℂ := ⟨3 / 5, 4 / 5⟩
  have unit : ‖h‖ = 1 := by
    have sq : ‖h‖ ^ 2 = 1 := by norm_num [Complex.sq_norm, Complex.normSq_apply, h]
    nlinarith only [sq, norm_nonneg h]
  have sensor (z : ℂ) : ⟪(1 : ℂ), z⟫_ℝ = z.re := by simp [Complex.inner]
  have r : Approximate S id 1 0 (fun _ => h) (fun _ => 1) h 0 := by
    refine ⟨zero_le_one, le_rfl, unit.le, by simp [S], by simp, unit, sensor, ?_, ?_, ?_⟩
    · intro v hv
      refine ⟨fun _ => (‖v 0‖ : ℂ), ?_, by simp [sensor]⟩
      simpa [S] using hv
    · exact fun v hv => ⟨v 0, by simp, hv⟩
    · intro v hv
      simp
  have value : IsGreatest (energies S id 0) (‖h‖ ^ 2) := by
    refine ⟨⟨fun _ => h, unit.le, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((show ‖v 0‖ ≤ 1 from hv).trans unit.ge) 2
  have d := tilt_surplus (p := (1 : ℂ)) (ε := 1) (Q := 0) unit
  simp [tilt, sensor] at d
  refine ⟨h, r, by norm_num [h], value.csSup_eq, ?_, ?_⟩
  · rw [value.csSup_eq, unit, ← d]
    ring
  · rw [← d]
    norm_num [h]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.tilt_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.tilt_identity

/-- info: 'Navier.Shear.Nonlinear.tilt_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.tilt_sharp

/-- info: 'Navier.Shear.Nonlinear.tilt_surplus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.tilt_surplus

/-- info: 'Navier.Shear.Nonlinear.defect_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.defect_le

/-- info: 'Navier.Shear.Nonlinear.Approximate.input_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Approximate.input_gap

/-- info: 'Navier.Shear.Nonlinear.Approximate.corrected_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Approximate.corrected_energy

/-- info: 'Navier.Shear.Nonlinear.Approximate.sixth_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Approximate.sixth_order

/-- info: 'Navier.Shear.Nonlinear.timewise_of_approximate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.timewise_of_approximate

/-- info: 'Navier.Shear.Nonlinear.phase_example' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.phase_example
