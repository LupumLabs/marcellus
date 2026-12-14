import Navier.Stokes3Analytic.Trap
import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.Spectrum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The energy identity along mild solutions and the energy comparison of Theorem G.

Coefficient level, no cell volume, as in `Energy.lean`. One mode `x' = -a x + n` gives
`‖x t‖² + 2 a ∫ ‖x‖² = ‖x s‖² + 2 ∫ Re ⟪n, x⟫` by the fundamental theorem of calculus
(`Momentum.coeff_momentum` for the derivative, `HasDerivAt.norm_sq` in the real structure of
`ℂ³`). For a solution with constant forcing in `X_ρ`, `ρ > 0`, the uniform majorant of
`Spectrum.majorant_of_class` dominates every mode integrand by a summable sequence, so the mode
sums commute with the time integrals (`integral_tsum_of_summable_integral_norm`) and the identity
`E(u t - z) + 2 ν ∫ D(u - z) = E(u s - z) + 2 ∫ ⟨g - ν A z - B(u, u), u - z⟩` holds with
equality for any shift `z` with finite `A_ρ(z)` and `∑ |kappa|² |z|`; `z = 0` is the energy
identity. The convection cancels, `⟨B(a, b), b⟩ = 0` for solenoidal `a` and real solenoidal `b`:
against `b` the Leray projector drops, and the absolutely summable double sum
`∑ Re ⟪b l, i (kappa m · a (l - m)) b m⟫` is odd under `(l, m) ↦ (-m, -l)` by
`conj (b l) = b (-l)` and `kappa m · a (l - m) = kappa l · a (l - m)`. For a finite real
solenoidal mean-zero centre `z`, `w = u - z` and `B(u, u) = B(z, z) + B(w, w) + B(w, z) +
B(z, w)` give the perturbation identity `E(w t) + 2 ∫ Q_z(w) = E(w s) - 2 ∫ ⟨r_z, w⟩` with the
residual `r_z = ν A z + B(z, z) - g`; `⟨B(w, z), w⟩` is the strain of `Energy.lean`. Coercivity
`Q_z ≥ α E` and Cauchy-Schwarz `|⟨r_z, w⟩| ≤ ε √E` turn it into the integral majorant
`E' ≤ 2 √E (ε - α √E)`, the case `c = 0` of `Trap.cubic`, which `Trap.decay_sq` and
`Trap.trap_cubic_sq` convert into the decay and the trap of Theorem G's energy leg. -/

namespace Navier.Stokes3Analytic.EnergyIdentity

open Set Filter Topology MeasureTheory Bilinear Energy

/-- The involution `(l, m) ↦ (-m, -l)` of the convection double sum. -/
def flipPair : Mode × Mode ≃ Mode × Mode where
  toFun p := (-p.2, -p.1)
  invFun p := (-p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The summand `Re ⟪b l, i (kappa m · a (l - m)) b m⟫` of `energyPair (B a b) b`. -/
noncomputable def cancelTerm (L : Lengths) (a b : Coeff) (p : Mode × Mode) : ℝ :=
  (inner ℂ (b p.1) (term L a b p.1 p.2)).re

theorem cancelTerm_flip {L : Lengths} {a b : Coeff} (sa : Solenoidal L a) (rb : IsReal b)
    (p : Mode × Mode) : cancelTerm L a b (flipPair p) = -cancelTerm L a b p := by
  obtain ⟨l, m⟩ := p
  have hd : dot L (-l) (a (-m - -l)) = -dot L m (a (l - m)) := by
    rw [show -m - -l = l - m by abel, dot_output_frequency sa l m]
    simp [dot, kappa_neg, Finset.sum_neg_distrib]
  have hz : inner ℂ (b (-m)) (b (-l)) = inner ℂ (b l) (b m) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rb m i, rb l i, Complex.conj_conj, mul_comm]
  simp only [cancelTerm, flipPair, Equiv.coe_fn_mk, term, inner_smul_right, hd, hz]
  rw [neg_mul, mul_neg, Complex.neg_re]

theorem summable_cancelTerm {L : Lengths} {a b : Coeff} (ha : Summable fun l => ‖a l‖)
    (hb : Summable fun l => ‖b l‖) (hb' : Summable fun l => ‖kappa L l‖ * ‖b l‖) :
    Summable (cancelTerm L a b) := by
  set Sb := ∑' l, ‖b l‖
  have G : Summable fun p : Mode × Mode => ‖a p.1‖ * (‖kappa L p.2‖ * ‖b p.2‖) :=
    Summable.mul_of_nonneg ha hb' (fun _ => norm_nonneg _) (fun _ => by positivity)
  have F : Summable fun p : Mode × Mode => ‖a (p.1 - p.2)‖ * (‖kappa L p.2‖ * ‖b p.2‖) :=
    (shear.summable_iff (f := fun p : Mode × Mode => ‖a p.1‖ * (‖kappa L p.2‖ * ‖b p.2‖))).mpr G
  refine Summable.of_norm_bounded (F.mul_left Sb) fun p => ?_
  obtain ⟨l, m⟩ := p
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have bl : ‖b l‖ ≤ Sb := hb.le_tsum l fun _ _ => norm_nonneg _
  calc ‖b l‖ * ‖term L a b l m‖ ≤ Sb * (‖kappa L m‖ * ‖a (l - m)‖ * ‖b m‖) :=
        mul_le_mul bl (norm_term_le L a b l m) (norm_nonneg _) ((norm_nonneg _).trans bl)
    _ = _ := by ring


/-- Against a solenoidal `b` the Leray projector drops, and the mean mode of the convolution
vanishes for solenoidal `a`. -/
theorem re_inner_B {L : Lengths} {a b : Coeff} (sa : Solenoidal L a) (sb : Solenoidal L b)
    (l : Mode) : (inner ℂ (B L a b l) (b l)).re = (inner ℂ (b l) (convolve L a b l)).re := by
  rw [← inner_conj_symm, Complex.conj_re]
  by_cases zero : l = 0
  · subst zero
    have mean : convolve L a b 0 = 0 := by
      refine (tsum_congr fun m => ?_).trans tsum_zero
      rw [term, dot_output_frequency sa 0 m]
      simp [dot, kappa_zero]
    simp [B, leray, mean]
  · have orth : inner ℂ (b l) (kappaC L l) = 0 := by
      rw [← inner_conj_symm, ← dot_eq_inner]
      simp [dot, sb l]
    simp [B, leray, zero, inner_sub_right, inner_smul_right, orth]

theorem summable_term_row {L : Lengths} {a b : Coeff} (ha : Summable fun l => ‖a l‖)
    (hb' : Summable fun l => ‖kappa L l‖ * ‖b l‖) (l : Mode) :
    Summable fun m => term L a b l m := by
  refine Summable.of_norm_bounded (hb'.mul_left (∑' p, ‖a p‖)) fun m => ?_
  have al : ‖a (l - m)‖ ≤ ∑' p, ‖a p‖ := ha.le_tsum _ fun _ _ => norm_nonneg _
  calc ‖term L a b l m‖ ≤ ‖kappa L m‖ * ‖a (l - m)‖ * ‖b m‖ := norm_term_le L a b l m
    _ = ‖a (l - m)‖ * (‖kappa L m‖ * ‖b m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right al (by positivity)

/-- The convection cancellation `energyPair (B a b) b = 0` for solenoidal `a` and a real
solenoidal `b`: the double sum is odd under `(l, m) ↦ (-m, -l)`. -/
theorem energyPair_B_self {L : Lengths} {a b : Coeff} (sa : Solenoidal L a)
    (sb : Solenoidal L b) (rb : IsReal b) (ha : Summable fun l => ‖a l‖)
    (hb : Summable fun l => ‖b l‖) (hb' : Summable fun l => ‖kappa L l‖ * ‖b l‖) :
    energyPair (B L a b) b = 0 := by
  have pointwise : ∀ l, (inner ℂ (B L a b l) (b l)).re = ∑' m, cancelTerm L a b (l, m) :=
    fun l => by
      have hs := (summable_term_row (b := b) ha hb' l).mapL (innerSL ℂ (b l))
      rw [re_inner_B sa sb l, convolve, ← innerSL_apply_apply,
        (innerSL ℂ (b l)).map_tsum (summable_term_row ha hb' l), Complex.re_tsum hs]
      rfl
  have hf := summable_cancelTerm ha hb hb' (L := L)
  have total : energyPair (B L a b) b = ∑' p, cancelTerm L a b p := by
    rw [energyPair, Summable.tsum_prod hf]
    exact tsum_congr pointwise
  have odd := flipPair.tsum_eq (cancelTerm L a b)
  simp_rw [cancelTerm_flip sa rb, tsum_neg] at odd
  linarith


/-! ### One mode -/

/-- The energy identity of one damped mode: `x' = -a x + n` on `(s, t)` gives
`‖x t‖² + 2 a ∫ ‖x‖² = ‖x s‖² + 2 ∫ ⟪n, x⟫_ℝ`. -/
theorem mode_energy {a s t : ℝ} {x n : ℝ → EuclideanSpace ℂ (Fin 3)} (hst : s ≤ t)
    (cx : ContinuousOn x (Icc s t)) (cn : ContinuousOn n (Icc s t))
    (deriv : ∀ r ∈ Ioo s t, HasDerivAt x (((-a : ℝ) : ℂ) • x r + n r) r) :
    ‖x t‖ ^ 2 + 2 * a * ∫ r in s..t, ‖x r‖ ^ 2 =
      ‖x s‖ ^ 2 + 2 * ∫ r in s..t, (inner ℂ (n r) (x r)).re := by
  letI := InnerProductSpace.complexToReal (G := EuclideanSpace ℂ (Fin 3))
  have c1 : ContinuousOn (fun r => ‖x r‖ ^ 2) (Icc s t) := cx.norm.pow 2
  have c2 : ContinuousOn (fun r => (inner ℂ (n r) (x r)).re) (Icc s t) :=
    Complex.continuous_re.comp_continuousOn (cn.inner cx)
  have i1 := (c1.mono (uIcc_of_le hst).subset).intervalIntegrable (μ := volume)
  have i2 := (c2.mono (uIcc_of_le hst).subset).intervalIntegrable (μ := volume)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst c1
    (f' := fun r => -(2 * a) * ‖x r‖ ^ 2 + 2 * (inner ℂ (n r) (x r)).re)
    (fun r hr => (HasDerivAt.norm_sq (deriv r hr)).congr_deriv (by
      rw [Complex.coe_smul, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
      show 2 * (-a * ‖x r‖ ^ 2 + (inner ℂ (n r) (x r)).re) = _
      ring))
    ((i1.const_mul _).add (i2.const_mul _))
  rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at ftc
  linarith

/-- Interval integrals commute with a mode sum under a summable uniform bound. -/
theorem integral_tsum_of_bound {F : Mode → ℝ → ℝ} {D : Mode → ℝ} {s t : ℝ} (hst : s ≤ t)
    (cont : ∀ l, ContinuousOn (F l) (Icc s t)) (hD : Summable D)
    (bound : ∀ l, ∀ r ∈ Icc s t, |F l r| ≤ D l) :
    ∫ r in s..t, ∑' l, F l r = ∑' l, ∫ r in s..t, F l r := by
  rw [intervalIntegral.integral_of_le hst]
  simp_rw [intervalIntegral.integral_of_le hst]
  refine (integral_tsum_of_summable_integral_norm
    (fun l => ((cont l).integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_).symm
  refine (hD.mul_right (t - s)).of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
    fun l => ?_
  rw [← intervalIntegral.integral_of_le hst]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [uIoc_of_le hst] at hr
  rw [norm_norm, Real.norm_eq_abs]
  exact bound l r (Ioc_subset_Icc_self hr)


/-- A uniformly bounded family of interval integrals is summable. -/
theorem summable_integral_of_bound {F : Mode → ℝ → ℝ} {D : Mode → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hD : Summable D) (bound : ∀ l, ∀ r ∈ Icc s t, |F l r| ≤ D l) :
    Summable fun l => ∫ r in s..t, F l r := by
  refine Summable.of_norm_bounded (hD.mul_right |t - s|) fun l => ?_
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [uIoc_of_le hst] at hr
  rw [Real.norm_eq_abs]
  exact bound l r (Ioc_subset_Icc_self hr)

/-- A uniformly bounded series of continuous functions is continuous. -/
theorem continuousOn_tsum_of_bound {F : Mode → ℝ → ℝ} {D : Mode → ℝ} {S : Set ℝ}
    (cont : ∀ l, ContinuousOn (F l) S) (hD : Summable D) (bound : ∀ l, ∀ r ∈ S, |F l r| ≤ D l) :
    ContinuousOn (fun r => ∑' l, F l r) S :=
  continuousOn_tsum cont hD fun l r hr => by rw [Real.norm_eq_abs]; exact bound l r hr

/-! ### Summability in the class -/

theorem summable_norm_of_inX {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L z) : Summable fun l => ‖z l‖ := by
  simpa [InX, Trace.weight_zero] using Trace.inX_zero radius finite

theorem summable_kappa_of_inX {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 < ρ)
    (finite : InX ρ L z) : Summable fun l => ‖kappa L l‖ * ‖z l‖ := by
  simpa [InH, Trace.weight_zero] using (Spectrum.inH_of_lt (σ := 0) radius finite).1

theorem summable_norm_B {ρ : ℝ} {L : Lengths} {a b : Coeff} (radius : 0 < ρ)
    (ha : InX ρ L a) (hb : InX ρ L b) : Summable fun l => ‖B L a b l‖ := by
  simpa [InX, Trace.weight_zero] using (bilinear_estimate le_rfl (Trace.inX_zero radius.le ha)
    (Spectrum.inH_of_lt (σ := 0) radius hb).1).2.1

theorem FiniteSupport.inX {ρ : ℝ} {L : Lengths} {s : Finset Mode} {z : Coeff}
    (hz : FiniteSupport s z) : InX ρ L z :=
  summable_of_ne_finset_zero (s := s) fun l (hl : l ∉ s) => by simp [hz l hl]

theorem FiniteSupport.summable {s : Finset Mode} {z : Coeff} (hz : FiniteSupport s z)
    (c : Mode → ℝ) : Summable fun l => c l * ‖z l‖ :=
  summable_of_ne_finset_zero (s := s) fun l (hl : l ∉ s) => by simp [hz l hl]

/-- `energyPair` is summable against a bounded field when the first argument is in `ℓ¹`. -/
theorem summable_pair {a b : Coeff} {C : ℝ} (ha : Summable fun l => ‖a l‖)
    (hb : ∀ l, ‖b l‖ ≤ C) : Summable fun l => (inner ℂ (a l) (b l)).re :=
  Summable.of_norm_bounded (ha.mul_right C) fun l => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb l) (norm_nonneg _)))

theorem norm_le_tsum {z : Coeff} (hz : Summable fun l => ‖z l‖) (l : Mode) :
    ‖z l‖ ≤ ∑' m, ‖z m‖ :=
  hz.le_tsum l fun _ _ => norm_nonneg _

/-- The bridge `energyPair (B w z) w = strain z w` for solenoidal mean-zero `w`. -/
theorem energyPair_B_strain {L : Lengths} {z w : Coeff} (solenoidal : Solenoidal L w)
    (mean : MeanZero w) : energyPair (B L w z) w = strain L z w := by
  rw [strain_eq_B solenoidal mean, energyPair]
  refine tsum_congr fun l => ?_
  rw [← inner_conj_symm, Complex.conj_re]

/-! ### The energy identity -/

open Mild Local Gluing

/-- The coefficients `ν |kappa l|² z l` of `-ν Δ z`. -/
noncomputable def viscous (nu : ℝ) (L : Lengths) (z : Coeff) : Coeff :=
  fun l => ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • z l

theorem norm_viscous (nu : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    ‖viscous nu L z l‖ = |nu| * (‖kappa L l‖ ^ 2 * ‖z l‖) := by
  rw [viscous, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg ‖kappa L l‖), mul_assoc]

/-- The residual `ν A z + B(z, z) - g` of a centre `z`, in coefficients. -/
noncomputable def residual (nu : ℝ) (L : Lengths) (g0 z : Coeff) : Coeff :=
  viscous nu L z + B L z z - g0

/-- A constant forcing in `X_ρ` is a path. -/
theorem pathIn_const {ρ T : ℝ} {L : Lengths} {g0 : Coeff} (finite : InX ρ L g0) :
    PathIn ρ L T fun _ => g0 :=
  ⟨fun _ => lift ρ L g0, continuousOn_const, fun _ _ => (ofSeq_lift finite).symm⟩

/-- A class field has finite energy: `‖z l‖² ≤ A_ρ(z) w_l ‖z l‖`. -/
theorem inE_of_inX {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z) :
    InE z := by
  refine (finite.mul_left (normRho ρ L z)).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  rw [sq]
  exact mul_le_mul (norm_le_normRho radius finite l)
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)) (norm_nonneg _)
    (normRho_nonneg ρ L z)

/-- The uniform majorant of a solution shifted by a constant `z`: a bound `C` on the
coefficients of `u - z` and a summable `D` dominating `|u - z|`, `|kappa|² |u - z|` and the
source `g - ν A z - B(u, u)` on `[0, T]`. -/
theorem shift_majorant {nu ρ M T : ℝ} {L : Lengths} {u0 g0 z : Coeff} {u : ℝ → Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (zfinite : Summable fun l => ‖z l‖)
    (zmoment : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) :
    ∃ C : ℝ, ∃ D : Mode → ℝ, Summable D ∧ ∀ r ∈ Icc 0 T, ∀ l,
      ‖u r l - z l‖ ≤ C ∧ ‖u r l - z l‖ ≤ D l ∧ ‖kappa L l‖ ^ 2 * ‖u r l - z l‖ ≤ D l ∧
        ‖g0 l - viscous nu L z l - B L (u r) (u r) l‖ ≤ D l := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius.le sol.1 fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨D0, hD0, hDb⟩ := Spectrum.majorant_of_class (nu := 1) zero_le_one radius sol.1
    (pathIn_const (T := T) gfinite)
  set M' := max Mu 0
  refine ⟨M' + ∑' m, ‖z m‖, fun l => D0 l + (|nu| + 1) * (‖kappa L l‖ ^ 2 * ‖z l‖) + ‖z l‖ +
      M' * Real.exp (-(ρ * ‖kappa L l‖)),
    ((((hD0.add (zmoment.mul_left _)).add zfinite)).add
      ((Spectrum.summable_exp_neg radius L).mul_left _)), fun r hr l => ?_⟩
  have hd := hDb r hr l
  have hu := sol.1.inX hr
  have bu : normRho ρ L (u r) ≤ M' := (adm.bound_a r hr).trans (le_max_left _ _)
  have e1 : ‖u r l‖ ≤ M' * Real.exp (-(ρ * ‖kappa L l‖)) :=
    (Spectrum.norm_le_exp hu l).trans (mul_le_mul_of_nonneg_right bu (Real.exp_pos _).le)
  have e2 : ‖u r l‖ ≤ M' := (norm_le_normRho radius.le hu l).trans bu
  have tri := norm_sub_le (u r l) (z l)
  have k0 := sq_nonneg ‖kappa L l‖
  have z0 := norm_nonneg (z l)
  have kz : 0 ≤ ‖kappa L l‖ ^ 2 * ‖z l‖ := mul_nonneg k0 z0
  have nb := norm_nonneg (B L (u r) (u r) l)
  have ng := norm_nonneg (g0 l)
  have nu0 := abs_nonneg nu
  have ex : 0 ≤ M' * Real.exp (-(ρ * ‖kappa L l‖)) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have nu' : 0 ≤ ‖kappa L l‖ ^ 2 * ‖u r l‖ := mul_nonneg k0 (norm_nonneg _)
  have w1 : |nu| * (‖kappa L l‖ ^ 2 * ‖z l‖) ≤ (|nu| + 1) * (‖kappa L l‖ ^ 2 * ‖z l‖) := by
    nlinarith
  have w2 : ‖kappa L l‖ ^ 2 * ‖z l‖ ≤ (|nu| + 1) * (‖kappa L l‖ ^ 2 * ‖z l‖) := by nlinarith
  have w3 : 0 ≤ |nu| * (‖kappa L l‖ ^ 2 * ‖z l‖) := mul_nonneg nu0 kz
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [norm_le_tsum zfinite l]
  · linarith
  · have := mul_le_mul_of_nonneg_left tri k0
    rw [mul_add] at this
    linarith
  · have t1 := norm_sub_le (g0 l - viscous nu L z l) (B L (u r) (u r) l)
    have t2 := norm_sub_le (g0 l) (viscous nu L z l)
    rw [norm_viscous] at t2
    linarith

/-- The energy identity of a solution shifted by a constant `z`, for `0 ≤ s ≤ t ≤ T`:
`E(u t - z) + 2 ν ∫ D(u - z) = E(u s - z) + 2 ∫ ⟨g - ν A z - B(u, u), u - z⟩`. Per mode by the
fundamental theorem of calculus; the mode sums commute with the time integrals by the uniform
majorant, which needs `ρ > 0`. -/
theorem energy_identity_sub {nu ρ M T : ℝ} {L : Lengths} {u0 g0 z : Coeff} {u : ℝ → Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (zX : InX ρ L z)
    (zmoment : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    energy (u t - z) + 2 * nu * ∫ r in s..t, enstrophy L (u r - z) =
      energy (u s - z) + 2 * ∫ r in s..t,
        energyPair (g0 - viscous nu L z - B L (u r) (u r)) (u r - z) := by
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius.le sol.1 fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨C, D, hD, hDb⟩ :=
    shift_majorant radius gfinite (summable_norm_of_inX radius.le zX) zmoment sol
  have eu : ∀ r ∈ Icc 0 T, u r = mild nu L u0 (fun _ => g0) u r := fun r hr =>
    (sol.2 r hr).2.2.2.2
  have cu := PathIn.continuousOn_coeff sol.1
  have cB := adm.continuousOn_B
  have cw : ∀ l, ContinuousOn (fun r => u r l - z l) (Icc s t) := fun l =>
    ((cu l).sub continuousOn_const).mono sub
  have cn : ∀ l, ContinuousOn (fun r => g0 l - viscous nu L z l - B L (u r) (u r) l)
      (Icc s t) := fun l => (continuousOn_const.sub (cB l)).mono sub
  have deriv : ∀ l, ∀ r ∈ Ioo s t, HasDerivAt (fun r => u r l - z l)
      (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • (u r l - z l) +
        (g0 l - viscous nu L z l - B L (u r) (u r) l)) r := fun l r hr =>
    ((Momentum.coeff_momentum (g := fun _ => g0) (fun _ => continuousOn_const) cB eu
      ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩ l).sub_const (z l)).congr_deriv (by
        simp only [viscous, smul_sub, Complex.ofReal_neg, neg_smul]
        abel)
  have mode : ∀ l, ‖u t l - z l‖ ^ 2 + 2 * (nu * ‖kappa L l‖ ^ 2) *
      ∫ r in s..t, ‖u r l - z l‖ ^ 2 = ‖u s l - z l‖ ^ 2 + 2 * ∫ r in s..t,
        (inner ℂ (g0 l - viscous nu L z l - B L (u r) (u r) l) (u r l - z l)).re :=
    fun l => mode_energy (x := fun r => u r l - z l)
      (n := fun r => g0 l - viscous nu L z l - B L (u r) (u r) l) hst (cw l) (cn l) (deriv l)
  have D0 : ∀ l, ∀ r ∈ Icc s t, 0 ≤ D l := fun l r hr =>
    (norm_nonneg _).trans (hDb r (sub hr) l).2.1
  have boundF : ∀ l, ∀ r ∈ Icc s t, |‖kappa L l‖ ^ 2 * ‖u r l - z l‖ ^ 2| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, h3, -⟩ := hDb r (sub hr) l
    rw [abs_of_nonneg (by positivity), sq (‖u r l - z l‖), ← mul_assoc]
    exact mul_le_mul h3 h1 (norm_nonneg _) (D0 l r hr)
  have boundG : ∀ l, ∀ r ∈ Icc s t,
      |(inner ℂ (g0 l - viscous nu L z l - B L (u r) (u r) l) (u r l - z l)).re| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, -, h4⟩ := hDb r (sub hr) l
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul h4 h1 (norm_nonneg _) (D0 l r hr)))
  have cF : ∀ l, ContinuousOn (fun r => ‖kappa L l‖ ^ 2 * ‖u r l - z l‖ ^ 2) (Icc s t) :=
    fun l => continuousOn_const.mul ((cw l).norm.pow 2)
  have cG : ∀ l, ContinuousOn
      (fun r => (inner ℂ (g0 l - viscous nu L z l - B L (u r) (u r) l) (u r l - z l)).re)
      (Icc s t) := fun l => Complex.continuous_re.comp_continuousOn ((cn l).inner (cw l))
  have hDM := hD.mul_right C
  have e1 : ∫ r in s..t, enstrophy L (u r - z) =
      ∑' l, ‖kappa L l‖ ^ 2 * ∫ r in s..t, ‖u r l - z l‖ ^ 2 := by
    simp only [enstrophy, Pi.sub_apply]
    rw [integral_tsum_of_bound hst cF hDM boundF]
    simp only [intervalIntegral.integral_const_mul]
  have e2 : ∫ r in s..t, energyPair (g0 - viscous nu L z - B L (u r) (u r)) (u r - z) =
      ∑' l, ∫ r in s..t,
        (inner ℂ (g0 l - viscous nu L z l - B L (u r) (u r) l) (u r l - z l)).re := by
    simp only [energyPair, Pi.sub_apply]
    exact integral_tsum_of_bound hst cG hDM boundG
  have sF : Summable fun l => ‖kappa L l‖ ^ 2 * ∫ r in s..t, ‖u r l - z l‖ ^ 2 := by
    simpa only [intervalIntegral.integral_const_mul] using
      summable_integral_of_bound hst hDM boundF
  have sG := summable_integral_of_bound hst hDM boundG
  have sT := inE_of_inX radius.le ((sol.1.inX ⟨hs.trans hst, ht⟩).sub zX)
  have sS := inE_of_inX radius.le ((sol.1.inX ⟨hs, hst.trans ht⟩).sub zX)
  rw [e1, e2, energy, energy, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add sT (sF.mul_left _), ← Summable.tsum_add sS (sG.mul_left _)]
  refine tsum_congr fun l => ?_
  simp only [Pi.sub_apply]
  rw [← mode l]
  ring

theorem viscous_zero (nu : ℝ) (L : Lengths) : viscous nu L 0 = 0 := by
  funext l
  simp [viscous]

/-- The energy identity along a mild solution with constant forcing, for `0 ≤ s ≤ t ≤ T`:
`E(u t) + 2 ν ∫ D(u) = E(u s) + 2 ∫ ⟨g - B(u, u), u⟩`, the case `z = 0` of
`energy_identity_sub`. -/
theorem energy_identity {nu ρ M T : ℝ} {L : Lengths} {u0 g0 : Coeff} {u : ℝ → Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    energy (u t) + 2 * nu * ∫ r in s..t, enstrophy L (u r) =
      energy (u s) + 2 * ∫ r in s..t, energyPair (g0 - B L (u r) (u r)) (u r) := by
  have zero := energy_identity_sub (z := 0) radius gfinite
    (summable_of_ne_finset_zero (s := ∅) fun l _ => by simp) (by simp) sol hs hst ht
  simpa only [sub_zero, viscous_zero] using zero

/-- Cauchy-Schwarz for the energy pairing: `|⟨a, b⟩| ≤ √E(a) √E(b)`. -/
theorem abs_energyPair_le {a b : Coeff} (ha : InE a) (hb : InE b) :
    |energyPair a b| ≤ Real.sqrt (energy a) * Real.sqrt (energy b) := by
  have sab : Summable fun l => ‖a l‖ * ‖b l‖ := by
    simpa using summable_norm_mul ha hb (Equiv.refl _) (Equiv.refl _)
  have spair : Summable fun l => (inner ℂ (a l) (b l)).re :=
    Summable.of_norm_bounded sab fun l => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  calc |energyPair a b| ≤ ∑' l, ‖a l‖ * ‖b l‖ := by
        rw [energyPair, ← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm spair.norm).trans (spair.norm.tsum_le_tsum (fun l => ?_) sab)
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ _ := by
        refine Real.tsum_le_of_sum_le (fun l => by positivity) fun F => ?_
        refine (Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))
        · exact Real.sqrt_le_sqrt (ha.sum_le_tsum F fun _ _ => by positivity)
        · exact Real.sqrt_le_sqrt (hb.sum_le_tsum F fun _ _ => by positivity)

/-! ### The perturbation identity -/

/-- The residual of a finite centre is in `ℓ¹`. -/
theorem summable_residual {nu ρ : ℝ} {L : Lengths} {s : Finset Mode} {g0 z : Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (hz : FiniteSupport s z) :
    Summable fun l => ‖residual nu L g0 z l‖ := by
  have zX : InX ρ L z := FiniteSupport.inX hz
  have svisc : Summable fun l => ‖viscous nu L z l‖ :=
    summable_of_ne_finset_zero (s := s) fun l (hl : l ∉ s) => by simp [viscous, hz l hl]
  refine ((svisc.add (summable_norm_B radius zX zX)).add
    (summable_norm_of_inX radius.le gfinite)).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  simp only [residual, Pi.add_apply, Pi.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith [norm_add_le (viscous nu L z l) (B L z z l)])

/-- The source of the shifted identity splits along `w = v - z`: by `B(v, v) = B(z, z) + B(w, w)
+ B(w, z) + B(z, w)`, the two cancellations and the strain bridge,
`⟨g - ν A z - B(v, v), w⟩ = -⟨r_z, w⟩ - strain z w`. -/
theorem energyPair_split {nu ρ : ℝ} {L : Lengths} {s : Finset Mode} {g0 z v : Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (hv : InX ρ L v) (sv : Solenoidal L v)
    (rv : IsReal v) (mv : MeanZero v) (hz : FiniteSupport s z) (szl : Solenoidal L z)
    (rz : IsReal z) (mz : MeanZero z) :
    energyPair (g0 - viscous nu L z - B L v v) (v - z) =
      -energyPair (residual nu L g0 z) (v - z) - strain L z (v - z) := by
  have zX : InX ρ L z := FiniteSupport.inX hz
  have hw : InX ρ L (v - z) := hv.sub zX
  have sw : Solenoidal L (v - z) := solenoidal_sub sv szl
  have rw' : IsReal (v - z) := Local.IsReal.sub rv rz
  have mw : MeanZero (v - z) := Local.MeanZero.sub mv mz
  have nw := summable_norm_of_inX radius.le hw
  have kw := summable_kappa_of_inX radius hw
  have nz := summable_norm_of_inX radius.le zX
  have bound := norm_le_tsum nw
  have split : B L v v - B L z z = B L (v - z) (v - z) + B L (v - z) z + B L z (v - z) := by
    rw [← neg_sub, Error.B_error radius.le sv szl hv zX, neg_neg]
  have source : g0 - viscous nu L z - B L v v = -residual nu L g0 z -
      (B L (v - z) (v - z) + B L (v - z) z + B L z (v - z)) := by
    rw [← split, residual]
    abel
  have sres := summable_residual (nu := nu) radius gfinite hz
  have p0 := summable_pair sres bound
  have p1 := summable_pair (summable_norm_B radius hw hw) bound
  have p2 := summable_pair (summable_norm_B radius hw zX) bound
  have p3 := summable_pair (summable_norm_B radius zX hw) bound
  have expand : energyPair (g0 - viscous nu L z - B L v v) (v - z) =
      -energyPair (residual nu L g0 z) (v - z) - (energyPair (B L (v - z) (v - z)) (v - z) +
        energyPair (B L (v - z) z) (v - z) + energyPair (B L z (v - z)) (v - z)) := by
    rw [source, energyPair, energyPair, energyPair, energyPair, energyPair,
      ← Summable.tsum_add p1 p2, ← Summable.tsum_add (p1.add p2) p3, ← tsum_neg,
      ← Summable.tsum_sub p0.neg ((p1.add p2).add p3)]
    refine tsum_congr fun l => ?_
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, inner_sub_left, inner_neg_left,
      inner_add_left, Complex.sub_re, Complex.neg_re, Complex.add_re]
  rw [expand, energyPair_B_self sw sw rw' nw nw kw, energyPair_B_strain sw mw,
    energyPair_B_self szl sw rw' nz nw kw]
  ring

/-- Continuity along the shifted path on `[0, T]`: the energy, the enstrophy, the source pairing
of `energy_identity_sub` and the pairing with any `ℓ¹` field; and finite enstrophy. -/
theorem shift_continuity {nu ρ M T : ℝ} {L : Lengths} {u0 g0 z X : Coeff} {u : ℝ → Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (zX : InX ρ L z)
    (zmoment : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (hX : Summable fun l => ‖X l‖) :
    ContinuousOn (fun r => energy (u r - z)) (Icc 0 T) ∧
      ContinuousOn (fun r => enstrophy L (u r - z)) (Icc 0 T) ∧
      ContinuousOn (fun r => energyPair (g0 - viscous nu L z - B L (u r) (u r)) (u r - z))
        (Icc 0 T) ∧
      ContinuousOn (fun r => energyPair X (u r - z)) (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, InD L (u r - z) := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius.le sol.1 fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨C, D, hD, hDb⟩ := shift_majorant radius gfinite (summable_norm_of_inX radius.le zX)
    zmoment sol
  have cu := PathIn.continuousOn_coeff sol.1
  have cw : ∀ l, ContinuousOn (fun r => u r l - z l) (Icc 0 T) := fun l =>
    (cu l).sub continuousOn_const
  have D0 : ∀ l, ∀ r ∈ Icc 0 T, 0 ≤ D l := fun l r hr =>
    (norm_nonneg _).trans (hDb r hr l).2.1
  have bF : ∀ l, ∀ r ∈ Icc 0 T, |‖kappa L l‖ ^ 2 * ‖u r l - z l‖ ^ 2| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, h3, -⟩ := hDb r hr l
    rw [abs_of_nonneg (by positivity), sq (‖u r l - z l‖), ← mul_assoc]
    exact mul_le_mul h3 h1 (norm_nonneg _) (D0 l r hr)
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · simp only [energy, Pi.sub_apply]
    refine continuousOn_tsum_of_bound (fun l => (cw l).norm.pow 2) (hD.mul_right C)
      fun l r hr => ?_
    obtain ⟨h1, h2, -, -⟩ := hDb r hr l
    rw [abs_of_nonneg (by positivity), sq]
    exact mul_le_mul h2 h1 (norm_nonneg _) (D0 l r hr)
  · simp only [enstrophy, Pi.sub_apply]
    exact continuousOn_tsum_of_bound (fun l => continuousOn_const.mul ((cw l).norm.pow 2))
      (hD.mul_right C) bF
  · simp only [energyPair, Pi.sub_apply]
    refine continuousOn_tsum_of_bound (fun l => Complex.continuous_re.comp_continuousOn
      ((continuousOn_const.sub (adm.continuousOn_B l)).inner (cw l))) (hD.mul_right C)
      fun l r hr => ?_
    obtain ⟨h1, -, -, h4⟩ := hDb r hr l
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul h4 h1 (norm_nonneg _) (D0 l r hr)))
  · simp only [energyPair, Pi.sub_apply]
    refine continuousOn_tsum_of_bound (fun l => Complex.continuous_re.comp_continuousOn
      (continuousOn_const.inner (cw l))) (hX.mul_right C) fun l r hr => ?_
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hDb r hr l).1 (norm_nonneg _)))
  · refine (hD.mul_right C).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
    have := bF l r hr
    rw [abs_of_nonneg (by positivity)] at this
    simpa only [Pi.sub_apply] using this

/-- `energyPair_split` along a solution. -/
theorem pairing_split {nu ρ M T : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) :
    ∀ r ∈ Icc 0 T, energyPair (g0 - viscous nu L z - B L (u r) (u r)) (u r - z) =
      -strain L z (u r - z) - energyPair (residual nu L g0 z) (u r - z) := fun r hr => by
  rw [energyPair_split radius gfinite (sol.1.inX hr) (sol.2 r hr).2.2.1 (sol.2 r hr).1
    (sol.2 r hr).2.1 hz szl rz mz]
  ring

/-- The strain of a finite centre is continuous along the shifted path, as the difference of
the two continuous pairings of `pairing_split`. -/
theorem continuousOn_strain {nu ρ M T : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) :
    ContinuousOn (fun r => strain L z (u r - z)) (Icc 0 T) := by
  obtain ⟨-, -, cN, cR, -⟩ := shift_continuity (X := residual nu L g0 z) radius gfinite
    (FiniteSupport.inX hz) (FiniteSupport.summable hz _) sol (summable_residual radius gfinite hz)
  have pt := pairing_split radius gfinite hz szl rz mz sol
  exact (cN.neg.sub cR).congr fun r hr => by simp only [pt r hr]; ring

/-- Theorem G's step G2, the perturbation identity: for a finite real solenoidal mean-zero
centre `z` and `w = u - z`, `E(w t) + 2 ∫ Q_z(w) = E(w s) - 2 ∫ ⟨r_z, w⟩` on `0 ≤ s ≤ t ≤ T`,
with `r_z = ν A z + B(z, z) - g` and `Q_z = ν D + strain`. -/
theorem perturbation_identity {nu ρ M T : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    energy (u t - z) + 2 * ∫ r in s..t, energyForm nu L z (u r - z) =
      energy (u s - z) - 2 * ∫ r in s..t, energyPair (residual nu L g0 z) (u r - z) := by
  have zX : InX ρ L z := FiniteSupport.inX hz
  have zm : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖ := FiniteSupport.summable hz _
  obtain ⟨-, cD, cN, cR, -⟩ := shift_continuity (X := residual nu L g0 z) radius gfinite zX zm
    sol (summable_residual radius gfinite hz)
  have identity := energy_identity_sub radius gfinite zX zm sol hs hst ht
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have pt := pairing_split radius gfinite hz szl rz mz sol
  have cS := continuousOn_strain radius gfinite hz szl rz mz sol
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → IntervalIntegrable f volume s t :=
    fun hf => (hf.mono ((uIcc_of_le hst).subset.trans sub)).intervalIntegrable
  have eF : ∫ r in s..t, energyForm nu L z (u r - z) =
      nu * (∫ r in s..t, enstrophy L (u r - z)) + ∫ r in s..t, strain L z (u r - z) := by
    have split := intervalIntegral.integral_add ((ii cD).const_mul nu) (ii cS)
    rw [intervalIntegral.integral_const_mul] at split
    exact split
  have eN : ∫ r in s..t, energyPair (g0 - viscous nu L z - B L (u r) (u r)) (u r - z) =
      -(∫ r in s..t, strain L z (u r - z)) -
        ∫ r in s..t, energyPair (residual nu L g0 z) (u r - z) := by
    have split := intervalIntegral.integral_sub (ii cS).neg (ii cR)
    simp only [Pi.neg_apply] at split
    rw [intervalIntegral.integral_neg] at split
    rw [intervalIntegral.integral_congr fun r hr => pt r (sub ((uIcc_of_le hst) ▸ hr))]
    exact split
  rw [eF]
  rw [eN] at identity
  linear_combination identity

/-- The convection cancellation against a finite real solenoidal centre:
`energyPair (B z w) w = 0`, the case `a = z` of `energyPair_B_self`. -/
theorem energyPair_B_centre {ρ : ℝ} {L : Lengths} {s : Finset Mode} {z w : Coeff}
    (radius : 0 < ρ) (hz : FiniteSupport s z) (szl : Solenoidal L z) (hw : InX ρ L w)
    (sw : Solenoidal L w) (rw' : IsReal w) : energyPair (B L z w) w = 0 :=
  energyPair_B_self szl sw rw' (summable_norm_of_inX (L := L) radius.le (FiniteSupport.inX hz))
    (summable_norm_of_inX radius.le hw) (summable_kappa_of_inX radius hw)

/-- The energy identity with the convection cancelled: along a mild solution with constant
forcing, `E(u t) + 2 ν ∫ D(u) = E(u s) + 2 ∫ ⟨g, u⟩` on `0 ≤ s ≤ t ≤ T`. -/
theorem energy_identity_forced {nu ρ M T : ℝ} {L : Lengths} {u0 g0 : Coeff} {u : ℝ → Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    energy (u t) + 2 * nu * ∫ r in s..t, enstrophy L (u r) =
      energy (u s) + 2 * ∫ r in s..t, energyPair g0 (u r) := by
  have pointwise : ∀ r ∈ Icc 0 T, energyPair (g0 - B L (u r) (u r)) (u r) = energyPair g0 (u r) :=
    fun r hr => by
      have hu := sol.1.inX hr
      have nu' := summable_norm_of_inX radius.le hu
      have p0 := summable_pair (summable_norm_of_inX radius.le gfinite) (norm_le_tsum nu')
      have p1 := summable_pair (summable_norm_B radius hu hu) (norm_le_tsum nu')
      have cancel := energyPair_B_self (sol.2 r hr).2.2.1 (sol.2 r hr).2.2.1 (sol.2 r hr).1 nu' nu'
        (summable_kappa_of_inX radius hu)
      rw [energyPair] at cancel
      rw [energyPair, energyPair]
      simp only [Pi.sub_apply, inner_sub_left, Complex.sub_re]
      rw [Summable.tsum_sub p0 p1, cancel, sub_zero]
  rw [energy_identity radius gfinite sol hs hst ht,
    intervalIntegral.integral_congr fun r hr =>
      pointwise r (Icc_subset_Icc hs ht ((uIcc_of_le hst) ▸ hr))]

/-- A field in `ℓ¹` has finite energy. -/
theorem inE_of_summable_norm {z : Coeff} (hz : Summable fun l => ‖z l‖) : InE z :=
  (hz.mul_left (∑' m, ‖z m‖)).of_nonneg_of_le (fun _ => by positivity) fun l => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (norm_le_tsum hz l) (norm_nonneg _)

/-! ### The energy comparison -/

open Lattice Trap

variable {Λ : AddSubgroup Mode}

/-- The integral majorant of the perturbation energy `E(t) = E(u t - z)`: with `Q_z ≥ α E` on
admissible fields and `√E(r_z) ≤ ε`, `E y ≤ E x + ∫_x^y 2 √E cubic α 0 ε (√E)` on
`0 ≤ x ≤ y ≤ T`, and `E` is continuous on `[0, T]`. -/
theorem energy_majorant {nu ρ M T α ε : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (zsupport : Supported Λ z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z) (coercive : Coercive nu L Λ z α)
    (resid : Real.sqrt (energy (residual nu L g0 z)) ≤ ε) :
    ContinuousOn (fun r => energy (u r - z)) (Icc 0 T) ∧
      ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → energy (u y - z) ≤ energy (u x - z) +
        ∫ τ in x..y, 2 * Real.sqrt (energy (u τ - z)) *
          cubic α 0 ε (Real.sqrt (energy (u τ - z))) := by
  have zX : InX ρ L z := FiniteSupport.inX hz
  have zm : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖ := FiniteSupport.summable hz _
  have sres := summable_residual (nu := nu) radius gfinite hz
  obtain ⟨cE, cD, -, cR, hD⟩ := shift_continuity (X := residual nu L g0 z) radius gfinite zX zm
    sol sres
  have cS := continuousOn_strain radius gfinite hz szl rz mz sol
  have cQ : ContinuousOn (fun r => energyForm nu L z (u r - z)) (Icc 0 T) :=
    (cD.const_smul nu).add cS
  have su := solves_supported viscous radius.le sol support fun _ _ => gsupport
  have admissible : ∀ r ∈ Icc 0 T, Admissible Λ L (u r - z) := fun r hr =>
    ⟨(su r hr).sub zsupport, Local.IsReal.sub (sol.2 r hr).1 rz,
      Local.MeanZero.sub (sol.2 r hr).2.1 mz, solenoidal_sub (sol.2 r hr).2.2.1 szl,
      inE_of_inX radius.le ((sol.1.inX hr).sub zX), hD r hr⟩
  refine ⟨cE, fun x y hx hxy hy => ?_⟩
  have sub : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx hy
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → IntervalIntegrable f volume x y :=
    fun hf => (hf.mono ((uIcc_of_le hxy).subset.trans sub)).intervalIntegrable
  have identity := perturbation_identity radius gfinite hz szl rz mz sol hx hxy hy
  have cF : ContinuousOn (fun τ => 2 * Real.sqrt (energy (u τ - z)) *
      cubic α 0 ε (Real.sqrt (energy (u τ - z)))) (Icc 0 T) :=
    (continuous_cubic_sq α 0 ε).comp_continuousOn cE
  have pointwise : ∀ τ ∈ Icc x y, -2 * energyForm nu L z (u τ - z) -
      2 * energyPair (residual nu L g0 z) (u τ - z) ≤
        2 * Real.sqrt (energy (u τ - z)) * cubic α 0 ε (Real.sqrt (energy (u τ - z))) := by
    intro τ hτ
    have adm := admissible τ (sub hτ)
    have lower := coercive _ adm
    have cs := abs_energyPair_le (inE_of_summable_norm sres) adm.2.2.2.2.1
    have E0 := energy_nonneg (u τ - z)
    have root := Real.sq_sqrt E0
    have r0 := Real.sqrt_nonneg (energy (u τ - z))
    have pair : -energyPair (residual nu L g0 z) (u τ - z) ≤ ε * Real.sqrt (energy (u τ - z)) :=
      (neg_le_abs _).trans (cs.trans (mul_le_mul_of_nonneg_right resid r0))
    have expand : 2 * Real.sqrt (energy (u τ - z)) * (ε - α * Real.sqrt (energy (u τ - z))) =
        2 * ε * Real.sqrt (energy (u τ - z)) - 2 * α * energy (u τ - z) := by
      linear_combination (-2 * α) * root
    rw [cubic_zero, expand]
    linarith
  have mono := intervalIntegral.integral_mono_on hxy ((((ii cQ).const_mul (-2)).sub
    ((ii cR).const_mul 2))) (ii cF) pointwise
  rw [intervalIntegral.integral_sub ((ii cQ).const_mul (-2)) ((ii cR).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  linarith

/-- Theorem G's energy leg, decay form: with `Q_z ≥ α E`, `α > 0` and `√E(r_z) ≤ ε`, the
perturbation radius `e = √E(u - z)` obeys `e t ≤ ε/α + (e s - ε/α) e^(-α (t - s))` on
`0 ≤ s ≤ t ≤ T`. It is `Trap.decay_sq`, the case `c = 0` of the cubic comparison. -/
theorem energy_decay {nu ρ M T α ε : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (zsupport : Supported Λ z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z) (coercive : Coercive nu L Λ z α)
    (rate : 0 < α) (resid : Real.sqrt (energy (residual nu L g0 z)) ≤ ε) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Real.sqrt (energy (u t - z)) ≤ ε / α +
      (Real.sqrt (energy (u s - z)) - ε / α) * Real.exp (-(α * (t - s))) := by
  obtain ⟨cE, major⟩ := energy_majorant viscous radius gfinite sol support gsupport zsupport hz
    szl rz mz coercive resid
  have ε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans resid
  have top : s + (t - s) = t := by ring
  have sub : Icc s (s + (t - s)) ⊆ Icc 0 T := by rw [top]; exact Icc_subset_Icc hs ht
  have sb := Majorant.slope_bound_of_integral (continuous_cubic_sq α 0 ε) (cE.mono sub)
    fun x hx y hy => major x y (hs.trans hx.1) hy.1 ((sub ⟨hx.1.trans hy.1, hy.2⟩).2)
  have result := decay_sq rate ε0 (cE.mono sub) sb t ⟨hst, top.ge⟩
  exact result

/-- Theorem G's energy leg, trap form: with `Q_z ≥ α E`, `α > 0`, `√E(r_z) ≤ ε` and the gate
`ε ≤ α δ` (the case `c = 0` of `r + c δ² ≤ a δ`), `√E(u s - z) ≤ δ` gives `√E(u t - z) ≤ δ`
for every `t ∈ [s, T]`. It is `Trap.trap_cubic_sq` with `c = 0`. -/
theorem energy_trap {nu ρ M T α ε δ : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 z : Coeff}
    {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (zsupport : Supported Λ z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z) (coercive : Coercive nu L Λ z α)
    (rate : 0 < α) (resid : Real.sqrt (energy (residual nu L g0 z)) ≤ ε) (positive : 0 < δ)
    (gate : ε ≤ α * δ) {s : ℝ} (hs : 0 ≤ s) (initial : Real.sqrt (energy (u s - z)) ≤ δ) :
    ∀ t ∈ Icc s T, Real.sqrt (energy (u t - z)) ≤ δ := by
  obtain ⟨cE, major⟩ := energy_majorant viscous radius gfinite sol support gsupport zsupport hz
    szl rz mz coercive resid
  have ε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans resid
  have top : s + (T - s) = T := by ring
  have sub : Icc s (s + (T - s)) ⊆ Icc 0 T := by rw [top]; exact Icc_subset_Icc_left hs
  have sb := Majorant.slope_bound_of_integral (continuous_cubic_sq α 0 ε) (cE.mono sub)
    fun x hx y hy => major x y (hs.trans hx.1) hy.1 ((sub ⟨hx.1.trans hy.1, hy.2⟩).2)
  have E0 : energy (u s - z) ≤ δ ^ 2 := by
    rw [← Real.sq_sqrt (energy_nonneg (u s - z))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) initial 2
  have result := trap_cubic_sq (c := 0) (δ' := δ + 1) positive (by linarith) rate.le le_rfl ε0
    (by linarith) (cE.mono sub) E0 fun x hx _ q hq => sb x hx q hq
  intro t ht
  have bound := result t (by rw [top]; exact ht)
  calc Real.sqrt (energy (u t - z)) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt bound
    _ = δ := Real.sqrt_sq positive.le

end Navier.Stokes3Analytic.EnergyIdentity

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.cancelTerm_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.cancelTerm_flip

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_cancelTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_cancelTerm

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.re_inner_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.re_inner_B

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_term_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_term_row

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_self

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.mode_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.mode_energy

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.integral_tsum_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.integral_tsum_of_bound

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_integral_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_integral_of_bound

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.continuousOn_tsum_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.continuousOn_tsum_of_bound

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_norm_of_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_norm_of_inX

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_kappa_of_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_kappa_of_inX

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_norm_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_norm_B

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.FiniteSupport.inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.FiniteSupport.inX

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.FiniteSupport.summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.FiniteSupport.summable

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_pair

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.norm_le_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.norm_le_tsum

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_strain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_strain

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.norm_viscous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.norm_viscous

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.pathIn_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.pathIn_const

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.inE_of_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.inE_of_inX

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.shift_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.shift_majorant

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_identity_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_identity_sub

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.viscous_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.viscous_zero

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_identity

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.abs_energyPair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.abs_energyPair_le

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.summable_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.summable_residual

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energyPair_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energyPair_split

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.shift_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.shift_continuity

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.pairing_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.pairing_split

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.continuousOn_strain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.continuousOn_strain

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.perturbation_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.perturbation_identity

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energyPair_B_centre

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_identity_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_identity_forced

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.inE_of_summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.inE_of_summable_norm

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_majorant

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_decay

/-- info: 'Navier.Stokes3Analytic.EnergyIdentity.energy_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.EnergyIdentity.energy_trap
