import Navier.Stokes3Analytic.Dissipation
import Navier.Stokes3Analytic.Kernel

/-! Integral majorant and square completion for the error against a reference path.

A reference path `v` satisfies the Duhamel identity with source `g - B(v, v) + d`, where the
residual `d` is a hypothesis. The error `e = u - v` of a mild solution `u` then satisfies the
Duhamel identity with source `N = -(B(e, e) + B(e, v) + B(v, e)) - d`. The heat-mass sum gives
`‖e t‖_ρ + ν ∫_s^t Q(e) ≤ ‖e s‖_ρ + ∫_s^t ‖N‖_ρ` in `ℝ≥0∞`; the bilinear estimate and the
termwise completed square `(V + R) |κ| ≤ ν |κ|² + (V + R)² / (4 ν)` bound `‖N‖_ρ` by
`ν Q(e) + polynomial ν D V ε R`. Only after this inference is the finite dissipation term
subtracted, which leaves `R z ≤ R x + ∫_x^z polynomial ν D V ε R`. A continuous residual
envelope `ε(t)` can be evaluated at the integration time to obtain the corresponding Dini
bound. On a lattice carrying `u`, `v` with a kernel bound `C`
(`Kernel.KernelClass`: complex `chi_C`, or real `chi_R` for real fields; a hypothesis supplied
by the Rust certificate) each bilinear term gains `C` and the majorant is
`polynomialC ν C D V ε R`. The fixture is real: `exists_through_fixture_referenceC_real`. -/

namespace Navier.Stokes3Analytic.Error

open Set MeasureTheory Filter Topology Bilinear Mild Local Regularity Dissipation Continuation
open scoped ENNReal

/-! ### Duhamel identities on a substep -/

/-- Coefficientwise Duhamel identity on `[a, b]` with source `f`, from every base time. -/
def Duhamel (nu : ℝ) (L : Lengths) (a b : ℝ) (w f : ℝ → Coeff) : Prop :=
  ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
    w t l = (heat nu (t - s) L l : ℂ) • w s l + ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • f τ l

/-- A mild solution from `0` on `[0, T]` satisfies the Duhamel identity on `[a, b] ⊆ [0, T]`. -/
theorem duhamel_of_mild {nu T a b : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t) (ha : 0 ≤ a) (hb : b ≤ T) :
    Duhamel nu L a b u fun τ => g τ - B L (u τ) (u τ) :=
  fun l _ hs _ ht hst => coeff_restart cg cB eu (ha.trans hs.1) hst (ht.2.trans hb) l

theorem integrable_heat {nu a b s t : ℝ} {L : Lengths} {l : Mode}
    {f : ℝ → EuclideanSpace ℂ (Fin 3)} (cf : ContinuousOn f (Icc a b)) (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) (T : ℝ) :
    IntervalIntegrable (fun τ => (heat nu (T - τ) L l : ℂ) • f τ) volume s t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst]
  exact (Complex.continuous_ofReal.comp (continuous_heat nu L l T)).continuousOn.smul
    (cf.mono (Icc_subset_Icc hs ht))

/-- The error identity with source `B(v, v) - B(u, u) - d`. The reference identity is stated
exactly parallel to `coeff_restart`; the checker supplies only its finite consequences
(F1)/(F2), and the Fourier instantiation of `v` is not supplied. -/
theorem error_duhamel {nu a b : ℝ} {L : Lengths} {g u v d : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc a b))
    (cBu : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc a b))
    (cBv : ∀ l, ContinuousOn (fun s => B L (v s) (v s) l) (Icc a b))
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b))
    (hu : Duhamel nu L a b u fun τ => g τ - B L (u τ) (u τ))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l)) :
    Duhamel nu L a b (u - v) fun τ => B L (v τ) (v τ) - B L (u τ) (u τ) - d τ := by
  intro l s hs t ht hst
  have iu := integrable_heat (nu := nu) (L := L) (l := l) ((cg l).sub (cBu l)) hs.1 hst ht.2 t
  have iv := integrable_heat (nu := nu) (L := L) (l := l)
    (f := fun τ => g τ l - B L (v τ) (v τ) l + d τ l) (((cg l).sub (cBv l)).add (cd l))
    hs.1 hst ht.2 t
  have combine : (∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (u τ) (u τ) l)) -
      (∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l)) =
      ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) •
        (B L (v τ) (v τ) l - B L (u τ) (u τ) l - d τ l) := by
    rw [← intervalIntegral.integral_sub iu iv]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [← smul_sub]
    congr 1
    abel
  have eu := hu l s hs t ht hst
  have ev := reference l s hs t ht hst
  simp only [Pi.sub_apply] at eu ⊢
  rw [eu, ev, smul_sub, ← combine]
  abel

/-- `B(v, v) - B(u, u) = -(B(e, e) + B(e, v) + B(v, e))` with `e = u - v`. -/
theorem B_error {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {u v : Coeff} (su : Solenoidal L u)
    (sv : Solenoidal L v) (fu : InX ρ L u) (fv : InX ρ L v) :
    B L v v - B L u u = -(B L (u - v) (u - v) + B L (u - v) v + B L v (u - v)) := by
  funext l
  have split := B_split radius su sv fu fv fu fv l
  have right := B_sub_right radius (Solenoidal.sub su sv) (fu.sub fv) fu fv l
  have flip : B L v v l - B L u u l = -(B L u u l - B L v v l) := by abel
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  rw [flip, split, ← right]
  abel

/-- Error coefficient identity: `e t l = S(t - s) e s l + ∫_s^t S(t - τ) N τ l` with
`N = -(B(e, e) + B(e, v) + B(v, e)) - d`. -/
theorem coeff_error {nu ρ a b : ℝ} {L : Lengths} {g u v d : ℝ → Coeff} (radius : 0 ≤ ρ)
    (fu : ∀ s ∈ Icc a b, InX ρ L (u s)) (fv : ∀ s ∈ Icc a b, InX ρ L (v s))
    (su : ∀ s ∈ Icc a b, Solenoidal L (u s)) (sv : ∀ s ∈ Icc a b, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc a b))
    (cBu : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc a b))
    (cBv : ∀ l, ContinuousOn (fun s => B L (v s) (v s) l) (Icc a b))
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b))
    (hu : Duhamel nu L a b u fun τ => g τ - B L (u τ) (u τ))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l)) :
    Duhamel nu L a b (u - v) fun τ =>
      -(B L (u τ - v τ) (u τ - v τ) + B L (u τ - v τ) (v τ) + B L (v τ) (u τ - v τ)) - d τ := by
  intro l s hs t ht hst
  rw [error_duhamel cg cBu cBv cd hu reference l s hs t ht hst]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hst] at hτ
  have inside : τ ∈ Icc a b := ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
  simp only [B_error radius (su τ inside) (sv τ inside) (fu τ inside) (fv τ inside)]

/-! ### Heat mass of a Duhamel path -/

/-- Weighted heat-mass inequality for a Duhamel path on `a ≤ s ≤ t ≤ b`:
`‖w t‖_ρ + ν ∫_s^t Q(w) ≤ ‖w s‖_ρ + ∫_s^t ‖f‖_ρ` in `ℝ≥0∞`. -/
theorem duhamel_mass {nu ρ a b : ℝ} {L : Lengths} {w f : ℝ → Coeff} (viscous : 0 ≤ nu)
    (cw : ∀ l, ContinuousOn (fun s => w s l) (Icc a b))
    (cf : ∀ l, ContinuousOn (fun s => f s l) (Icc a b)) (hw : Duhamel nu L a b w f)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    mass ρ L (w t) + ∫⁻ r in Ioc s t, ENNReal.ofReal nu * dissipation ρ L (w r) ≤
      mass ρ L (w s) + ∫⁻ r in Ioc s t, mass ρ L (f r) := by
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  have cn : ∀ l, ContinuousOn (fun τ => ‖f τ l‖) (Icc a b) := fun l => (cf l).norm
  have inequality : ∀ l, ∀ r ∈ Icc s t, ‖w r l‖ ≤ heat nu (r - s) L l * ‖w s l‖ +
      ∫ τ in s..r, heat nu (r - τ) L l * ‖f τ l‖ := by
    intro l r hr
    rw [hw l s ⟨hs, hst.trans ht⟩ r (sub hr) hr.1]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu _ L l).le]
    refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun τ _ => by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu _ L l).le]
  have main := Majorant.heat_mass_sum (ι := Mode) (s := s) (t := t)
    (w := weight ρ L) (a := fun l => nu * ‖kappa L l‖ ^ 2)
    (x := fun l r => ‖w r l‖) (n := fun l r => ‖f r l‖) (S := fun _ => ∅)
    (fun l => (weight_pos ρ L l).le) (fun l => mul_nonneg viscous (sq_nonneg _)) hst
    (fun l => ((cw l).norm).mono sub)
    (fun l => ((cn l).mono (by rw [uIcc_of_le hst]; exact sub)).intervalIntegrable)
    (fun _ => countable_empty)
    (fun l r hr => (cn l).continuousAt
      (Icc_mem_nhds (by linarith [hr.1.1]) (by linarith [hr.1.2])))
    (fun l r _ => norm_nonneg _) inequality
  have rate : ∀ r, ENNReal.ofReal nu * dissipation ρ L (w r) =
      ∑' l, ENNReal.ofReal (weight ρ L l * (nu * ‖kappa L l‖ ^ 2) * ‖w r l‖) := fun r => by
    rw [dissipation, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← ENNReal.ofReal_mul viscous]
    congr 1
    ring
  simp only [rate]
  exact main

/-! ### The source bound and the completed square -/

theorem mass_neg (ρ : ℝ) (L : Lengths) (a : Coeff) : mass ρ L (-a) = mass ρ L a := by
  simp only [mass, Pi.neg_apply, norm_neg]

theorem mass_add_le (ρ : ℝ) (L : Lengths) (a b : Coeff) :
    mass ρ L (a + b) ≤ mass ρ L a + mass ρ L b := by
  have := mass_sub_le ρ L a (-b)
  rwa [sub_neg_eq_add, mass_neg] at this

/-- `‖N‖_ρ ≤ ‖e‖_ρ H(e) + ‖e‖_ρ H(v) + ‖v‖_ρ H(e) + ‖d‖_ρ` in `ℝ≥0∞`. -/
theorem mass_source_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {e v d : Coeff}
    (fe : InX ρ L e) (fv : InX ρ L v) :
    mass ρ L (-(B L e e + B L e v + B L v e) - d) ≤ mass ρ L e * moment ρ L e +
      mass ρ L e * moment ρ L v + mass ρ L v * moment ρ L e + mass ρ L d := by
  refine (mass_sub_le _ _ _ _).trans (add_le_add ?_ le_rfl)
  rw [mass_neg]
  exact (mass_add_le _ _ _ _).trans (add_le_add ((mass_add_le _ _ _ _).trans
    (add_le_add (mass_B_le radius fe) (mass_B_le radius fe))) (mass_B_le radius fv))

/-- Weighted Cauchy-Schwarz: `H(z)² ≤ ‖z‖_ρ Q(z)` in `ℝ≥0∞`, from finite partial sums. -/
theorem moment_sq_le (ρ : ℝ) (L : Lengths) (z : Coeff) :
    moment ρ L z ^ 2 ≤ mass ρ L z * dissipation ρ L z := by
  have bound : ∀ s : Finset Mode,
      (∑ l ∈ s, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖z l‖)) ^ 2 ≤
        mass ρ L z * dissipation ρ L z := by
    intro s
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => moment_term_nonneg ρ L z l,
      ← ENNReal.ofReal_pow (Finset.sum_nonneg fun l _ => moment_term_nonneg ρ L z l)]
    calc ENNReal.ofReal ((∑ l ∈ s, weight ρ L l * ‖kappa L l‖ * ‖z l‖) ^ 2)
        ≤ ENNReal.ofReal ((∑ l ∈ s, weight ρ L l * ‖z l‖) *
            ∑ l ∈ s, weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
            (fun l _ => term_nonneg ρ L z l) (fun l _ => dissipation_term_nonneg ρ L z l)
            fun l _ => le_of_eq (by ring))
      _ = (∑ l ∈ s, ENNReal.ofReal (weight ρ L l * ‖z l‖)) *
            ∑ l ∈ s, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖) := by
          rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun l _ => term_nonneg ρ L z l),
            ENNReal.ofReal_sum_of_nonneg fun l _ => term_nonneg ρ L z l,
            ENNReal.ofReal_sum_of_nonneg fun l _ => dissipation_term_nonneg ρ L z l]
      _ ≤ _ := mul_le_mul' (ENNReal.sum_le_tsum s) (ENNReal.sum_le_tsum s)
  have limit := ((ENNReal.continuous_pow 2).tendsto _).comp
    (ENNReal.summable (f := fun l => ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖z l‖))).hasSum
  exact le_of_tendsto' limit bound

/-- Completed square, termwise: `c H(z) ≤ ν Q(z) + c² / (4 ν) ‖z‖_ρ` in `ℝ≥0∞`. -/
theorem completed_square {nu ρ c : ℝ} {L : Lengths} (viscous : 0 < nu) (hc : 0 ≤ c)
    (z : Coeff) : ENNReal.ofReal c * moment ρ L z ≤
      ENNReal.ofReal nu * dissipation ρ L z + ENNReal.ofReal (c ^ 2 / (4 * nu)) * mass ρ L z := by
  unfold moment dissipation mass
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  have wz := term_nonneg ρ L z l
  set k := ‖kappa L l‖ with k_def
  have q : 0 ≤ c ^ 2 / (4 * nu) := by positivity
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul viscous.le, ← ENNReal.ofReal_mul q,
    ← ENNReal.ofReal_add (mul_nonneg viscous.le (dissipation_term_nonneg ρ L z l))
      (mul_nonneg q wz)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : c * k ≤ nu * k ^ 2 + c ^ 2 / (4 * nu) := by
    have square : nu * k ^ 2 + c ^ 2 / (4 * nu) - c * k = (2 * nu * k - c) ^ 2 / (4 * nu) := by
      field_simp
      ring
    have : 0 ≤ (2 * nu * k - c) ^ 2 / (4 * nu) := by positivity
    linarith
  calc c * (weight ρ L l * k * ‖z l‖) = c * k * (weight ρ L l * ‖z l‖) := by ring
    _ ≤ (nu * k ^ 2 + c ^ 2 / (4 * nu)) * (weight ρ L l * ‖z l‖) :=
        mul_le_mul_of_nonneg_right key wz
    _ = _ := by ring

/-- The source of the error identity is at most `ν Q(e) + polynomial ν D V ε ‖e‖_ρ`. -/
theorem source_le_polynomial {nu ρ V D ε : ℝ} {L : Lengths} {e v d : Coeff} (viscous : 0 < nu)
    (radius : 0 ≤ ρ) (fe : InX ρ L e) (fv : InX ρ L v) (fd : InX ρ L d)
    (velocity : normRho ρ L v ≤ V) (hv : InH ρ L v) (damping : H ρ L v ≤ D)
    (residual : normRho ρ L d ≤ ε) :
    mass ρ L (-(B L e e + B L e v + B L v e) - d) ≤ ENNReal.ofReal nu * dissipation ρ L e +
      ENNReal.ofReal (polynomial nu D V ε (normRho ρ L e)) := by
  set R := normRho ρ L e with R_def
  have R0 : 0 ≤ R := normRho_nonneg _ _ _
  have V0 : 0 ≤ V := (normRho_nonneg _ _ _).trans velocity
  have D0 : 0 ≤ D := (tsum_nonneg (moment_term_nonneg ρ L v)).trans damping
  have ε0 : 0 ≤ ε := (normRho_nonneg _ _ _).trans residual
  have q : 0 ≤ (V + R) ^ 2 / (4 * nu) := by positivity
  have split : polynomial nu D V ε R = ε + D * R + (V + R) ^ 2 / (4 * nu) * R := by
    unfold polynomial
    ring
  have square := completed_square (ρ := ρ) (L := L) viscous (add_nonneg V0 R0) e
  rw [mass_eq fe] at square
  calc mass ρ L (-(B L e e + B L e v + B L v e) - d)
      ≤ mass ρ L e * moment ρ L e + mass ρ L e * moment ρ L v + mass ρ L v * moment ρ L e +
          mass ρ L d := mass_source_le radius fe fv
    _ ≤ ENNReal.ofReal R * moment ρ L e + ENNReal.ofReal R * ENNReal.ofReal D +
          ENNReal.ofReal V * moment ρ L e + ENNReal.ofReal ε := by
        rw [mass_eq fe, mass_eq fv, mass_eq fd, moment_eq hv]
        gcongr
    _ = ENNReal.ofReal (V + R) * moment ρ L e + (ENNReal.ofReal ε +
          ENNReal.ofReal D * ENNReal.ofReal R) := by
        rw [ENNReal.ofReal_add V0 R0]
        ring
    _ ≤ ENNReal.ofReal nu * dissipation ρ L e +
          ENNReal.ofReal ((V + R) ^ 2 / (4 * nu)) * ENNReal.ofReal R +
          (ENNReal.ofReal ε + ENNReal.ofReal D * ENNReal.ofReal R) := add_le_add square le_rfl
    _ = _ := by
        rw [split, ENNReal.ofReal_add (add_nonneg ε0 (mul_nonneg D0 R0)) (mul_nonneg q R0),
          ENNReal.ofReal_add ε0 (mul_nonneg D0 R0), ENNReal.ofReal_mul D0, ENNReal.ofReal_mul q]
        ring

/-! ### The integral majorant on one substep -/

/-- A continuous solenoidal path on `[0, T]` is admissible with a bound from compactness. -/
theorem exists_admissible {ρ T : ℝ} {L : Lengths} {w : ℝ → Coeff} (radius : 0 ≤ ρ)
    (pw : PathIn ρ L T w) (sw : ∀ s ∈ Icc 0 T, Solenoidal L (w s)) :
    ∃ M, Admissible ρ L T M M w w := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pw)
  have bound : ∀ s ∈ Icc 0 T, normRho ρ L (w s) ≤ C := fun s hs => by
    rw [← norm_lift (pw.inX hs)]
    exact hC s hs
  exact ⟨C, radius, pw, pw, sw, bound, bound⟩

/-- The error `‖u - v‖_ρ` of two paths is continuous, by `dist_lift`. -/
theorem continuousOn_error {ρ T : ℝ} {L : Lengths} {u v : ℝ → Coeff} (pu : PathIn ρ L T u)
    (pv : PathIn ρ L T v) : ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) :=
  (continuous_dist.comp_continuousOn
    ((PathIn.continuousOn_lift pu).prodMk (PathIn.continuousOn_lift pv))).congr fun _ hτ =>
      (dist_lift (pu.inX hτ) (pv.inX hτ)).symm

theorem dissipation_sub_le (ρ : ℝ) (L : Lengths) (a b : Coeff) :
    dissipation ρ L (a - b) ≤ dissipation ρ L a + dissipation ρ L b := by
  unfold dissipation
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_add (dissipation_term_nonneg ρ L a l) (dissipation_term_nonneg ρ L b l)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (mul_nonneg (weight_pos ρ L l).le (sq_nonneg _))

theorem aemeasurable_dissipation {ρ T x z : ℝ} {L : Lengths} {w : ℝ → Coeff}
    (cw : ∀ l, ContinuousOn (fun s => w s l) (Icc 0 T)) (hx : 0 ≤ x) (hz : z ≤ T) :
    AEMeasurable (fun r => dissipation ρ L (w r)) (volume.restrict (Ioc x z)) :=
  AEMeasurable.tsum fun l =>
    ((ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (cw l).norm)).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hz))).aemeasurable measurableSet_Ioc

/-- A nonnegative time-dependent source bound `F(t, R(t))` gives an integral majorant
for the error radius `R` whenever that integrand is continuous on the comparison interval. -/
theorem error_integral_majorant_time_of {nu ρ T a b : ℝ} {L : Lengths} {u0 : Coeff}
    {g u v d : ℝ → Coeff} {F : ℝ → ℝ → ℝ} (viscous : 0 < nu) (radius : 0 ≤ ρ) (ha : 0 ≤ a)
    (hb : b ≤ T) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (hF : ContinuousOn (fun τ => F τ (normRho ρ L (u τ - v τ))) (Icc a b))
    (F0 : ∀ τ ∈ Icc a b, ∀ r, 0 ≤ r → 0 ≤ F τ r)
    (source : ∀ r ∈ Icc a b, mass ρ L (-(B L (u r - v r) (u r - v r) + B L (u r - v r) (v r) +
      B L (v r) (u r - v r)) - d r) ≤ ENNReal.ofReal nu * dissipation ρ L (u r - v r) +
        ENNReal.ofReal (F r (normRho ρ L (u r - v r))))
    (finite_u : ∫⁻ r in Ioc a b, dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc a b, dissipation ρ L (v r) ≠ ∞) :
    ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) ∧
      ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, normRho ρ L (u z - v z) ≤ normRho ρ L (u x - v x) +
        ∫ τ in x..z, F τ (normRho ρ L (u τ - v τ)) := by
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have continuous := continuousOn_error pu pv
  refine ⟨continuous, fun x hx z hz => ?_⟩
  obtain ⟨Mu, adm_u⟩ := exists_admissible radius pu su
  obtain ⟨Mv, adm_v⟩ := exists_admissible radius pv sv
  have cu := PathIn.continuousOn_coeff pu
  have cv := PathIn.continuousOn_coeff pv
  have cBu : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc a b) := fun l =>
    (adm_u.continuousOn_B l).mono sub
  have cBv : ∀ l, ContinuousOn (fun s => B L (v s) (v s) l) (Icc a b) := fun l =>
    (adm_v.continuousOn_B l).mono sub
  have he := error_duhamel (fun l => (cg l).mono sub) cBu cBv cd
    (duhamel_of_mild cg adm_u.continuousOn_B eu ha hb) reference
  have heat := duhamel_mass (ρ := ρ) viscous.le (fun l => ((cu l).sub (cv l)).mono sub)
    (fun l => ((cBv l).sub (cBu l)).sub (cd l)) he hx.1 hz.1 hz.2
  have hxz : Ioc x z ⊆ Ioc a b := Ioc_subset_Ioc hx.1 hz.2
  have subxz : Icc x z ⊆ Icc a b := Icc_subset_Icc hx.1 hz.2
  have pointwise : ∀ r ∈ Ioc x z,
      mass ρ L (B L (v r) (v r) - B L (u r) (u r) - d r) ≤ ENNReal.ofReal nu *
        dissipation ρ L (u r - v r) + ENNReal.ofReal (F r (normRho ρ L (u r - v r))) := by
    intro r hr
    have inside := subxz (Ioc_subset_Icc_self hr)
    have hr0 := sub inside
    rw [B_error radius (su r hr0) (sv r hr0) (pu.inX hr0) (pv.inX hr0)]
    exact source r inside
  have cuv : ∀ l, ContinuousOn (fun s => (u - v) s l) (Icc 0 T) := fun l => (cu l).sub (cv l)
  have meas : AEMeasurable (fun r => ENNReal.ofReal nu * dissipation ρ L (u r - v r))
      (volume.restrict (Ioc x z)) :=
    (aemeasurable_dissipation cuv (ha.trans hx.1) (hz.2.trans hb)).const_mul _
  have finite : ∫⁻ r in Ioc x z, ENNReal.ofReal nu * dissipation ρ L (u r - v r) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨finite_u, finite_v⟩) ?_)
    calc ∫⁻ r in Ioc x z, dissipation ρ L (u r - v r)
        ≤ ∫⁻ r in Ioc x z, (dissipation ρ L (u r) + dissipation ρ L (v r)) :=
          lintegral_mono fun r => dissipation_sub_le _ _ _ _
      _ = (∫⁻ r in Ioc x z, dissipation ρ L (u r)) + ∫⁻ r in Ioc x z, dissipation ρ L (v r) :=
          lintegral_add_left' (aemeasurable_dissipation cu (ha.trans hx.1) (hz.2.trans hb)) _
      _ ≤ _ := add_le_add (lintegral_mono_set (μ := volume) hxz)
            (lintegral_mono_set (μ := volume) hxz)
  have P0 : ∀ τ ∈ Icc x z, 0 ≤ F τ (normRho ρ L (u τ - v τ)) := fun τ hτ =>
    F0 τ (subxz hτ) _ (normRho_nonneg ρ L _)
  have cP := hF.mono subxz
  have lift : ∫⁻ r in Ioc x z, ENNReal.ofReal (F r (normRho ρ L (u r - v r))) =
      ENNReal.ofReal (∫ τ in x..z, F τ (normRho ρ L (u τ - v τ))) := by
    rw [intervalIntegral.integral_of_le hz.1]
    exact (ofReal_integral_eq_lintegral_ofReal
      (cP.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr => P0 r (Ioc_subset_Icc_self hr)))).symm
  have chain : mass ρ L (u z - v z) + ∫⁻ r in Ioc x z, ENNReal.ofReal nu *
        dissipation ρ L (u r - v r) ≤
      (mass ρ L (u x - v x) + ∫⁻ r in Ioc x z,
        ENNReal.ofReal (F r (normRho ρ L (u r - v r)))) +
        ∫⁻ r in Ioc x z, ENNReal.ofReal nu * dissipation ρ L (u r - v r) := by
    refine heat.trans ?_
    calc mass ρ L (u x - v x) + ∫⁻ r in Ioc x z, mass ρ L (B L (v r) (v r) - B L (u r) (u r) - d r)
        ≤ mass ρ L (u x - v x) + ∫⁻ r in Ioc x z, (ENNReal.ofReal nu *
            dissipation ρ L (u r - v r) +
              ENNReal.ofReal (F r (normRho ρ L (u r - v r)))) :=
          add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioc pointwise)
      _ = _ := by
          rw [lintegral_add_left' meas]
          ring
  have cancel := (ENNReal.add_le_add_iff_right finite).mp chain
  have xT := sub hx
  have zT := sub ⟨hx.1.trans hz.1, hz.2⟩
  have integral_nonneg := intervalIntegral.integral_nonneg (μ := volume) hz.1 P0
  rw [lift, mass_eq ((pu.inX zT).sub (pv.inX zT)), mass_eq ((pu.inX xT).sub (pv.inX xT)),
    ← ENNReal.ofReal_add (normRho_nonneg _ _ _) integral_nonneg] at cancel
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (normRho_nonneg _ _ _) integral_nonneg)).mp cancel

/-- The error integral majorant for any continuous nonnegative `F` dominating the source:
`mass N ≤ ofReal ν Q(e) + ofReal (F R)` on `[a, b]` gives `R z ≤ R x + ∫_x^z F (R τ)`. -/
theorem error_integral_majorant_of {nu ρ T a b : ℝ} {L : Lengths} {u0 : Coeff}
    {g u v d : ℝ → Coeff} {F : ℝ → ℝ} (viscous : 0 < nu) (radius : 0 ≤ ρ) (ha : 0 ≤ a)
    (hb : b ≤ T) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (hF : Continuous F) (F0 : ∀ r, 0 ≤ r → 0 ≤ F r)
    (source : ∀ r ∈ Icc a b, mass ρ L (-(B L (u r - v r) (u r - v r) + B L (u r - v r) (v r) +
      B L (v r) (u r - v r)) - d r) ≤ ENNReal.ofReal nu * dissipation ρ L (u r - v r) +
        ENNReal.ofReal (F (normRho ρ L (u r - v r))))
    (finite_u : ∫⁻ r in Ioc a b, dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc a b, dissipation ρ L (v r) ≠ ∞) :
    ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) ∧
      ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, normRho ρ L (u z - v z) ≤ normRho ρ L (u x - v x) +
        ∫ τ in x..z, F (normRho ρ L (u τ - v τ)) :=
  error_integral_majorant_time_of (F := fun _ r => F r) viscous radius ha hb pu pv su sv cg eu cd
    reference (hF.comp_continuousOn ((continuousOn_error pu pv).mono (Icc_subset_Icc ha hb)))
    (fun _ _ => F0) source finite_u finite_v

/-- Integral majorant using a continuous time-dependent bound `ε(t)` for the residual mass. -/
theorem error_integral_majorant_time_residual {nu ρ T a b V D : ℝ} {L : Lengths} {u0 : Coeff}
    {g u v d : ℝ → Coeff} {ε : ℝ → ℝ} (viscous : 0 < nu) (radius : 0 ≤ ρ) (ha : 0 ≤ a)
    (hb : b ≤ T) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b)) (fd : ∀ s ∈ Icc a b, InX ρ L (d s))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (velocity : ∀ s ∈ Icc a b, normRho ρ L (v s) ≤ V) (hv : ∀ s ∈ Icc a b, InH ρ L (v s))
    (damping : ∀ s ∈ Icc a b, H ρ L (v s) ≤ D) (ε_cont : ContinuousOn ε (Icc a b))
    (residual : ∀ s ∈ Icc a b, normRho ρ L (d s) ≤ ε s)
    (finite_u : ∫⁻ r in Ioc a b, dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc a b, dissipation ρ L (v r) ≠ ∞) :
    ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) ∧
      ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, normRho ρ L (u z - v z) ≤ normRho ρ L (u x - v x) +
        ∫ τ in x..z, polynomial nu D V (ε τ) (normRho ρ L (u τ - v τ)) := by
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have continuous := (continuousOn_error pu pv).mono sub
  refine error_integral_majorant_time_of (F := fun t r => polynomial nu D V (ε t) r)
    viscous radius ha hb pu pv su sv cg eu cd reference ?_ ?_ ?_ finite_u finite_v
  · unfold polynomial
    fun_prop
  · intro t ht r r0
    have D0 : 0 ≤ D := (tsum_nonneg (moment_term_nonneg ρ L (v t))).trans (damping t ht)
    have ε0 : 0 ≤ ε t := (normRho_nonneg _ _ _).trans (residual t ht)
    unfold polynomial
    exact add_nonneg ε0 (mul_nonneg (add_nonneg D0 (by positivity)) r0)
  · intro r inside
    have hr0 := sub inside
    exact source_le_polynomial viscous radius ((pu.inX hr0).sub (pv.inX hr0)) (pv.inX hr0)
      (fd r inside) (velocity r inside) (hv r inside) (damping r inside) (residual r inside)

/-- For a mild solution `u` on `[0, T]` and a reference path `v` with
residual `d` on `[a, b] ⊆ [0, T]`, with `‖v‖_ρ ≤ V`, `H(v) ≤ D`, `‖d‖_ρ ≤ ε` and finite
integrated dissipation of `u` and `v`, the error `R = ‖u - v‖_ρ` is continuous and satisfies
`R z ≤ R x + ∫_x^z polynomial ν D V ε R` for `a ≤ x ≤ z ≤ b`. -/
theorem error_integral_majorant {nu ρ T a b V D ε : ℝ} {L : Lengths} {u0 : Coeff}
    {g u v d : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (ha : 0 ≤ a) (hb : b ≤ T)
    (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b)) (fd : ∀ s ∈ Icc a b, InX ρ L (d s))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (velocity : ∀ s ∈ Icc a b, normRho ρ L (v s) ≤ V) (hv : ∀ s ∈ Icc a b, InH ρ L (v s))
    (damping : ∀ s ∈ Icc a b, H ρ L (v s) ≤ D) (residual : ∀ s ∈ Icc a b, normRho ρ L (d s) ≤ ε)
    (finite_u : ∫⁻ r in Ioc a b, dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc a b, dissipation ρ L (v r) ≠ ∞) :
    ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) ∧
      ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, normRho ρ L (u z - v z) ≤ normRho ρ L (u x - v x) +
        ∫ τ in x..z, polynomial nu D V ε (normRho ρ L (u τ - v τ)) :=
  error_integral_majorant_time_residual (ε := fun _ => ε) viscous radius ha hb pu pv su sv cg
    eu cd fd reference velocity hv damping continuousOn_const residual finite_u finite_v

/-- At zero analytic radius the right Dini slope of the matched mild/reference error is
bounded by `polynomial ν D V (ε t) R(t)` on `[0, T)`. The continuous residual envelope is
nonnegative on `[0, T]` by its domination of the residual norm. -/
theorem dini_of_reference_time_residual {nu T V D : ℝ} {L : Lengths} {u0 : Coeff}
    {g u v d : ℝ → Coeff} {ε : ℝ → ℝ} (viscous : 0 < nu)
    (pu : PathIn 0 L T u) (pv : PathIn 0 L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc 0 T)) (fd : ∀ s ∈ Icc 0 T, InX 0 L (d s))
    (reference : ∀ l, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (velocity : ∀ s ∈ Icc 0 T, normRho 0 L (v s) ≤ V) (hv : ∀ s ∈ Icc 0 T, InH 0 L (v s))
    (damping : ∀ s ∈ Icc 0 T, H 0 L (v s) ≤ D) (ε_cont : ContinuousOn ε (Icc 0 T))
    (residual : ∀ s ∈ Icc 0 T, normRho 0 L (d s) ≤ ε s)
    (finite_u : ∫⁻ r in Ioc 0 T, dissipation 0 L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc 0 T, dissipation 0 L (v r) ≠ ∞) :
    let R := fun t => normRho 0 L (u t - v t)
    ContinuousOn R (Icc 0 T) ∧ ∀ t ∈ Ico 0 T, ∀ q, polynomial nu D V (ε t) (R t) < q →
      ∃ᶠ z in 𝓝[>] t, slope R t z < q := by
  dsimp only
  obtain ⟨continuous, majorant⟩ := error_integral_majorant_time_residual viscous
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl T) pu pv su sv cg eu cd fd reference
    velocity hv damping ε_cont residual finite_u finite_v
  refine ⟨continuous, Majorant.slope_bound_of_integral_time ?_ majorant⟩
  unfold polynomial
  fun_prop

/-- One substep from a rational contract: the analytic hypotheses of `error_integral_majorant`
on `[t₀, t₀ + h]`, `R t₀ ≤ r₀` and the finite checks give `R ≤ b` on the substep and
`R (t₀ + h) ≤ r₁`. -/
theorem error_barrier {nu : ℚ} (c : SubstepContract nu) {ρ T t₀ : ℝ} {L : Lengths}
    {u0 : Coeff} {g u v d : ℝ → Coeff} (radius : 0 ≤ ρ) (ha : 0 ≤ t₀) (hb : t₀ + c.h ≤ T)
    (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc t₀ (t₀ + c.h)))
    (fd : ∀ s ∈ Icc t₀ (t₀ + c.h), InX ρ L (d s))
    (reference : ∀ l, ∀ s ∈ Icc t₀ (t₀ + c.h), ∀ t ∈ Icc t₀ (t₀ + c.h), s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (velocity : ∀ s ∈ Icc t₀ (t₀ + c.h), normRho ρ L (v s) ≤ c.V)
    (hv : ∀ s ∈ Icc t₀ (t₀ + c.h), InH ρ L (v s))
    (damping : ∀ s ∈ Icc t₀ (t₀ + c.h), H ρ L (v s) ≤ c.D)
    (residual : ∀ s ∈ Icc t₀ (t₀ + c.h), normRho ρ L (d s) ≤ c.ε)
    (finite_u : ∫⁻ r in Ioc t₀ (t₀ + c.h), dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc t₀ (t₀ + c.h), dissipation ρ L (v r) ≠ ∞)
    (initial : normRho ρ L (u t₀ - v t₀) ≤ c.r₀) :
    (∀ x ∈ Icc t₀ (t₀ + c.h), normRho ρ L (u x - v x) ≤ c.b) ∧
      normRho ρ L (u (t₀ + c.h) - v (t₀ + c.h)) ≤ c.r₁ := by
  have viscous : (0 : ℝ) < nu := by exact_mod_cast c.viscous
  obtain ⟨continuous, majorant⟩ := error_integral_majorant viscous radius ha hb pu pv su sv cg
    eu cd fd reference velocity hv damping residual finite_u finite_v
  have checks := substep_real c
  exact Majorant.barrier_comparison_of_integral viscous (by exact_mod_cast c.damping_nonneg)
    (by exact_mod_cast c.velocity_nonneg) (by exact_mod_cast c.residual_nonneg)
    (by exact_mod_cast c.radius_nonneg) (by exact_mod_cast c.step_nonneg)
    (continuous.mono (Icc_subset_Icc ha hb)) initial majorant checks.1 checks.2

/-! ### Finite dissipation of partial solutions -/

theorem setLIntegral_shift (f : ℝ → ℝ≥0∞) (a h : ℝ) :
    ∫⁻ r in Ioc a (a + h), f r = ∫⁻ r in Ioc 0 h, f (r + a) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (μ := volume) ((Ioc a (a + h)).indicator f) a]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioc 0 h
  · rw [indicator_of_mem hr, indicator_of_mem (show r + a ∈ Ioc a (a + h) from
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)]
  · rw [indicator_of_notMem hr, indicator_of_notMem fun mem : r + a ∈ Ioc a (a + h) =>
      hr ⟨by linarith [mem.1], by linarith [mem.2]⟩]

/-- A solution on `[0, T]` has finite integrated dissipation: Lemma M2 applies on translated
pieces short enough for (C4) with radius `M + 1`. -/
theorem dissipation_finite {nu ρ T M G : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (source : ForcingPath ρ L T G g)
    (sol : Gluing.Solves nu ρ L M u0 g T u) : ∫⁻ r in Ioc 0 T, dissipation ρ L (u r) ≠ ∞ := by
  rcases le_or_gt T 0 with nonpos | positive
  · rw [Ioc_eq_empty (not_lt.mpr nonpos), Measure.restrict_empty, lintegral_zero_measure]
    exact ENNReal.zero_ne_top
  have M0 : 0 ≤ M := (normRho_nonneg _ _ _).trans (sol.2 0 ⟨le_rfl, positive.le⟩).2.2.2.1
  have G0 : 0 ≤ G := (normRho_nonneg _ _ _).trans (source.bound 0 ⟨le_rfl, positive.le⟩)
  set η := 1 / (4 * (M + 1) ^ 2) with η_def
  have hη : 0 < η := by positivity
  set δ₁ := Real.exp 1 * nu * η ^ 2 / 2 with δ₁_def
  have hδ₁ : 0 < δ₁ := by positivity
  have Jδ₁ : J nu δ₁ = η := by
    unfold J
    rw [show 2 * δ₁ / (Real.exp 1 * nu) = η ^ 2 by
      rw [δ₁_def]
      field_simp]
    exact Real.sqrt_sq hη.le
  set δ₀ := min δ₁ (1 / (2 * (G + 1))) with δ₀_def
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by positivity)
  set N := ⌈T / δ₀⌉₊ with N_def
  have N_real : (0 : ℝ) < N := by exact_mod_cast Nat.ceil_pos.mpr (div_pos positive hδ₀)
  set h := T / N with h_def
  have hh : 0 < h := div_pos positive N_real
  have NT : (N : ℝ) * h = T := by
    rw [h_def]
    field_simp
  have h_le : h ≤ δ₀ := by
    have ceil := Nat.le_ceil (T / δ₀)
    rw [div_le_iff₀ hδ₀] at ceil
    rw [h_def, div_le_iff₀ N_real]
    linarith
  have piece : ∀ a, 0 ≤ a → a + h ≤ T → ∫⁻ r in Ioc a (a + h), dissipation ρ L (u r) ≠ ∞ := by
    intro a ha fit
    have inside : MapsTo (fun s => s + a) (Icc 0 h) (Icc 0 T) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have pw : PathIn ρ L h (Gluing.translate a u) := by
      obtain ⟨y, cy, ey⟩ := sol.1
      exact ⟨fun s => y (s + a), cy.comp (continuous_add_const a).continuousOn inside,
        fun s hs => ey _ (inside hs)⟩
    have sub : Icc 0 (a + h) ⊆ Icc 0 T := Icc_subset_Icc le_rfl fit
    have adm : Admissible ρ L (a + h) M M u u :=
      ⟨radius, PathIn.mono sol.1 fit, PathIn.mono sol.1 fit,
        fun s hs => (sol.2 s (sub hs)).2.2.1, fun s hs => (sol.2 s (sub hs)).2.2.2.1,
        fun s hs => (sol.2 s (sub hs)).2.2.2.1⟩
    have restart := Gluing.restart_identity ha (Gluing.forcingPath_mono source fit) adm
      fun t ht => (sol.2 t (sub ht)).2.2.2.2
    have ew : ∀ t ∈ Icc 0 h, Gluing.translate a u t =
        mild nu L (u a) (Gluing.translate a g) (Gluing.translate a u) t := by
      intro t ht
      have shift := Gluing.mild_translate nu L a (u a) g u (t + a)
      rw [add_sub_cancel_right] at shift
      rw [shift]
      exact restart (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have mem : a ∈ Icc 0 T := ⟨ha, by linarith⟩
    obtain ⟨ra, ma, sa, ba, -⟩ := sol.2 a mem
    have J_le : J nu h ≤ η := Jδ₁ ▸ J_mono viscous (h_le.trans (min_le_left _ _))
    have hG : h * G ≤ 1 / 2 := by
      calc h * G ≤ 1 / (2 * (G + 1)) * G :=
            mul_le_mul_of_nonneg_right (h_le.trans (min_le_right _ _)) G0
        _ ≤ 1 / 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
            linarith
    have q1 : η * (M + 1) ^ 2 = 1 / 4 := by
      rw [η_def]
      field_simp
    have q2 : 2 * (M + 1) * η ≤ 1 / 2 := by
      rw [η_def, show 2 * (M + 1) * (1 / (4 * (M + 1) ^ 2)) = 1 / (2 * (M + 1)) by
        field_simp
        ring]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have selfMap : normRho ρ L (u a) + h * G + J nu h * (M + 1) ^ 2 ≤ M + 1 := by
      have := mul_le_mul_of_nonneg_right J_le (sq_nonneg (M + 1))
      linarith
    have contraction : 2 * (M + 1) * J nu h < 1 := by
      have := mul_le_mul_of_nonneg_left J_le (by positivity : (0 : ℝ) ≤ 2 * (M + 1))
      linarith
    let p : Problem := ⟨nu, ρ, h, M + 1, G, L, u a, Gluing.translate a g, viscous, radius, hh,
      sol.1.inX mem, ra, ma, sa, Gluing.forcingPath_translate source ha fit, selfMap,
      contraction⟩
    have bound := (dissipation_integrated_of_solves p le_rfl pw
      (fun s hs => (sol.2 (s + a) (inside hs)).2.2.1) ew).1
    rw [setLIntegral_shift]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound
  have total : ∀ j ≤ N, ∫⁻ r in Ioc 0 (j * h), dissipation ρ L (u r) ≠ ∞ := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
    | succ j ih =>
      intro hj
      have step : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by
        push_cast
        ring
      have cast : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
      have fit : (j : ℝ) * h + h ≤ T := by
        rw [← step, ← NT]
        exact mul_le_mul_of_nonneg_right cast hh.le
      have j0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
      rw [step, ← Ioc_union_Ioc_eq_Ioc j0 (by linarith)]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ih (by omega), piece _ j0 fit⟩)
        (lintegral_union_le _ _ _)
  have := total N le_rfl
  rwa [NT] at this

/-! ### The restart chain without a Dini hypothesis -/

/-- The `dini` obligation of `Gluing.restart_schema_of_chain` from a reference path with
per-substep residuals `d i` and bounds `(V_i, D_i, ε_i)`, so that `d` may jump at substep
boundaries: for every partial solution on `[0, T']`, `T' ≤ T`, the
error is continuous on `[0, T']` and has the Dini slope bound before `T'`. -/
theorem dini_of_reference {nu ρ T T' M G : ℝ} {m : ℕ} {L : Lengths} {u0 : Coeff}
    {g u v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : Chain nu m) (viscous : 0 < nu) (radius : 0 ≤ ρ)
    (start : c.time 0 = 0) (source : ForcingPath ρ L T G g) (pv : PathIn ρ L T v)
    (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (order : T' ≤ T) (sol : Gluing.Solves nu ρ L M u0 g T' u) :
    ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 T') ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < T' → ∀ q,
        polynomial nu (c.step i).D (c.step i).V (c.step i).ε (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q := by
  have pv' := PathIn.mono pv order
  have sv' : ∀ s ∈ Icc 0 T', Solenoidal L (v s) := fun s hs => sv s ⟨hs.1, hs.2.trans order⟩
  have cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T') := fun l =>
    PathIn.continuousOn_coeff (PathIn.mono source.path order) l
  have finite_u := dissipation_finite viscous radius (Gluing.forcingPath_mono source order) sol
  have continuous := continuousOn_error sol.1 pv'
  refine ⟨continuous, Majorant.Chain.slope_before_of_integral c (by rw [start]; exact continuous)
    fun i hi => ?_⟩
  have a0 : 0 ≤ c.time i := start ▸ c.time_mono (Nat.zero_le i) hi.le
  have sub : Icc (c.time i) (min (c.time i + (c.step i).h) T') ⊆
      Icc (c.time i) (c.time i + (c.step i).h) := Icc_subset_Icc le_rfl (min_le_left _ _)
  exact (error_integral_majorant viscous radius a0 (min_le_right _ _) sol.1 pv'
    (fun s hs => (sol.2 s hs).2.2.1) sv' cg (fun t ht => (sol.2 t ht).2.2.2.2)
    (fun l => (cd i hi l).mono sub) (fun s hs => fd i hi s (sub hs))
    (fun l s hs t ht hst => reference i hi l s (sub hs) t (sub ht) hst)
    (fun s hs => velocity i hi s (sub hs)) (fun s hs => hv i hi s (sub hs))
    (fun s hs => damping i hi s (sub hs)) (fun s hs => residual i hi s (sub hs))
    (ne_top_of_le_ne_top finite_u
      (lintegral_mono_set (μ := volume) (Ioc_subset_Ioc a0 (min_le_right _ _))))
    (ne_top_of_le_ne_top (finite_v i hi)
      (lintegral_mono_set (μ := volume) (Ioc_subset_Ioc le_rfl (min_le_left _ _))))).2

/-- The fixture on `[0, 1/5]` from a chain and a reference path, with no Dini hypothesis: the
analytic inputs are the reference identity with residual `d` and the per-substep bounds. -/
theorem exists_through_fixture_reference {ρ : ℝ} {m : ℕ} {L : Lengths} {u0 : Coeff}
    {g v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : Chain (1/20) m) (radius : 0 ≤ ρ) (finite : InX ρ L u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5) (pv : PathIn ρ L (1/5) v)
    (sv : ∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (v s))
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat (1/20) (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat (1/20) (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r) :
    ∃ u, Gluing.Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn ρ L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) →
        ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t :=
  Gluing.exists_through_fixture_chain c radius finite real mean solenoidal initial source start
    finish (fun i hi x hx => pv.inX (by simpa [start, finish] using c.substep_subset hi hx))
    velocity check initial_error fun k _ below _ sol =>
      dini_of_reference c (by norm_num) radius start source pv sv cd fd reference velocity hv
        damping residual finite_v (by
          have : (k : ℝ) ≤ 100 := by exact_mod_cast below.le
          linarith) sol

/-! ### With the convection kernel factor

On a lattice `Λ` carrying `u` and `v`, with `u`, `v` mean-zero (and real, for the real
class), a kernel bound `C` of class `k` on the nonzero modes of `Λ`
(`Kernel.KernelClass.mass_B_le`) scales each of the three bilinear terms of the source by `C`;
the completed square with `c = C (V + R)` gives `polynomialC`. The kernel bound is a hypothesis
`hC`: the Rust convection certificate of that class supplies it. At `C = 1` it holds by
`Kernel.KernelClass.chi_le_one`, and the theorems above are the unit case. -/

/-- `mass_source_le` with the kernel factor `C`. -/
theorem mass_source_le_kernel (k : Kernel.KernelClass) {ρ C : ℝ} (radius : 0 ≤ ρ) {L : Lengths}
    {Λ : AddSubgroup Mode} {e v d : Coeff} (fe : InX ρ L e) (fv : InX ρ L v) (se : Solenoidal L e)
    (sv : Solenoidal L v) (me : MeanZero e) (mv : MeanZero v) (pe : Lattice.Supported Λ e)
    (pv : Lattice.Supported Λ v) (ke : k.Admits e) (kv : k.Admits v) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ C) :
    mass ρ L (-(B L e e + B L e v + B L v e) - d) ≤
      ENNReal.ofReal C * mass ρ L e * moment ρ L e + ENNReal.ofReal C * mass ρ L e * moment ρ L v +
        ENNReal.ofReal C * mass ρ L v * moment ρ L e + mass ρ L d := by
  refine (mass_sub_le _ _ _ _).trans (add_le_add ?_ le_rfl)
  rw [mass_neg]
  exact (mass_add_le _ _ _ _).trans (add_le_add ((mass_add_le _ _ _ _).trans
    (add_le_add (k.mass_B_le radius se me pe pe fe ke factor hC)
      (k.mass_B_le radius se me pe pv fe kv factor hC)))
    (k.mass_B_le radius sv mv pv pe fv ke factor hC))

/-- `source_le_polynomial` with the kernel factor `C`:
`mass N ≤ ν Q(e) + polynomialC ν C D V ε R`. -/
theorem source_le_polynomialC (k : Kernel.KernelClass) {nu ρ C V D ε : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} {e v d : Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (fe : InX ρ L e)
    (fv : InX ρ L v)
    (fd : InX ρ L d) (se : Solenoidal L e) (sv : Solenoidal L v) (me : MeanZero e)
    (mv : MeanZero v) (pe : Lattice.Supported Λ e) (pv : Lattice.Supported Λ v)
    (ke : k.Admits e) (kv : k.Admits v) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ C)
    (velocity : normRho ρ L v ≤ V) (hv : InH ρ L v) (damping : H ρ L v ≤ D)
    (residual : normRho ρ L d ≤ ε) :
    mass ρ L (-(B L e e + B L e v + B L v e) - d) ≤ ENNReal.ofReal nu * dissipation ρ L e +
      ENNReal.ofReal (polynomialC nu C D V ε (normRho ρ L e)) := by
  set R := normRho ρ L e with R_def
  have R0 : 0 ≤ R := normRho_nonneg _ _ _
  have V0 : 0 ≤ V := (normRho_nonneg _ _ _).trans velocity
  have D0 : 0 ≤ D := (tsum_nonneg (moment_term_nonneg ρ L v)).trans damping
  have ε0 : 0 ≤ ε := (normRho_nonneg _ _ _).trans residual
  have c0 : 0 ≤ C * (V + R) := mul_nonneg factor (add_nonneg V0 R0)
  have CD0 : 0 ≤ C * D := mul_nonneg factor D0
  have q : 0 ≤ (C * (V + R)) ^ 2 / (4 * nu) := by positivity
  have split : polynomialC nu C D V ε R = ε + C * D * R + (C * (V + R)) ^ 2 / (4 * nu) * R := by
    unfold polynomialC
    ring
  have square := completed_square (ρ := ρ) (L := L) viscous c0 e
  rw [mass_eq fe] at square
  calc mass ρ L (-(B L e e + B L e v + B L v e) - d)
      ≤ ENNReal.ofReal C * mass ρ L e * moment ρ L e +
          ENNReal.ofReal C * mass ρ L e * moment ρ L v +
          ENNReal.ofReal C * mass ρ L v * moment ρ L e + mass ρ L d :=
        mass_source_le_kernel k radius fe fv se sv me mv pe pv ke kv factor hC
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal R * moment ρ L e +
          ENNReal.ofReal C * ENNReal.ofReal R * ENNReal.ofReal D +
          ENNReal.ofReal C * ENNReal.ofReal V * moment ρ L e + ENNReal.ofReal ε := by
        rw [mass_eq fe, mass_eq fv, mass_eq fd, moment_eq hv]
        gcongr
    _ = ENNReal.ofReal (C * (V + R)) * moment ρ L e + (ENNReal.ofReal ε +
          ENNReal.ofReal (C * D) * ENNReal.ofReal R) := by
        rw [ENNReal.ofReal_mul factor, ENNReal.ofReal_mul factor, ENNReal.ofReal_add V0 R0]
        ring
    _ ≤ ENNReal.ofReal nu * dissipation ρ L e +
          ENNReal.ofReal ((C * (V + R)) ^ 2 / (4 * nu)) * ENNReal.ofReal R +
          (ENNReal.ofReal ε + ENNReal.ofReal (C * D) * ENNReal.ofReal R) :=
        add_le_add square le_rfl
    _ = _ := by
        rw [split, ENNReal.ofReal_add (add_nonneg ε0 (mul_nonneg CD0 R0)) (mul_nonneg q R0),
          ENNReal.ofReal_add ε0 (mul_nonneg CD0 R0), ENNReal.ofReal_mul CD0,
          ENNReal.ofReal_mul q]
        ring

/-- `error_integral_majorant` with the kernel factor `C`: under the lattice support and zero
mean of `u` and `v` on `[a, b]` and the kernel bound `hC`,
`R z ≤ R x + ∫_x^z polynomialC ν C D V ε R`. -/
theorem error_integral_majorantC (k : Kernel.KernelClass) {nu ρ T a b C V D ε : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} {u0 : Coeff} {g u v d : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ)
    (ha : 0 ≤ a)
    (hb : b ≤ T) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc a b)) (fd : ∀ s ∈ Icc a b, InX ρ L (d s))
    (reference : ∀ l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (mu : ∀ s ∈ Icc a b, MeanZero (u s)) (mv : ∀ s ∈ Icc a b, MeanZero (v s))
    (lu : ∀ s ∈ Icc a b, Lattice.Supported Λ (u s)) (lv : ∀ s ∈ Icc a b, Lattice.Supported Λ (v s))
    (ku : ∀ s ∈ Icc a b, k.Admits (u s)) (kv : ∀ s ∈ Icc a b, k.Admits (v s)) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ C)
    (velocity : ∀ s ∈ Icc a b, normRho ρ L (v s) ≤ V) (hv : ∀ s ∈ Icc a b, InH ρ L (v s))
    (damping : ∀ s ∈ Icc a b, H ρ L (v s) ≤ D) (residual : ∀ s ∈ Icc a b, normRho ρ L (d s) ≤ ε)
    (finite_u : ∫⁻ r in Ioc a b, dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc a b, dissipation ρ L (v r) ≠ ∞) :
    ContinuousOn (fun τ => normRho ρ L (u τ - v τ)) (Icc 0 T) ∧
      ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, normRho ρ L (u z - v z) ≤ normRho ρ L (u x - v x) +
        ∫ τ in x..z, polynomialC nu C D V ε (normRho ρ L (u τ - v τ)) := by
  refine ⟨continuousOn_error pu pv, fun x hx z hz => ?_⟩
  have V0 : 0 ≤ V := (normRho_nonneg _ _ _).trans (velocity x hx)
  have D0 : 0 ≤ D := (tsum_nonneg (moment_term_nonneg ρ L (v x))).trans (damping x hx)
  have ε0 : 0 ≤ ε := (normRho_nonneg _ _ _).trans (residual x hx)
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  refine (error_integral_majorant_of viscous radius ha hb pu pv su sv cg eu cd reference
    (Majorant.polynomialC_continuous nu C D V ε) (fun r r0 => ?_) (fun r inside => ?_) finite_u
    finite_v).2 x hx z hz
  · unfold polynomialC
    exact add_nonneg ε0 (mul_nonneg (add_nonneg (mul_nonneg factor D0) (by positivity)) r0)
  · have hr0 := sub inside
    exact source_le_polynomialC k viscous radius ((pu.inX hr0).sub (pv.inX hr0)) (pv.inX hr0)
      (fd r inside) (Solenoidal.sub (su r hr0) (sv r hr0)) (sv r hr0)
      (Pressure.meanZero_sub (mu r inside) (mv r inside)) (mv r inside)
      ((lu r inside).sub (lv r inside)) (lv r inside) ((ku r inside).sub (kv r inside))
      (kv r inside) factor hC (velocity r inside)
      (hv r inside) (damping r inside) (residual r inside)

/-- `error_barrier` for a contract with convection factor `C`, under the kernel bound. -/
theorem error_barrierC (k : Kernel.KernelClass) {nu : ℚ} (c : SubstepContractC nu) {ρ T t₀ : ℝ}
    {L : Lengths}
    {Λ : AddSubgroup Mode} {u0 : Coeff} {g u v d : ℝ → Coeff} (radius : 0 ≤ ρ) (ha : 0 ≤ t₀)
    (hb : t₀ + c.h ≤ T) (pu : PathIn ρ L T u) (pv : PathIn ρ L T v)
    (su : ∀ s ∈ Icc 0 T, Solenoidal L (u s)) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 g u t)
    (cd : ∀ l, ContinuousOn (fun s => d s l) (Icc t₀ (t₀ + c.h)))
    (fd : ∀ s ∈ Icc t₀ (t₀ + c.h), InX ρ L (d s))
    (reference : ∀ l, ∀ s ∈ Icc t₀ (t₀ + c.h), ∀ t ∈ Icc t₀ (t₀ + c.h), s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d τ l))
    (mu : ∀ s ∈ Icc t₀ (t₀ + c.h), MeanZero (u s)) (mv : ∀ s ∈ Icc t₀ (t₀ + c.h), MeanZero (v s))
    (lu : ∀ s ∈ Icc t₀ (t₀ + c.h), Lattice.Supported Λ (u s))
    (lv : ∀ s ∈ Icc t₀ (t₀ + c.h), Lattice.Supported Λ (v s))
    (ku : ∀ s ∈ Icc t₀ (t₀ + c.h), k.Admits (u s)) (kv : ∀ s ∈ Icc t₀ (t₀ + c.h), k.Admits (v s))
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ c.C)
    (velocity : ∀ s ∈ Icc t₀ (t₀ + c.h), normRho ρ L (v s) ≤ c.V)
    (hv : ∀ s ∈ Icc t₀ (t₀ + c.h), InH ρ L (v s))
    (damping : ∀ s ∈ Icc t₀ (t₀ + c.h), H ρ L (v s) ≤ c.D)
    (residual : ∀ s ∈ Icc t₀ (t₀ + c.h), normRho ρ L (d s) ≤ c.ε)
    (finite_u : ∫⁻ r in Ioc t₀ (t₀ + c.h), dissipation ρ L (u r) ≠ ∞)
    (finite_v : ∫⁻ r in Ioc t₀ (t₀ + c.h), dissipation ρ L (v r) ≠ ∞)
    (initial : normRho ρ L (u t₀ - v t₀) ≤ c.r₀) :
    (∀ x ∈ Icc t₀ (t₀ + c.h), normRho ρ L (u x - v x) ≤ c.b) ∧
      normRho ρ L (u (t₀ + c.h) - v (t₀ + c.h)) ≤ c.r₁ := by
  have viscous : (0 : ℝ) < nu := by exact_mod_cast c.viscous
  have positive : (0 : ℝ) < c.C := by exact_mod_cast c.C_pos
  obtain ⟨continuous, majorant⟩ := error_integral_majorantC k viscous radius ha hb pu pv su sv cg
    eu cd fd reference mu mv lu lv ku kv positive.le hC velocity hv damping residual finite_u
    finite_v
  have checks := substep_realC c
  exact Majorant.barrier_comparison_of_integralC viscous positive
    (by exact_mod_cast c.damping_nonneg) (by exact_mod_cast c.velocity_nonneg)
    (by exact_mod_cast c.residual_nonneg) (by exact_mod_cast c.radius_nonneg)
    (by exact_mod_cast c.step_nonneg) (continuous.mono (Icc_subset_Icc ha hb)) initial majorant
    checks.1 checks.2

/-- `dini_of_reference` for a `ChainC`, under lattice support of `u0`, `g`, `v`, zero mean of
`v` and the kernel bound `hC` with each substep's factor. -/
theorem dini_of_referenceC (k : Kernel.KernelClass) {nu ρ T T' M G : ℝ} {m : ℕ} {L : Lengths}
    {Λ : AddSubgroup Mode}
    {u0 : Coeff} {g u v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : ChainC nu m) (viscous : 0 < nu)
    (radius : 0 ≤ ρ) (start : c.time 0 = 0) (source : ForcingPath ρ L T G g)
    (pv : PathIn ρ L T v) (sv : ∀ s ∈ Icc 0 T, Solenoidal L (v s))
    (mv : ∀ s ∈ Icc 0 T, MeanZero (v s)) (l0 : Lattice.Supported Λ u0)
    (lg : ∀ s ∈ Icc 0 T, Lattice.Supported Λ (g s))
    (lv : ∀ s ∈ Icc 0 T, Lattice.Supported Λ (v s)) (kv : ∀ s ∈ Icc 0 T, k.Admits (v s))
    (hC : ∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ c.C i)
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat nu (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (order : T' ≤ T) (sol : Gluing.Solves nu ρ L M u0 g T' u) :
    ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 T') ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < T' → ∀ q,
        polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε
          (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q := by
  have pv' := PathIn.mono pv order
  have sv' : ∀ s ∈ Icc 0 T', Solenoidal L (v s) := fun s hs => sv s ⟨hs.1, hs.2.trans order⟩
  have cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 T') := fun l =>
    PathIn.continuousOn_coeff (PathIn.mono source.path order) l
  have finite_u := dissipation_finite viscous radius (Gluing.forcingPath_mono source order) sol
  have lu := Lattice.solves_supported viscous radius sol l0
    fun s hs => lg s ⟨hs.1, hs.2.trans order⟩
  have continuous := continuousOn_error sol.1 pv'
  refine ⟨continuous, Majorant.ChainC.slope_before_of_integral c
    (by rw [start]; exact continuous) fun i hi => ?_⟩
  have a0 : 0 ≤ c.time i := start ▸ c.time_mono (Nat.zero_le i) hi.le
  have sub : Icc (c.time i) (min (c.time i + (c.step i).h) T') ⊆
      Icc (c.time i) (c.time i + (c.step i).h) := Icc_subset_Icc le_rfl (min_le_left _ _)
  have inside : ∀ s ∈ Icc (c.time i) (min (c.time i + (c.step i).h) T'), s ∈ Icc 0 T' :=
    fun s hs => ⟨a0.trans hs.1, hs.2.trans (min_le_right _ _)⟩
  exact (error_integral_majorantC k viscous radius a0 (min_le_right _ _) sol.1 pv'
    (fun s hs => (sol.2 s hs).2.2.1) sv' cg (fun t ht => (sol.2 t ht).2.2.2.2)
    (fun l => (cd i hi l).mono sub) (fun s hs => fd i hi s (sub hs))
    (fun l s hs t ht hst => reference i hi l s (sub hs) t (sub ht) hst)
    (fun s hs => (sol.2 s (inside s hs)).2.1)
    (fun s hs => mv s ⟨(inside s hs).1, (inside s hs).2.trans order⟩)
    (fun s hs => lu s (inside s hs))
    (fun s hs => lv s ⟨(inside s hs).1, (inside s hs).2.trans order⟩)
    (fun s hs => k.admits_of_isReal (sol.2 s (inside s hs)).1)
    (fun s hs => kv s ⟨(inside s hs).1, (inside s hs).2.trans order⟩)
    (c.factor_pos i hi).le (hC i hi)
    (fun s hs => velocity i hi s (sub hs)) (fun s hs => hv i hi s (sub hs))
    (fun s hs => damping i hi s (sub hs)) (fun s hs => residual i hi s (sub hs))
    (ne_top_of_le_ne_top finite_u
      (lintegral_mono_set (μ := volume) (Ioc_subset_Ioc a0 (min_le_right _ _))))
    (ne_top_of_le_ne_top (finite_v i hi)
      (lintegral_mono_set (μ := volume) (Ioc_subset_Ioc le_rfl (min_le_left _ _))))).2

/-- `exists_through_fixture_reference` for a `ChainC` with factors `C i`, under lattice
support of `u0`, `g`, `v`, zero mean of `v` and the kernel bound `hC`. -/
theorem exists_through_fixture_referenceC (k : Kernel.KernelClass) {ρ : ℝ} {m : ℕ} {L : Lengths}
    {Λ : AddSubgroup Mode}
    {u0 : Coeff} {g v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : ChainC (1/20) m) (radius : 0 ≤ ρ)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5) (pv : PathIn ρ L (1/5) v)
    (sv : ∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (v s))
    (mv : ∀ s ∈ Icc 0 (1/5 : ℝ), MeanZero (v s)) (l0 : Lattice.Supported Λ u0)
    (lg : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (g s))
    (lv : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (v s))
    (kv : ∀ s ∈ Icc 0 (1/5 : ℝ), k.Admits (v s))
    (hC : ∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ c.C i)
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat (1/20) (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat (1/20) (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r) :
    ∃ u, Gluing.Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn ρ L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) →
        ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t :=
  Gluing.exists_through_fixture_chainC c radius finite real mean solenoidal initial source start
    finish (fun i hi x hx => pv.inX (by simpa [start, finish] using c.substep_subset hi hx))
    velocity check initial_error fun j _ below _ sol =>
      dini_of_referenceC k c (by norm_num) radius start source pv sv mv l0 lg lv kv hC cd fd
        reference velocity hv damping residual finite_v (by
          have : (j : ℝ) ≤ 100 := by exact_mod_cast below.le
          linarith) sol


/-- The fixture in the real class, the class of the N4 certificate: the kernel bound is
`kernelReal ≤ C i` (Rust `chi_R`), which admits `C i = 237/250` where the complex `chi_C`
needs about `0.9494`, and `v` is real; `u0`, and hence every partial solution, is real. -/
theorem exists_through_fixture_referenceC_real {ρ : ℝ} {m : ℕ} {L : Lengths} {Λ : AddSubgroup Mode}
    {u0 : Coeff} {g v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : ChainC (1/20) m) (radius : 0 ≤ ρ)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5) (pv : PathIn ρ L (1/5) v)
    (sv : ∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (v s))
    (mv : ∀ s ∈ Icc 0 (1/5 : ℝ), MeanZero (v s)) (l0 : Lattice.Supported Λ u0)
    (lg : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (g s))
    (lv : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (v s))
    (rv : ∀ s ∈ Icc 0 (1/5 : ℝ), IsReal (v s))
    (hC : ∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ L p q ≤ c.C i)
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat (1/20) (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat (1/20) (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r) :
    ∃ u, Gluing.Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn ρ L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) →
        ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t :=
  exists_through_fixture_referenceC .real c radius finite real mean solenoidal initial source start
    finish pv sv mv l0 lg lv rv hC cd fd reference velocity hv damping residual finite_v check
    initial_error

end Navier.Stokes3Analytic.Error

/-- info: 'Navier.Stokes3Analytic.Error.duhamel_of_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.duhamel_of_mild

/-- info: 'Navier.Stokes3Analytic.Error.integrable_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.integrable_heat

/-- info: 'Navier.Stokes3Analytic.Error.error_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_duhamel

/-- info: 'Navier.Stokes3Analytic.Error.B_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.B_error

/-- info: 'Navier.Stokes3Analytic.Error.coeff_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.coeff_error

/-- info: 'Navier.Stokes3Analytic.Error.duhamel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.duhamel_mass

/-- info: 'Navier.Stokes3Analytic.Error.mass_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.mass_neg

/-- info: 'Navier.Stokes3Analytic.Error.mass_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.mass_add_le

/-- info: 'Navier.Stokes3Analytic.Error.mass_source_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.mass_source_le

/-- info: 'Navier.Stokes3Analytic.Error.moment_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.moment_sq_le

/-- info: 'Navier.Stokes3Analytic.Error.completed_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.completed_square

/-- info: 'Navier.Stokes3Analytic.Error.source_le_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.source_le_polynomial

/-- info: 'Navier.Stokes3Analytic.Error.exists_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.exists_admissible

/-- info: 'Navier.Stokes3Analytic.Error.continuousOn_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.continuousOn_error

/-- info: 'Navier.Stokes3Analytic.Error.dissipation_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.dissipation_sub_le

/-- info: 'Navier.Stokes3Analytic.Error.aemeasurable_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.aemeasurable_dissipation

/-- info: 'Navier.Stokes3Analytic.Error.error_integral_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_integral_majorant

/-- info: 'Navier.Stokes3Analytic.Error.error_integral_majorant_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_integral_majorant_of

/-- info: 'Navier.Stokes3Analytic.Error.error_integral_majorant_time_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_integral_majorant_time_of

/-- info: 'Navier.Stokes3Analytic.Error.error_integral_majorant_time_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_integral_majorant_time_residual

/-- info: 'Navier.Stokes3Analytic.Error.dini_of_reference_time_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.dini_of_reference_time_residual

/-- info: 'Navier.Stokes3Analytic.Error.error_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_barrier

/-- info: 'Navier.Stokes3Analytic.Error.setLIntegral_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.setLIntegral_shift

/-- info: 'Navier.Stokes3Analytic.Error.dissipation_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.dissipation_finite

/-- info: 'Navier.Stokes3Analytic.Error.dini_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.dini_of_reference

/-- info: 'Navier.Stokes3Analytic.Error.exists_through_fixture_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.exists_through_fixture_reference

/-- info: 'Navier.Stokes3Analytic.Error.mass_source_le_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.mass_source_le_kernel

/-- info: 'Navier.Stokes3Analytic.Error.source_le_polynomialC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.source_le_polynomialC

/-- info: 'Navier.Stokes3Analytic.Error.error_integral_majorantC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_integral_majorantC

/-- info: 'Navier.Stokes3Analytic.Error.error_barrierC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.error_barrierC

/-- info: 'Navier.Stokes3Analytic.Error.dini_of_referenceC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.dini_of_referenceC

/-- info: 'Navier.Stokes3Analytic.Error.exists_through_fixture_referenceC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.exists_through_fixture_referenceC

/-- info: 'Navier.Stokes3Analytic.Error.exists_through_fixture_referenceC_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Error.exists_through_fixture_referenceC_real
