import Navier.Stokes3Analytic.EnergyIdentity

/-! The moving-centre L² energy envelope of Theorem M′.

A finite reference `v : ℝ → Coeff` (support in a fixed finite set, coefficients continuous on
`[0, T]`, real, solenoidal and mean zero) carries on each cell `[a, b]` a derivative `dv`
(`HasDerivAt` per mode on `(a, b)`, `dv` continuous on `[a, b]` and finitely supported), the
form of a piecewise polynomial reference. Its strong defect is
`r_v = v' + ν A v + B(v, v) - g` (`strongDefect`). For a solution `u` with constant forcing and
`e = u - v`, each mode satisfies `e' = -ν |kappa|² e + n` with
`n = g - ν A v - B(u, u) - v'`; the energy identity of `EnergyIdentity.energy_identity_sub`
holds along any such coefficient path under a summable majorant (`path_energy`), and the split
`⟨n, e⟩ = -strain v e - ⟨r_v, e⟩` of `EnergyIdentity.energyPair_split`, applied at each time
with centre `v r`, gives the moving perturbation identity
`E(e t) + 2 ∫ Q_(v r)(e r) = E(e s) - 2 ∫ ⟨r_v, e⟩` (`moving_identity`). Coercivity
`Q_(v r) ≥ α E` on the cell and `√E(r_v) ≤ ε` give, through `Trap.decay_sq`, the envelope
`√E(e t) ≤ ε/α + (√E(e a) - ε/α) e^(-α (t - a))` (`moving_decay`), and a node sequence
`D_(c+1) ≥ ε_c/α_c + (D_c - ε_c/α_c) e^(-α_c h_c)` dominates the error on every cell
(`node_recurrence`, `moving_envelope`). The exponential stays real. -/

namespace Navier.Stokes3Analytic.TubeEnergy

open Set Filter Topology MeasureTheory Bilinear Energy EnergyIdentity Mild Local Gluing

/-! ### The reference -/

/-- The strong defect `v' + ν A v + B(v, v) - g` of a reference value `z` with derivative `dv`. -/
noncomputable def strongDefect (nu : ℝ) (L : Lengths) (g0 dv z : Coeff) : Coeff :=
  dv + residual nu L g0 z

/-- A constant reference has the residual of `EnergyIdentity` as its defect. -/
theorem strongDefect_zero (nu : ℝ) (L : Lengths) (g0 z : Coeff) :
    strongDefect nu L g0 0 z = residual nu L g0 z :=
  zero_add _

/-- A finite real solenoidal mean-zero reference on `[0, T]`, continuous per mode. -/
structure Reference (L : Lengths) (s0 : Finset Mode) (T : ℝ) (v : ℝ → Coeff) : Prop where
  finite : ∀ r, FiniteSupport s0 (v r)
  continuous : ∀ l, ContinuousOn (fun r => v r l) (Icc 0 T)
  solenoidal : ∀ r ∈ Icc 0 T, Solenoidal L (v r)
  real : ∀ r ∈ Icc 0 T, IsReal (v r)
  mean : ∀ r ∈ Icc 0 T, MeanZero (v r)

/-- A cell `[a, b] ⊆ [0, T]` on which `v` has the continuous finitely supported derivative `dv`. -/
structure Cell (s0 : Finset Mode) (T : ℝ) (v dv : ℝ → Coeff) (a b : ℝ) : Prop where
  start : 0 ≤ a
  order : a ≤ b
  stop : b ≤ T
  finite : ∀ r, FiniteSupport s0 (dv r)
  continuous : ∀ l, ContinuousOn (fun r => dv r l) (Icc a b)
  deriv : ∀ l, ∀ r ∈ Ioo a b, HasDerivAt (fun r => v r l) (dv r l) r

theorem Cell.sub {s0 : Finset Mode} {T a b : ℝ} {v dv : ℝ → Coeff} (cell : Cell s0 T v dv a b) :
    Icc a b ⊆ Icc 0 T :=
  Icc_subset_Icc cell.start cell.stop

/-- A finitely supported weighted norm is a finite sum. -/
theorem normRho_finite {ρ : ℝ} {L : Lengths} {s0 : Finset Mode} {z : Coeff}
    (hz : FiniteSupport s0 z) : normRho ρ L z = ∑ l ∈ s0, weight ρ L l * ‖z l‖ :=
  tsum_eq_sum fun l hl => by simp [hz l hl]

/-- A finite reference continuous per mode is a path in every class. -/
theorem Reference.pathIn {ρ T : ℝ} {L : Lengths} {s0 : Finset Mode} {v : ℝ → Coeff}
    (ref : Reference L s0 T v) : PathIn ρ L T v := by
  refine pathIn_of_lift (fun r _ => FiniteSupport.inX (ref.finite r)) fun r0 hr0 => ?_
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have sub : ∀ r, FiniteSupport s0 (v r - v r0) := fun r l hl => by
    simp [ref.finite r l hl, ref.finite r0 l hl]
  have cont : ContinuousOn (fun r => ∑ l ∈ s0, weight ρ L l * ‖v r l - v r0 l‖) (Icc 0 T) :=
    continuousOn_finsetSum _ fun l _ =>
      continuousOn_const.mul (((ref.continuous l).sub continuousOn_const).norm)
  have limit : Tendsto (fun r => ∑ l ∈ s0, weight ρ L l * ‖v r l - v r0 l‖) (𝓝[Icc 0 T] r0)
      (𝓝 0) := by
    have c := cont r0 hr0
    rw [ContinuousWithinAt] at c
    simpa using c
  refine limit.congr' (Eventually.of_forall fun r => ?_)
  show _ = dist (lift ρ L (v r)) (lift ρ L (v r0))
  rw [dist_lift (FiniteSupport.inX (ref.finite r)) (FiniteSupport.inX (ref.finite r0)),
    normRho_finite (sub r)]
  rfl

/-- On a cell the reference and its derivative are bounded coefficientwise. -/
theorem Cell.bound {s0 : Finset Mode} {L : Lengths} {T a b : ℝ} {v dv : ℝ → Coeff}
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b) :
    ∃ K, 0 ≤ K ∧ ∀ r ∈ Icc a b, ∀ l, ‖v r l‖ ≤ K ∧ ‖dv r l‖ ≤ K := by
  have each : ∀ l, ∃ K, ∀ r ∈ Icc a b, ‖v r l‖ ≤ K ∧ ‖dv r l‖ ≤ K := fun l => by
    obtain ⟨K1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ref.continuous l).mono cell.sub)
    obtain ⟨K2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (cell.continuous l)
    exact ⟨max K1 K2, fun r hr => ⟨(h1 r hr).trans (le_max_left _ _),
      (h2 r hr).trans (le_max_right _ _)⟩⟩
  choose K hK using each
  refine ⟨∑ l ∈ s0, max (K l) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun r hr l => ?_⟩
  by_cases hl : l ∈ s0
  · have single := Finset.single_le_sum (f := fun l => max (K l) 0)
      (fun _ _ => le_max_right _ _) hl
    exact ⟨(hK l r hr).1.trans ((le_max_left _ _).trans single),
      (hK l r hr).2.trans ((le_max_left _ _).trans single)⟩
  · rw [ref.finite r l hl, cell.finite r l hl, norm_zero]
    exact ⟨Finset.sum_nonneg fun _ _ => le_max_right _ _,
      Finset.sum_nonneg fun _ _ => le_max_right _ _⟩

/-! ### The energy identity along a coefficient path -/

/-- The energy identity of a coefficient path `w' = -ν |kappa|² w + n` on `[s, t]` under a summable
majorant `D` and a bound `C`: `E(w t) + 2 ν ∫ D(w) = E(w s) + 2 ∫ ⟨n, w⟩`. -/
theorem path_energy {nu s t C : ℝ} {L : Lengths} {w n : ℝ → Coeff} {D : Mode → ℝ} (hst : s ≤ t)
    (cw : ∀ l, ContinuousOn (fun r => w r l) (Icc s t))
    (cn : ∀ l, ContinuousOn (fun r => n r l) (Icc s t))
    (deriv : ∀ l, ∀ r ∈ Ioo s t, HasDerivAt (fun r => w r l)
      (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w r l + n r l) r)
    (hD : Summable D) (bound : ∀ r ∈ Icc s t, ∀ l, ‖w r l‖ ≤ C ∧ ‖w r l‖ ≤ D l ∧
      ‖kappa L l‖ ^ 2 * ‖w r l‖ ≤ D l ∧ ‖n r l‖ ≤ D l) :
    energy (w t) + 2 * nu * ∫ r in s..t, enstrophy L (w r) =
      energy (w s) + 2 * ∫ r in s..t, energyPair (n r) (w r) := by
  have mode : ∀ l, ‖w t l‖ ^ 2 + 2 * (nu * ‖kappa L l‖ ^ 2) * ∫ r in s..t, ‖w r l‖ ^ 2 =
      ‖w s l‖ ^ 2 + 2 * ∫ r in s..t, (inner ℂ (n r l) (w r l)).re := fun l =>
    mode_energy (x := fun r => w r l) (n := fun r => n r l) hst (cw l) (cn l) (deriv l)
  have D0 : ∀ l, ∀ r ∈ Icc s t, 0 ≤ D l := fun l r hr =>
    (norm_nonneg _).trans (bound r hr l).2.1
  have boundF : ∀ l, ∀ r ∈ Icc s t, |‖kappa L l‖ ^ 2 * ‖w r l‖ ^ 2| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, h3, -⟩ := bound r hr l
    rw [abs_of_nonneg (by positivity), sq (‖w r l‖), ← mul_assoc]
    exact mul_le_mul h3 h1 (norm_nonneg _) (D0 l r hr)
  have boundG : ∀ l, ∀ r ∈ Icc s t, |(inner ℂ (n r l) (w r l)).re| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, -, h4⟩ := bound r hr l
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul h4 h1 (norm_nonneg _) (D0 l r hr)))
  have boundE : ∀ l, ∀ r ∈ Icc s t, ‖w r l‖ ^ 2 ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, h2, -, -⟩ := bound r hr l
    rw [sq]
    exact mul_le_mul h2 h1 (norm_nonneg _) (D0 l r hr)
  have cF : ∀ l, ContinuousOn (fun r => ‖kappa L l‖ ^ 2 * ‖w r l‖ ^ 2) (Icc s t) :=
    fun l => continuousOn_const.mul ((cw l).norm.pow 2)
  have cG : ∀ l, ContinuousOn (fun r => (inner ℂ (n r l) (w r l)).re) (Icc s t) := fun l =>
    Complex.continuous_re.comp_continuousOn ((cn l).inner (cw l))
  have hDM := hD.mul_right C
  have e1 : ∫ r in s..t, enstrophy L (w r) =
      ∑' l, ‖kappa L l‖ ^ 2 * ∫ r in s..t, ‖w r l‖ ^ 2 := by
    simp only [enstrophy]
    rw [integral_tsum_of_bound hst cF hDM boundF]
    simp only [intervalIntegral.integral_const_mul]
  have e2 : ∫ r in s..t, energyPair (n r) (w r) =
      ∑' l, ∫ r in s..t, (inner ℂ (n r l) (w r l)).re := by
    simp only [energyPair]
    exact integral_tsum_of_bound hst cG hDM boundG
  have sF : Summable fun l => ‖kappa L l‖ ^ 2 * ∫ r in s..t, ‖w r l‖ ^ 2 := by
    simpa only [intervalIntegral.integral_const_mul] using
      summable_integral_of_bound hst hDM boundF
  have sG := summable_integral_of_bound hst hDM boundG
  have inE : ∀ r ∈ Icc s t, InE (w r) := fun r hr =>
    hDM.of_nonneg_of_le (fun _ => by positivity) fun l => boundE l r hr
  have sT := inE t ⟨hst, le_rfl⟩
  have sS := inE s ⟨le_rfl, hst⟩
  rw [e1, e2, energy, energy, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add sT (sF.mul_left _), ← Summable.tsum_add sS (sG.mul_left _)]
  refine tsum_congr fun l => ?_
  rw [← mode l]
  ring

/-- Continuity along a coefficient path under the majorant of `path_energy`: the energy, the
enstrophy and the pairing with any field `X` dominated by `D` and continuous per mode; and finite
energy and enstrophy. -/
theorem path_continuity {S : Set ℝ} {C : ℝ} {L : Lengths} {w X : ℝ → Coeff} {D : Mode → ℝ}
    (cw : ∀ l, ContinuousOn (fun r => w r l) S) (cX : ∀ l, ContinuousOn (fun r => X r l) S)
    (hD : Summable D) (bound : ∀ r ∈ S, ∀ l, ‖w r l‖ ≤ C ∧ ‖w r l‖ ≤ D l ∧
      ‖kappa L l‖ ^ 2 * ‖w r l‖ ≤ D l)
    (boundX : ∀ r ∈ S, ∀ l, ‖X r l‖ ≤ D l) :
    ContinuousOn (fun r => energy (w r)) S ∧ ContinuousOn (fun r => enstrophy L (w r)) S ∧
      ContinuousOn (fun r => energyPair (X r) (w r)) S ∧ ∀ r ∈ S, InE (w r) ∧ InD L (w r) := by
  have D0 : ∀ l, ∀ r ∈ S, 0 ≤ D l := fun l r hr => (norm_nonneg _).trans (bound r hr l).2.1
  have bE : ∀ l, ∀ r ∈ S, |‖w r l‖ ^ 2| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, h2, -⟩ := bound r hr l
    rw [abs_of_nonneg (by positivity), sq]
    exact mul_le_mul h2 h1 (norm_nonneg _) (D0 l r hr)
  have bF : ∀ l, ∀ r ∈ S, |‖kappa L l‖ ^ 2 * ‖w r l‖ ^ 2| ≤ D l * C := by
    intro l r hr
    obtain ⟨h1, -, h3⟩ := bound r hr l
    rw [abs_of_nonneg (by positivity), sq (‖w r l‖), ← mul_assoc]
    exact mul_le_mul h3 h1 (norm_nonneg _) (D0 l r hr)
  refine ⟨continuousOn_tsum_of_bound (fun l => (cw l).norm.pow 2) (hD.mul_right C) bE,
    continuousOn_tsum_of_bound (fun l => continuousOn_const.mul ((cw l).norm.pow 2))
      (hD.mul_right C) bF, ?_, fun r hr => ⟨?_, ?_⟩⟩
  · refine continuousOn_tsum_of_bound (fun l => Complex.continuous_re.comp_continuousOn
      ((cX l).inner (cw l))) (hD.mul_right C) fun l r hr => ?_
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (boundX r hr l) (bound r hr l).1 (norm_nonneg _) (D0 l r hr)))
  · refine (hD.mul_right C).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
    have := bE l r hr
    rwa [abs_of_nonneg (by positivity)] at this
  · refine (hD.mul_right C).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
    have := bF l r hr
    rwa [abs_of_nonneg (by positivity)] at this

/-! ### The moving perturbation identity -/

/-- The source `g - ν A v - B(u, u) - v'` of the error `e = u - v`, in coefficients. -/
noncomputable def drive (nu : ℝ) (L : Lengths) (g0 dv z w : Coeff) : Coeff :=
  g0 - viscous nu L z - B L w w - dv

/-- The uniform majorant on a cell: a bound `C` on the coefficients of `e = u - v` and a summable
`D` dominating `|e|`, `|kappa|² |e|`, the source, the defect and `dv`. -/
theorem moving_majorant {nu ρ M T a b : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 : Coeff}
    {u v dv : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) :
    ∃ C : ℝ, ∃ D : Mode → ℝ, Summable D ∧ ∀ r ∈ Icc a b, ∀ l,
      ‖u r l - v r l‖ ≤ C ∧ ‖u r l - v r l‖ ≤ D l ∧ ‖kappa L l‖ ^ 2 * ‖u r l - v r l‖ ≤ D l ∧
        ‖drive nu L g0 (dv r) (v r) (u r) l‖ ≤ D l ∧ ‖strongDefect nu L g0 (dv r) (v r) l‖ ≤ D l ∧
          ‖dv r l‖ ≤ D l := by
  obtain ⟨C, D, hD, hDb⟩ := shift_majorant (z := 0) radius gfinite
    (summable_of_ne_finset_zero (s := ∅) fun l _ => by simp) (by simp) sol
  obtain ⟨D', hD', hD'b⟩ := Spectrum.majorant_of_class (nu := 0) le_rfl radius
    (ref.pathIn (ρ := ρ)) (pathIn_const (T := T) gfinite)
  obtain ⟨K, K0, hK⟩ := cell.bound ref
  set Dv : Mode → ℝ := fun l => if l ∈ s0 then K * (2 + (|nu| + 1) * ‖kappa L l‖ ^ 2) else 0
    with Dv_def
  have sDv : Summable Dv := summable_of_ne_finset_zero (s := s0) fun l hl => by simp [Dv, hl]
  refine ⟨C + K, fun l => D l + D' l + Dv l, (hD.add hD').add sDv, fun r hr l => ?_⟩
  have h0 := cell.sub hr
  obtain ⟨u1, u2, u3, u4⟩ := hDb r h0 l
  simp only [Pi.zero_apply, sub_zero, viscous_zero] at u1 u2 u3 u4
  have w1 := hD'b r h0 l
  have nB := norm_nonneg (B L (v r) (v r) l)
  have ng := norm_nonneg (g0 l)
  have k0 := sq_nonneg ‖kappa L l‖
  have nu0 := abs_nonneg nu
  have D'0 : 0 ≤ D' l := by
    have := norm_nonneg (g0 l)
    nlinarith
  have tri := norm_sub_le (u r l) (v r l)
  have drive_le : ‖drive nu L g0 (dv r) (v r) (u r) l‖ ≤
      ‖g0 l - B L (u r) (u r) l‖ + ‖viscous nu L (v r) l‖ + ‖dv r l‖ := by
    have : drive nu L g0 (dv r) (v r) (u r) l =
        (g0 l - B L (u r) (u r) l) - viscous nu L (v r) l - dv r l := by
      simp only [drive, Pi.sub_apply]
      abel
    have t1 := norm_sub_le (g0 l - B L (u r) (u r) l) (viscous nu L (v r) l)
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have defect_le : ‖strongDefect nu L g0 (dv r) (v r) l‖ ≤
      ‖dv r l‖ + ‖viscous nu L (v r) l‖ + ‖B L (v r) (v r) l‖ + ‖g0 l‖ := by
    simp only [strongDefect, EnergyIdentity.residual, Pi.add_apply, Pi.sub_apply]
    have t1 := norm_add_le (dv r l) (viscous nu L (v r) l + B L (v r) (v r) l - g0 l)
    have t2 := norm_sub_le (viscous nu L (v r) l + B L (v r) (v r) l) (g0 l)
    have t3 := norm_add_le (viscous nu L (v r) l) (B L (v r) (v r) l)
    linarith
  rw [norm_viscous] at drive_le defect_le
  have D0 : 0 ≤ D l := (norm_nonneg _).trans u2
  by_cases hl : l ∈ s0
  · have Dvl : Dv l = K * (2 + (|nu| + 1) * ‖kappa L l‖ ^ 2) := by simp [Dv, hl]
    beta_reduce
    rw [Dvl]
    obtain ⟨v1, d1⟩ := hK r hr l
    have kv : ‖kappa L l‖ ^ 2 * ‖v r l‖ ≤ ‖kappa L l‖ ^ 2 * K := mul_le_mul_of_nonneg_left v1 k0
    have nkv : |nu| * (‖kappa L l‖ ^ 2 * ‖v r l‖) ≤ |nu| * (‖kappa L l‖ ^ 2 * K) :=
      mul_le_mul_of_nonneg_left kv nu0
    have expand : K * (2 + (|nu| + 1) * ‖kappa L l‖ ^ 2) =
        2 * K + |nu| * (‖kappa L l‖ ^ 2 * K) + ‖kappa L l‖ ^ 2 * K := by ring
    have kK : 0 ≤ ‖kappa L l‖ ^ 2 * K := mul_nonneg k0 K0
    have nkK : 0 ≤ |nu| * (‖kappa L l‖ ^ 2 * K) := mul_nonneg nu0 kK
    have u5 : ‖kappa L l‖ ^ 2 * ‖u r l - v r l‖ ≤
        ‖kappa L l‖ ^ 2 * ‖u r l‖ + ‖kappa L l‖ ^ 2 * ‖v r l‖ := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left tri k0
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have Dvl : Dv l = 0 := by simp [Dv, hl]
    beta_reduce
    rw [Dvl, add_zero]
    have v0 : v r l = 0 := ref.finite r l hl
    have d0 : dv r l = 0 := cell.finite r l hl
    rw [v0, norm_zero, mul_zero, mul_zero] at drive_le defect_le
    rw [d0, norm_zero] at drive_le defect_le
    rw [v0, sub_zero, d0, norm_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `energyPair` is additive in its first argument for `ℓ¹` fields against a bounded field. -/
theorem pair_add {a b c : Coeff} {C : ℝ} (ha : Summable fun l => ‖a l‖)
    (hb : Summable fun l => ‖b l‖) (hc : ∀ l, ‖c l‖ ≤ C) :
    energyPair (a + b) c = energyPair a c + energyPair b c := by
  rw [energyPair, energyPair, energyPair, ← Summable.tsum_add (summable_pair ha hc)
    (summable_pair hb hc)]
  refine tsum_congr fun l => ?_
  simp only [Pi.add_apply, inner_add_left, Complex.add_re]

theorem pair_sub {a b c : Coeff} {C : ℝ} (ha : Summable fun l => ‖a l‖)
    (hb : Summable fun l => ‖b l‖) (hc : ∀ l, ‖c l‖ ≤ C) :
    energyPair (a - b) c = energyPair a c - energyPair b c := by
  rw [energyPair, energyPair, energyPair, ← Summable.tsum_sub (summable_pair ha hc)
    (summable_pair hb hc)]
  refine tsum_congr fun l => ?_
  simp only [Pi.sub_apply, inner_sub_left, Complex.sub_re]

/-- The source pairing splits at every time of the reference: with centre `v r`,
`⟨g - ν A v - B(u, u) - v', u - v⟩ = -strain v (u - v) - ⟨r_v, u - v⟩`. -/
theorem drive_split {nu ρ : ℝ} {L : Lengths} {s0 : Finset Mode} {g0 dv z w : Coeff}
    (radius : 0 < ρ) (gfinite : InX ρ L g0) (hw : InX ρ L w) (sw : Solenoidal L w)
    (rw' : IsReal w) (mw : MeanZero w) (hz : FiniteSupport s0 z) (szl : Solenoidal L z)
    (rz : IsReal z) (mz : MeanZero z) (hdv : FiniteSupport s0 dv) :
    energyPair (drive nu L g0 dv z w) (w - z) =
      -strain L z (w - z) - energyPair (strongDefect nu L g0 dv z) (w - z) := by
  have zX : InX ρ L z := FiniteSupport.inX hz
  have bound := norm_le_tsum (summable_norm_of_inX radius.le (hw.sub zX))
  have sd : Summable fun l => ‖dv l‖ := by simpa using FiniteSupport.summable hdv (fun _ => 1)
  have svisc : Summable fun l => ‖viscous nu L z l‖ :=
    summable_of_ne_finset_zero (s := s0) fun l (hl : l ∉ s0) => by simp [viscous, hz l hl]
  have sfirst : Summable fun l => ‖(g0 - viscous nu L z - B L w w) l‖ :=
    (((summable_norm_of_inX radius.le gfinite).add svisc).add
      (summable_norm_B radius hw hw)).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
        simp only [Pi.sub_apply]
        exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (g0 l) (viscous nu L z l)])
  have split := energyPair_split (nu := nu) radius gfinite hw sw rw' mw hz szl rz mz
  rw [drive, pair_sub sfirst sd bound, split, strongDefect,
    pair_add sd (summable_residual radius gfinite hz) bound]
  ring

/-- Regularity along a cell: the per-mode equation `e' = -ν |kappa|² e + n` of `e = u - v`, and
continuity of the energy, the enstrophy, the strain and the two pairings, with finite energy and
enstrophy of `e` and finite energy of the defect. -/
theorem moving_regular {nu ρ M T a b : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 : Coeff}
    {u v dv : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) :
    (∀ l, ∀ r ∈ Ioo a b, HasDerivAt (fun r => u r l - v r l)
      (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • (u r l - v r l) +
        drive nu L g0 (dv r) (v r) (u r) l) r) ∧
    (∀ l, ContinuousOn (fun r => drive nu L g0 (dv r) (v r) (u r) l) (Icc a b)) ∧
    ContinuousOn (fun r => energy (u r - v r)) (Icc a b) ∧
    ContinuousOn (fun r => enstrophy L (u r - v r)) (Icc a b) ∧
    ContinuousOn (fun r => strain L (v r) (u r - v r)) (Icc a b) ∧
    ContinuousOn (fun r => energyPair (strongDefect nu L g0 (dv r) (v r)) (u r - v r))
      (Icc a b) ∧
    ContinuousOn (fun r => energyPair (drive nu L g0 (dv r) (v r) (u r)) (u r - v r))
      (Icc a b) ∧
    (∀ r ∈ Icc a b, InE (u r - v r) ∧ InD L (u r - v r) ∧
      InE (strongDefect nu L g0 (dv r) (v r)) ∧
      energyPair (drive nu L g0 (dv r) (v r) (u r)) (u r - v r) =
        -strain L (v r) (u r - v r) -
          energyPair (strongDefect nu L g0 (dv r) (v r)) (u r - v r)) := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius.le sol.1 fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨Mv, admv⟩ := Error.exists_admissible radius.le (ref.pathIn (ρ := ρ)) ref.solenoidal
  obtain ⟨C, D, hD, hDb⟩ := moving_majorant radius gfinite sol ref cell
  have sub := cell.sub
  have cu := PathIn.continuousOn_coeff sol.1
  have cv : ∀ l, ContinuousOn (fun r => v r l) (Icc a b) := fun l => (ref.continuous l).mono sub
  have ce : ∀ l, ContinuousOn (fun r => u r l - v r l) (Icc a b) := fun l =>
    ((cu l).mono sub).sub (cv l)
  have cvisc : ∀ l, ContinuousOn (fun r => viscous nu L (v r) l) (Icc a b) := fun l =>
    continuousOn_const.smul (cv l)
  have cdrive : ∀ l, ContinuousOn (fun r => drive nu L g0 (dv r) (v r) (u r) l) (Icc a b) :=
    fun l => ((continuousOn_const.sub (cvisc l)).sub ((adm.continuousOn_B l).mono sub)).sub
      (cell.continuous l)
  have cdef : ∀ l, ContinuousOn (fun r => strongDefect nu L g0 (dv r) (v r) l) (Icc a b) :=
    fun l => (cell.continuous l).add (((cvisc l).add ((admv.continuousOn_B l).mono sub)).sub
      continuousOn_const)
  have eb : ∀ r ∈ Icc a b, ∀ l, ‖(u r - v r) l‖ ≤ C ∧ ‖(u r - v r) l‖ ≤ D l ∧
      ‖kappa L l‖ ^ 2 * ‖(u r - v r) l‖ ≤ D l := fun r hr l =>
    ⟨(hDb r hr l).1, (hDb r hr l).2.1, (hDb r hr l).2.2.1⟩
  obtain ⟨cE, cD, cR, fin⟩ := path_continuity (w := fun r => u r - v r) ce cdef hD eb
    fun r hr l => (hDb r hr l).2.2.2.2.1
  obtain ⟨-, -, cN, -⟩ := path_continuity (w := fun r => u r - v r) ce cdrive hD eb
    fun r hr l => (hDb r hr l).2.2.2.1
  have split : ∀ r ∈ Icc a b,
      energyPair (drive nu L g0 (dv r) (v r) (u r)) (u r - v r) =
        -strain L (v r) (u r - v r) -
          energyPair (strongDefect nu L g0 (dv r) (v r)) (u r - v r) := fun r hr => by
    have h0 := sub hr
    exact drive_split radius gfinite (sol.1.inX h0) (sol.2 r h0).2.2.1 (sol.2 r h0).1
      (sol.2 r h0).2.1 (ref.finite r) (ref.solenoidal r h0) (ref.real r h0) (ref.mean r h0)
      (cell.finite r)
  have sdef : ∀ r ∈ Icc a b, InE (strongDefect nu L g0 (dv r) (v r)) := fun r hr =>
    inE_of_summable_norm (hD.of_nonneg_of_le (fun _ => norm_nonneg _)
      fun l => (hDb r hr l).2.2.2.2.1)
  refine ⟨fun l r hr => ?_, cdrive, cE, cD, (cN.neg.sub cR).congr fun r hr => ?_, cR, cN,
    fun r hr => ⟨(fin r hr).1, (fin r hr).2, sdef r hr, split r hr⟩⟩
  · have hr0 : r ∈ Ioo 0 T := ⟨cell.start.trans_lt hr.1, hr.2.trans_le cell.stop⟩
    have hu := Momentum.coeff_momentum (g := fun _ => g0) (fun _ => continuousOn_const)
      adm.continuousOn_B (fun r hr => (sol.2 r hr).2.2.2.2) hr0 l
    refine (hu.sub (cell.deriv l r hr)).congr_deriv ?_
    simp only [drive, viscous, Pi.sub_apply, smul_sub, Complex.ofReal_neg, neg_smul]
    abel
  · simp only [split r hr]
    ring

/-- The moving perturbation identity on a cell: for `e = u - v` and `a ≤ s ≤ t ≤ b`,
`E(e t) + 2 ∫ Q_(v r)(e r) = E(e s) - 2 ∫ ⟨r_v, e⟩`, `Q_z = ν D + strain z`,
`r_v = v' + ν A v + B(v, v) - g`. With `v` constant it is `perturbation_identity`. -/
theorem moving_identity {nu ρ M T a b : ℝ} {L : Lengths} {s0 : Finset Mode} {u0 g0 : Coeff}
    {u v dv : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    energy (u t - v t) + 2 * ∫ r in s..t, energyForm nu L (v r) (u r - v r) =
      energy (u s - v s) -
        2 * ∫ r in s..t, energyPair (strongDefect nu L g0 (dv r) (v r)) (u r - v r) := by
  obtain ⟨deriv, cdrive, -, cD, cS, cR, -, fin⟩ := moving_regular radius gfinite sol ref cell
  obtain ⟨C, D, hD, hDb⟩ := moving_majorant radius gfinite sol ref cell
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  have sub' : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs ht
  have cu := PathIn.continuousOn_coeff sol.1
  have identity := path_energy (nu := nu) (C := C) (D := D) (L := L)
    (w := fun r => u r - v r) (n := fun r => drive nu L g0 (dv r) (v r) (u r)) hst
    (fun l => ((((cu l).mono cell.sub).sub ((ref.continuous l).mono cell.sub))).mono sub)
    (fun l => (cdrive l).mono sub) (fun l r hr => deriv l r (sub' hr)) hD fun r hr l =>
      ⟨(hDb r (sub hr) l).1, (hDb r (sub hr) l).2.1, (hDb r (sub hr) l).2.2.1,
        (hDb r (sub hr) l).2.2.2.1⟩
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntervalIntegrable f volume s t :=
    fun hf => (hf.mono ((uIcc_of_le hst).subset.trans sub)).intervalIntegrable
  have eF : ∫ r in s..t, energyForm nu L (v r) (u r - v r) =
      nu * (∫ r in s..t, enstrophy L (u r - v r)) + ∫ r in s..t, strain L (v r) (u r - v r) := by
    have split := intervalIntegral.integral_add ((ii cD).const_mul nu) (ii cS)
    rw [intervalIntegral.integral_const_mul] at split
    exact split
  have eN : ∫ r in s..t, energyPair (drive nu L g0 (dv r) (v r) (u r)) (u r - v r) =
      -(∫ r in s..t, strain L (v r) (u r - v r)) -
        ∫ r in s..t, energyPair (strongDefect nu L g0 (dv r) (v r)) (u r - v r) := by
    have split := intervalIntegral.integral_sub (ii cS).neg (ii cR)
    simp only [Pi.neg_apply] at split
    rw [intervalIntegral.integral_neg] at split
    rw [intervalIntegral.integral_congr fun r hr =>
      (fin r (sub ((uIcc_of_le hst) ▸ hr))).2.2.2]
    exact split
  rw [eF]
  rw [eN] at identity
  linear_combination identity

/-! ### The envelope -/

open Lattice Trap

variable {Λ : AddSubgroup Mode}

/-- The integral majorant on a cell: with `Q_(v r) ≥ α E` on admissible fields and
`√E(r_v r) ≤ ε` for `r ∈ [a, b]`, `E y ≤ E x + ∫_x^y 2 √E cubic α 0 ε (√E)` for
`a ≤ x ≤ y ≤ b`, `E = E(u - v)`, and `E` is continuous on `[a, b]`. -/
theorem moving_majorant_integral {nu ρ M T a b α ε : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (support : Supported Λ u0) (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) (vsupport : ∀ r ∈ Icc a b, Supported Λ (v r))
    (coercive : ∀ r ∈ Icc a b, Coercive nu L Λ (v r) α)
    (resid : ∀ r ∈ Icc a b, Real.sqrt (energy (strongDefect nu L g0 (dv r) (v r))) ≤ ε) :
    ContinuousOn (fun r => energy (u r - v r)) (Icc a b) ∧
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → energy (u y - v y) ≤ energy (u x - v x) +
        ∫ τ in x..y, 2 * Real.sqrt (energy (u τ - v τ)) *
          cubic α 0 ε (Real.sqrt (energy (u τ - v τ))) := by
  obtain ⟨-, -, cE, cD, cS, cR, -, fin⟩ := moving_regular radius gfinite sol ref cell
  have cQ : ContinuousOn (fun r => energyForm nu L (v r) (u r - v r)) (Icc a b) :=
    (cD.const_smul nu).add cS
  have su := solves_supported viscous radius.le sol support fun _ _ => gsupport
  have admissible : ∀ r ∈ Icc a b, Admissible Λ L (u r - v r) := fun r hr => by
    have h0 := cell.sub hr
    exact ⟨(su r h0).sub (vsupport r hr), Local.IsReal.sub (sol.2 r h0).1 (ref.real r h0),
      Local.MeanZero.sub (sol.2 r h0).2.1 (ref.mean r h0),
      solenoidal_sub (sol.2 r h0).2.2.1 (ref.solenoidal r h0), (fin r hr).1, (fin r hr).2.1⟩
  refine ⟨cE, fun x y hx hxy hy => ?_⟩
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntervalIntegrable f volume x y :=
    fun hf => (hf.mono ((uIcc_of_le hxy).subset.trans sub)).intervalIntegrable
  have identity := moving_identity radius gfinite sol ref cell hx hxy hy
  have cF : ContinuousOn (fun τ => 2 * Real.sqrt (energy (u τ - v τ)) *
      cubic α 0 ε (Real.sqrt (energy (u τ - v τ)))) (Icc a b) :=
    (continuous_cubic_sq α 0 ε).comp_continuousOn cE
  have pointwise : ∀ τ ∈ Icc x y, -2 * energyForm nu L (v τ) (u τ - v τ) -
      2 * energyPair (strongDefect nu L g0 (dv τ) (v τ)) (u τ - v τ) ≤
        2 * Real.sqrt (energy (u τ - v τ)) * cubic α 0 ε (Real.sqrt (energy (u τ - v τ))) := by
    intro τ hτ
    have hτ' := sub hτ
    have lower := coercive τ hτ' _ (admissible τ hτ')
    have cs := abs_energyPair_le (fin τ hτ').2.2.1 (fin τ hτ').1
    have E0 := energy_nonneg (u τ - v τ)
    have root := Real.sq_sqrt E0
    have r0 := Real.sqrt_nonneg (energy (u τ - v τ))
    have pair : -energyPair (strongDefect nu L g0 (dv τ) (v τ)) (u τ - v τ) ≤
        ε * Real.sqrt (energy (u τ - v τ)) :=
      (neg_le_abs _).trans (cs.trans (mul_le_mul_of_nonneg_right (resid τ hτ') r0))
    have expand : 2 * Real.sqrt (energy (u τ - v τ)) * (ε - α * Real.sqrt (energy (u τ - v τ))) =
        2 * ε * Real.sqrt (energy (u τ - v τ)) - 2 * α * energy (u τ - v τ) := by
      linear_combination (-2 * α) * root
    rw [cubic_zero, expand]
    linarith
  have mono := intervalIntegral.integral_mono_on hxy ((((ii cQ).const_mul (-2)).sub
    ((ii cR).const_mul 2))) (ii cF) pointwise
  rw [intervalIntegral.integral_sub ((ii cQ).const_mul (-2)) ((ii cR).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  linarith

/-- The moving-centre envelope on a cell (Theorem M, M1 to M4): with `Q_(v r) ≥ α E`, `α > 0`
and `√E(r_v r) ≤ ε` on `[a, b]`, `√E(e t) ≤ ε/α + (√E(e a) - ε/α) e^(-α (t - a))` there. -/
theorem moving_decay {nu ρ M T a b α ε : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (support : Supported Λ u0) (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cell : Cell s0 T v dv a b) (vsupport : ∀ r ∈ Icc a b, Supported Λ (v r))
    (coercive : ∀ r ∈ Icc a b, Coercive nu L Λ (v r) α) (rate : 0 < α)
    (resid : ∀ r ∈ Icc a b, Real.sqrt (energy (strongDefect nu L g0 (dv r) (v r))) ≤ ε) :
    ∀ t ∈ Icc a b, Real.sqrt (energy (u t - v t)) ≤ ε / α +
      (Real.sqrt (energy (u a - v a)) - ε / α) * Real.exp (-(α * (t - a))) := by
  obtain ⟨cE, major⟩ := moving_majorant_integral viscous radius gfinite sol support gsupport ref
    cell vsupport coercive resid
  have ε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (resid a ⟨le_rfl, cell.order⟩)
  have top : a + (b - a) = b := by ring
  have cE' : ContinuousOn (fun r => energy (u r - v r)) (Icc a (a + (b - a))) := by
    rw [top]; exact cE
  have sb := Majorant.slope_bound_of_integral (continuous_cubic_sq α 0 ε) cE'
    fun x hx y hy => major x y hx.1 hy.1 (by linarith [hy.2])
  intro t ht
  exact decay_sq rate ε0 cE' sb t (by rw [top]; exact ht)

/-! ### Across the cells -/

/-- The node recurrence: if on each cell `[τ c, τ (c + 1)]`, `c < n`, a function obeys the
envelope from its value at the node, and `D (c + 1) ≥ ε_c/α_c + (D c - ε_c/α_c) e^(-α_c h_c)`
with `D 0 ≥ f (τ 0)`, then `f (τ c) ≤ D c` for `c ≤ n` and the envelope from `D c` holds on
every cell. -/
theorem node_recurrence {n : ℕ} {f : ℝ → ℝ} {τ α ε D : ℕ → ℝ}
    (envelope : ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)),
      f t ≤ ε c / α c + (f (τ c) - ε c / α c) * Real.exp (-(α c * (t - τ c))))
    (start : f (τ 0) ≤ D 0)
    (step : ∀ c < n, ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (τ (c + 1) - τ c))) ≤
      D (c + 1)) (order : ∀ c < n, τ c ≤ τ (c + 1)) :
    (∀ c ≤ n, f (τ c) ≤ D c) ∧ ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)),
      f t ≤ ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (t - τ c))) := by
  have lift : ∀ c < n, f (τ c) ≤ D c → ∀ t ∈ Icc (τ c) (τ (c + 1)),
      f t ≤ ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (t - τ c))) :=
    fun c hc node t ht => (envelope c hc t ht).trans (by
      have := mul_le_mul_of_nonneg_right (sub_le_sub_right node (ε c / α c))
        (Real.exp_pos (-(α c * (t - τ c)))).le
      linarith)
  have nodes : ∀ c ≤ n, f (τ c) ≤ D c := by
    intro c
    induction c with
    | zero => exact fun _ => start
    | succ c ih =>
      intro hc
      have hc' : c < n := hc
      exact (lift c hc' (ih hc'.le) (τ (c + 1)) ⟨order c hc', le_rfl⟩).trans (step c hc')
  exact ⟨nodes, fun c hc => lift c hc (nodes c hc.le)⟩

/-- The moving-centre envelope across `n` cells: on cells `[τ c, τ (c + 1)] ⊆ [0, T]` with
derivatives `dv c`, coercivity `α c > 0` and defect bounds `ε c`, a node sequence with
`D 0 ≥ √E(e (τ 0))` and `D (c + 1) ≥ ε_c/α_c + (D c - ε_c/α_c) e^(-α_c (τ (c+1) - τ c))`
dominates `√E(e)` at the nodes, and on each cell
`√E(e t) ≤ ε_c/α_c + (D c - ε_c/α_c) e^(-α_c (t - τ c))`. -/
theorem moving_envelope {nu ρ M T : ℝ} {n : ℕ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v : ℝ → Coeff} {dv : ℕ → ℝ → Coeff} {τ α ε D : ℕ → ℝ}
    (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cells : ∀ c < n, Cell s0 T v (dv c) (τ c) (τ (c + 1)))
    (vsupport : ∀ r ∈ Icc 0 T, Supported Λ (v r))
    (coercive : ∀ c < n, ∀ r ∈ Icc (τ c) (τ (c + 1)), Coercive nu L Λ (v r) (α c))
    (rate : ∀ c < n, 0 < α c)
    (resid : ∀ c < n, ∀ r ∈ Icc (τ c) (τ (c + 1)),
      Real.sqrt (energy (strongDefect nu L g0 (dv c r) (v r))) ≤ ε c)
    (start : Real.sqrt (energy (u (τ 0) - v (τ 0))) ≤ D 0)
    (step : ∀ c < n, ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (τ (c + 1) - τ c))) ≤
      D (c + 1)) :
    (∀ c ≤ n, Real.sqrt (energy (u (τ c) - v (τ c))) ≤ D c) ∧
      ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), Real.sqrt (energy (u t - v t)) ≤
        ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (t - τ c))) :=
  node_recurrence (f := fun t => Real.sqrt (energy (u t - v t)))
    (fun c hc => moving_decay viscous radius gfinite sol support gsupport ref (cells c hc)
      (fun r hr => vsupport r ((cells c hc).sub hr)) (coercive c hc) (rate c hc) (resid c hc))
    start step fun c hc => (cells c hc).order

end Navier.Stokes3Analytic.TubeEnergy

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.strongDefect_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.strongDefect_zero

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.Cell.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.Cell.sub

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.normRho_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.normRho_finite

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.Reference.pathIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.Reference.pathIn

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.Cell.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.Cell.bound

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.path_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.path_energy

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.path_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.path_continuity

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_majorant

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.pair_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.pair_add

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.pair_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.pair_sub

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.drive_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.drive_split

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_regular

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_identity

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_majorant_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_majorant_integral

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_decay

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.node_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.node_recurrence

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.moving_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.moving_envelope
