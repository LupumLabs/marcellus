import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls

/-! A smooth divergence-free frozen field whose actual normal rate agrees
with the prescribed moving graph throughout the slab. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls

open Real Set Filter
open scoped BigOperators Interval ContDiff Topology

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Flat at the bed and identically one near every graph on the unit slab. -/
def cutoff (z : ℝ) : ℝ := smoothTransition (4 * (z + 7 / 8))

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem cutoffDeriv_smooth : ContDiff ℝ ∞ (deriv cutoff) :=
  (contDiff_infty_iff_deriv.mp cutoff_smooth).2

private theorem cutoff_upper {z : ℝ} (h : -(5 / 8 : ℝ) < z) : cutoff z = 1 :=
  smoothTransition.one_of_one_le (by linarith)

private theorem cutoffDeriv_upper {z : ℝ} (h : -(5 / 8 : ℝ) < z) : deriv cutoff z = 0 := by
  have near : cutoff =ᶠ[𝓝 z] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact cutoff_upper hv
  exact ((hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq near).deriv

private theorem cutoff_lower {z : ℝ} (h : z < -(7 / 8 : ℝ)) : cutoff z = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem cutoffDeriv_lower {z : ℝ} (h : z < -(7 / 8 : ℝ)) : deriv cutoff z = 0 := by
  have near : cutoff =ᶠ[𝓝 z] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds h] with v hv
    exact cutoff_lower hv
  exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq near).deriv

/-- Stream function (sin x)χ(z)/2, plus transverse shear. The field is
independent of y and of the time parametrizing the graphs. -/
def ux (z x : ℝ) : ℝ := -((1 / 2) * sin x * deriv cutoff z)
def uy (n : ℕ) (z : ℝ) : ℝ := (1 + z) ^ n
def uz (z x : ℝ) : ℝ := (1 / 2) * cos x * cutoff z

def frozenVelocity (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ux p.2.2 p.1, uy n p.2.2, uz p.2.2 p.1)

theorem velocity_smooth (n : ℕ) : ContDiff ℝ ∞ (frozenVelocity n) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cutoff p.2.2) :=
    cutoff_smooth.comp (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => deriv cutoff p.2.2) :=
    cutoffDeriv_smooth.comp (by fun_prop)
  unfold frozenVelocity ux uy uz
  fun_prop

theorem zero_at_bed {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    frozenVelocity n (x, y, -1) = 0 := by
  simp [frozenVelocity, ux, uy, uz, cutoff_lower (by norm_num : (-1 : ℝ) < -(7 / 8)),
    cutoffDeriv_lower (by norm_num : (-1 : ℝ) < -(7 / 8)), zero_pow hn.ne']

theorem divergence_free (n : ℕ) (x y z : ℝ) :
    deriv (ux z) x + deriv (fun _ : ℝ => uy n z) y + deriv (fun d => uz d x) z = 0 := by
  have hx : HasDerivAt (ux z) (-((1 / 2 : ℝ) * cos x * deriv cutoff z)) x :=
    (((hasDerivAt_sin x).const_mul (1 / 2)).mul_const (deriv cutoff z)).neg
  have cut := (cutoff_smooth.differentiable (by simp) z).hasDerivAt
  have hz : HasDerivAt (fun d => uz d x) ((1 / 2 : ℝ) * cos x * deriv cutoff z) z :=
    cut.const_mul ((1 / 2 : ℝ) * cos x)
  rw [hx.deriv, hz.deriv, deriv_const, add_zero, neg_add_cancel]

/-- The upward normal is unnormalized, as required for projected-area work. -/
def normalRate (t x : ℝ) : ℝ :=
  uz (graph t x) x - deriv (graph t) x * ux (graph t x) x

theorem kinematic_compatibility {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    normalRate t x = deriv (fun q => graph q x) t := by
  have h : -(5 / 8 : ℝ) < graph t x := by
    have lower := (graph_bounds ht x).1
    linarith
  rw [(graph_rate t x).deriv]
  simp only [normalRate, graphRate, ux, uz, cutoffDeriv_upper h, cutoff_upper h, mul_zero,
    neg_zero, sub_zero, mul_one]
  ring

def compatibleDensity (n : ℕ) (z x : ℝ) : ℝ :=
  (1 / 2) * (ux z x ^ 2 + uy n z ^ 2 + uz z x ^ 2)

private theorem density_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => compatibleDensity n p.2 p.1) := by
  have hc : Continuous (fun p : ℝ × ℝ => cutoff p.2) :=
    cutoff_smooth.continuous.comp continuous_snd
  have hd : Continuous (fun p : ℝ × ℝ => deriv cutoff p.2) :=
    cutoffDeriv_smooth.continuous.comp continuous_snd
  unfold compatibleDensity ux uy uz
  fun_prop

private theorem density_near_top (n : ℕ) {z : ℝ} (h : -(5 / 8 : ℝ) < z) (x : ℝ) :
    compatibleDensity n z x = shearDensity n z + cos x ^ 2 / 8 := by
  simp only [compatibleDensity, ux, uy, uz, shearDensity, cutoffDeriv_upper h, cutoff_upper h,
    mul_zero, neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_one, ← pow_mul]
  rw [Nat.mul_comm n 2]
  ring

def compatibleTrace (n : ℕ) (t : ℝ) : ℝ :=
  meanX (fun x => compatibleDensity n (graph t x) x * normalRate t x)

private theorem meanX_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanX (fun x => f x + g x) = meanX f + meanX g := by
  unfold meanX
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]

theorem compatible_trace (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    compatibleTrace n t = shearTrace n t := by
  unfold compatibleTrace shearTrace
  have split (x : ℝ) :
      compatibleDensity n (graph t x) x * normalRate t x =
        shearDensity n (graph t x) * graphRate x + (1 / 16 : ℝ) * cos x ^ 3 := by
    have h : -(5 / 8 : ℝ) < graph t x := by
      have lower := (graph_bounds ht x).1
      linarith
    rw [density_near_top n h, kinematic_compatibility ht x, (graph_rate t x).deriv]
    unfold graphRate
    ring
  have cont : Continuous (fun x => shearDensity n (graph t x) * graphRate x) := by
    unfold shearDensity graphRate graph
    fun_prop
  rw [funext split, meanX_add cont (by fun_prop), meanX_mul]
  change _ + (1 / 16 : ℝ) * cosMoment 3 = _
  rw [cosMoment_three, mul_zero, add_zero]

def energy (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  meanX (fun x => ∫ z in (-1 : ℝ)..graph t x, f z x)

private theorem column_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.2 p.1)) (a t : ℝ) :
    Continuous (fun x => ∫ z in a..graph t x, f z x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf (by unfold graph; fun_prop)

/-- Subtracting the common bed integral gives the signed swept strip. -/
theorem energy_change_eq_swept {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.2 p.1)) (t : ℝ) :
    energy f t - energy f 0 = meanX (fun x => ∫ z in (0 : ℝ)..graph t x, f z x) := by
  unfold energy
  rw [← meanX_sub (column_continuous hf (-1) t) (column_continuous hf (-1) 0)]
  congr 1
  funext x
  have cont : Continuous (fun z => f z x) := hf.comp (show Continuous (fun z : ℝ => (x, z)) by fun_prop)
  rw [show graph 0 x = 0 by simp [graph] ]
  exact intervalIntegral.integral_interval_sub_left
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)

theorem compatible_swept (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    energy (compatibleDensity n) t - energy (compatibleDensity n) 0 =
      shearEnergy n t - shearEnergy n 0 := by
  have shear_cont : Continuous (fun p : ℝ × ℝ => shearDensity n p.2) := by
    unfold shearDensity
    fun_prop
  change _ = energy (fun z _ => shearDensity n z) t - energy (fun z _ => shearDensity n z) 0
  rw [energy_change_eq_swept (density_continuous n), energy_change_eq_swept shear_cont]
  have split (x : ℝ) :
      (∫ z in (0 : ℝ)..graph t x, compatibleDensity n z x) =
        (∫ z in (0 : ℝ)..graph t x, shearDensity n z) + (t / 16) * cos x ^ 3 := by
    have contact (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) (graph t x)) :
        compatibleDensity n z x = shearDensity n z + cos x ^ 2 / 8 := by
      have lower := (graph_bounds ht x).1
      have in_strip := hz.1
      change min (0 : ℝ) (graph t x) ≤ z at in_strip
      have minimum : -(1 / 2 : ℝ) ≤ min 0 (graph t x) := le_min (by norm_num) lower
      exact density_near_top n (by linarith [minimum.trans in_strip]) x
    have cf : Continuous (shearDensity n) := by unfold shearDensity; fun_prop
    rw [intervalIntegral.integral_congr (fun z hz => contact z hz),
      intervalIntegral.integral_add (cf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold graph
    ring
  rw [funext split, meanX_add (column_continuous shear_cont 0 t) (by fun_prop), meanX_mul]
  change _ + (t / 16) * cosMoment 3 = _
  rw [cosMoment_three, mul_zero, add_zero]

private theorem compatible_radau (n : ℕ) : radau (compatibleTrace n) = radau (shearTrace n) := by
  unfold radau
  rw [compatible_trace n (show (1 / 3 : ℝ) ∈ Icc 0 1 by norm_num [mem_Icc]),
    compatible_trace n (show (1 : ℝ) ∈ Icc 0 1 by norm_num [mem_Icc])]

theorem compatible_control :
    radau (compatibleTrace 1) = 1 / 16 ∧
      energy (compatibleDensity 1) 1 - energy (compatibleDensity 1) 0 = 1 / 16 := by
  rw [compatible_radau, compatible_swept 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num [mem_Icc])]
  exact linear_shear_control

theorem compatible_excess :
    radau (compatibleTrace 2) = 53 / 384 ∧
      energy (compatibleDensity 2) 1 - energy (compatibleDensity 2) 0 = 35 / 256 ∧
      radau (compatibleTrace 2) -
        (energy (compatibleDensity 2) 1 - energy (compatibleDensity 2) 0) = 1 / 768 := by
  rw [compatible_radau, compatible_swept 2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num [mem_Icc])]
  exact quadratic_shear_excess

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls
