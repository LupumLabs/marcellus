import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.Mild

/-! The coefficient energy class of weak solutions from zero.

`CoeffEnergySolution nu L T u0 g w` is the coefficient energy-from-zero class of weak solutions on
`[0, T]` with datum `u0` and the time-independent projected forcing `g`. The class contains complex
coefficient paths. Identifying its real paths for a mean-zero datum and forcing with distributional
Leray-Hopf solutions on the torus satisfying the energy inequality from zero is an external
assumption. Every mode is continuous on `[0, T]`. The energy is finite and uniformly bounded.
The field is solenoidal at every time. The dissipation `∫_0^T ∑ |kappa l|² ‖w l‖²` is finite
as an `ℝ≥0∞` integral of an `ℝ≥0∞` mode sum. Every mode satisfies the projected integral equation
from `0`. The energy inequality from `0` holds at every time, in reals after finiteness.
No reality, mean zero, norm continuity in `ℓ²` or pointwise enstrophy bound is asked of `w`. The force work
`⟨g, w s⟩ = energyPair g (w s)` is a real sum. Finite energy of `g` makes it absolutely
convergent; that is a separate hypothesis of the theorems that use the force work, and the lemmas of
this file do not need it.

The fields carry no integrability or summability of the nonlinear term: they are theorems here.
`norm_B_le` bounds `‖B a b l‖ ≤ |kappa l| √E(a) √E(b)` for solenoidal `a` and `a`, `b` of finite
energy (Cauchy-Schwarz after moving the derivative to the output frequency), with absolute
convergence of the inner series. For a path with continuous modes, solenoidal and of finite energy
on a measurable set, `aestronglyMeasurable_B` makes `s ↦ B(w s, w s) l` almost everywhere strongly
measurable there, as the limit along finite sets of modes of continuous partial sums;
`CoeffEnergySolution.integrableOn_rhs` then makes the whole mode integrand integrable on `[0, T]`,
so the equation is not satisfied through the junk value of a nonintegrable interval integral.
From the equation: every time is mean zero for a mean-zero datum and forcing
(`CoeffEnergySolution.meanZero`), and `w 0 = u0` for `0 ≤ T` (`CoeffEnergySolution.initial`). -/

namespace Navier.Stokes3Analytic.WeakStrong

open Set Filter Topology MeasureTheory Bilinear Energy
open scoped ENNReal

/-! ### Dissipation in `ℝ≥0∞` -/

/-- The enstrophy `∑ |kappa l|² ‖w l‖²` as an `ℝ≥0∞` sum, meaningful without summability. -/
noncomputable def modeDiss (L : Lengths) (w : Coeff) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2)

/-- The dissipation `∫_(0, t] modeDiss L (w s) ds` in `ℝ≥0∞`. -/
noncomputable def diss (L : Lengths) (w : ℝ → Coeff) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t, modeDiss L (w s)

/-- Weak solutions in the coefficient energy class from zero on `[0, T]`, with datum `u0` and the
time-independent projected forcing `g`. -/
structure CoeffEnergySolution (nu : ℝ) (L : Lengths) (T : ℝ) (u0 g : Coeff) (w : ℝ → Coeff) :
    Prop where
  continuous : ∀ l, ContinuousOn (fun t => w t l) (Icc 0 T)
  finite : ∀ t ∈ Icc 0 T, InE (w t)
  bounded : ∃ C, ∀ t ∈ Icc 0 T, energy (w t) ≤ C
  solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (w t)
  dissipation : diss L w T ≠ ∞
  equation : ∀ l, ∀ t ∈ Icc 0 T, w t l = u0 l + ∫ s in (0 : ℝ)..t,
    (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l + g l)
  energy_le : ∀ t ∈ Icc 0 T, energy (w t) + 2 * nu * (diss L w t).toReal ≤
    energy u0 + 2 * ∫ s in (0 : ℝ)..t, energyPair g (w s)

/-! ### Sums -/

/-- Cauchy-Schwarz for nonnegative families with summable squares. -/
theorem tsum_mul_le_sqrt {ι : Type*} {f g : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : Summable fun i => f i ^ 2) (hg : Summable fun i => g i ^ 2) :
    (Summable fun i => f i * g i) ∧
      ∑' i, f i * g i ≤ √(∑' i, f i ^ 2) * √(∑' i, g i ^ 2) := by
  have bound : ∀ s : Finset ι, ∑ i ∈ s, f i * g i ≤ √(∑' i, f i ^ 2) * √(∑' i, g i ^ 2) :=
    fun s => (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans (mul_le_mul
      (Real.sqrt_le_sqrt (hf.sum_le_tsum s fun _ _ => sq_nonneg _))
      (Real.sqrt_le_sqrt (hg.sum_le_tsum s fun _ _ => sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have nonneg : 0 ≤ fun i => f i * g i := fun i => mul_nonneg (hf0 i) (hg0 i)
  exact ⟨summable_of_sum_le nonneg bound, Real.tsum_le_of_sum_le nonneg bound⟩

/-- One coefficient is bounded by the energy: `‖z l‖ ≤ √E(z)`. -/
theorem norm_le_sqrt_energy {z : Coeff} (hz : InE z) (l : Mode) : ‖z l‖ ≤ √(energy z) :=
  Real.le_sqrt_of_sq_le (hz.le_tsum l fun _ _ => sq_nonneg _)

/-- The bilinear term of finite-energy fields: for solenoidal `a` the inner series converges
absolutely and `‖B a b l‖ ≤ |kappa l| √E(a) √E(b)`. -/
theorem norm_B_le {L : Lengths} {a b : Coeff} (sa : Solenoidal L a) (ha : InE a) (hb : InE b)
    (l : Mode) : (Summable fun m => ‖term L a b l m‖) ∧
      ‖B L a b l‖ ≤ ‖kappa L l‖ * (√(energy a) * √(energy b)) := by
  have sa' : Summable fun m => ‖a (l - m)‖ ^ 2 :=
    ((Equiv.subLeft l).summable_iff (f := fun k => ‖a k‖ ^ 2)).mpr ha
  have ea : ∑' m, ‖a (l - m)‖ ^ 2 = energy a := (Equiv.subLeft l).tsum_eq fun k => ‖a k‖ ^ 2
  obtain ⟨summable, le⟩ := tsum_mul_le_sqrt (f := fun m => ‖a (l - m)‖) (g := fun m => ‖b m‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) sa' hb
  obtain ⟨inner, bound⟩ := Mild.norm_B_le_output sa b l summable
  rw [ea] at le
  exact ⟨inner, bound.trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))⟩

/-- `modeDiss` is the real enstrophy under its summability. -/
theorem modeDiss_eq {L : Lengths} {z : Coeff} (hz : InD L z) :
    modeDiss L z = ENNReal.ofReal (enstrophy L z) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hz).symm

/-- A finite `modeDiss` is a summable enstrophy. -/
theorem inD_of_modeDiss {L : Lengths} {z : Coeff} (finite : modeDiss L z ≠ ∞) : InD L z :=
  (ENNReal.summable_toReal finite).congr fun _ => ENNReal.toReal_ofReal (by positivity)

theorem toReal_modeDiss {L : Lengths} {z : Coeff} (hz : InD L z) :
    (modeDiss L z).toReal = enstrophy L z := by
  rw [modeDiss_eq hz]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)

/-! ### Measurability -/

/-- A mode sum of almost everywhere strongly measurable functions, summable almost everywhere,
is almost everywhere strongly measurable: the limit of its partial sums along finite sets. -/
theorem aestronglyMeasurable_tsum {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f : Mode → ℝ → E} (meas : ∀ m, AEStronglyMeasurable (f m) μ)
    (summable : ∀ᵐ t ∂μ, Summable fun m => f m t) :
    AEStronglyMeasurable (fun t => ∑' m, f m t) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset Mode)))
    (f := fun s t => ∑ m ∈ s, f m t) (fun s => Finset.aestronglyMeasurable_fun_sum s
      fun m _ => meas m) ?_
  filter_upwards [summable] with t ht
  exact ht.hasSum

theorem continuous_leray (L : Lengths) (l : Mode) : Continuous (leray L l) := by
  by_cases zero : l = 0
  · have : leray L l = fun _ => 0 := funext fun v => by simp [leray, zero]
    rw [this]
    exact continuous_const
  · have : leray L l = (ℂ ∙ kappaC L l)ᗮ.starProjection :=
      funext fun v => leray_eq_starProjection L zero v
    rw [this]
    exact ContinuousLinearMap.continuous _

theorem continuousOn_term {L : Lengths} {S : Set ℝ} {a b : ℝ → Coeff}
    (ca : ∀ l, ContinuousOn (fun t => a t l) S) (cb : ∀ l, ContinuousOn (fun t => b t l) S)
    (l m : Mode) : ContinuousOn (fun t => term L (a t) (b t) l m) S := by
  have form : (fun t => term L (a t) (b t) l m) =
      fun t => Complex.I • (inner ℂ (kappaC L m) (a t (l - m)) • b t m) :=
    funext fun t => by simp only [term, dot_eq_inner]
  rw [form]
  exact ((continuousOn_const.inner (ca (l - m))).smul (cb m)).const_smul Complex.I

/-- The bilinear mode `s ↦ B(w s, w s) l` of a path with continuous modes, solenoidal and of
finite energy on a measurable set `S`, is almost everywhere strongly measurable on `S`. -/
theorem aestronglyMeasurable_B {L : Lengths} {S : Set ℝ} {w : ℝ → Coeff} (hS : MeasurableSet S)
    (cont : ∀ l, ContinuousOn (fun t => w t l) S) (sol : ∀ t ∈ S, Solenoidal L (w t))
    (fin : ∀ t ∈ S, InE (w t)) (l : Mode) :
    AEStronglyMeasurable (fun t => B L (w t) (w t) l) (volume.restrict S) := by
  have conv : AEStronglyMeasurable (fun t => convolve L (w t) (w t) l) (volume.restrict S) :=
    aestronglyMeasurable_tsum (fun m => (continuousOn_term cont cont l m).aestronglyMeasurable hS)
      (ae_restrict_of_forall_mem hS fun t ht =>
        (norm_B_le (sol t ht) (fin t ht) (fin t ht) l).1.of_norm)
  exact (continuous_leray L l).comp_aestronglyMeasurable conv

/-- The dissipation density of a path with continuous modes on a measurable set `S` is almost
everywhere measurable on `S`. -/
theorem aemeasurable_modeDiss {L : Lengths} {S : Set ℝ} {w : ℝ → Coeff} (hS : MeasurableSet S)
    (cont : ∀ l, ContinuousOn (fun t => w t l) S) :
    AEMeasurable (fun t => modeDiss L (w t)) (volume.restrict S) :=
  AEMeasurable.tsum fun l => ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuousOn_const.mul ((cont l).norm.pow 2)).aemeasurable hS)

/-! ### The class -/

namespace CoeffEnergySolution

variable {nu T : ℝ} {L : Lengths} {u0 g : Coeff} {w : ℝ → Coeff}

/-- The mode integrand is integrable on `[0, T]`: it is almost everywhere strongly measurable and
bounded by `|ν| |kappa l|² √C + |kappa l| √C √C + ‖g l‖`, `C` a bound of the energy. -/
theorem integrableOn_rhs (h : CoeffEnergySolution nu L T u0 g w) (l : Mode) :
    IntegrableOn (fun s => ((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l + g l)
      (Icc 0 T) := by
  obtain ⟨C, hC⟩ := h.bounded
  have meas : AEStronglyMeasurable
      (fun s => ((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l + g l)
      (volume.restrict (Icc 0 T)) :=
    ((((h.continuous l).const_smul _).aestronglyMeasurable measurableSet_Icc).sub
      (aestronglyMeasurable_B measurableSet_Icc h.continuous h.solenoidal h.finite l)).add
      aestronglyMeasurable_const
  refine IntegrableOn.of_bound measure_Icc_lt_top meas
    (|nu| * ‖kappa L l‖ ^ 2 * √C + ‖kappa L l‖ * (√C * √C) + ‖g l‖)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_)
  have hE := hC s hs
  have hw := h.finite s hs
  have c1 : ‖w s l‖ ≤ √C := (norm_le_sqrt_energy hw l).trans (Real.sqrt_le_sqrt hE)
  have c2 : ‖B L (w s) (w s) l‖ ≤ ‖kappa L l‖ * (√C * √C) :=
    (norm_B_le (h.solenoidal s hs) hw hw l).2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (norm_nonneg _))
  have c0 : ‖((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l‖ ≤ |nu| * ‖kappa L l‖ ^ 2 * √C := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg ‖kappa L l‖)]
    exact mul_le_mul_of_nonneg_left c1 (by positivity)
  calc _ ≤ ‖((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l‖ + ‖g l‖ :=
        norm_add_le _ _
    _ ≤ ‖((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l‖ + ‖B L (w s) (w s) l‖ + ‖g l‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by linarith

/-- The mode integrand is interval integrable on `[0, t]` for `t ∈ [0, T]`. -/
theorem intervalIntegrable_rhs (h : CoeffEnergySolution nu L T u0 g w) (l : Mode) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable
      (fun s => ((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l + g l)
      volume 0 t :=
  ((h.integrableOn_rhs l).mono_set (by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable

/-- The datum is attained: `w 0 = u0`. -/
theorem initial (h : CoeffEnergySolution nu L T u0 g w) (hT : 0 ≤ T) : w 0 = u0 := by
  funext l
  rw [h.equation l 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]

/-- For a mean-zero datum and forcing every time is mean zero: the zero mode of the integrand is
`g 0 = 0`, since `kappa 0 = 0` and `B(w s, w s) 0 = 0`. -/
theorem meanZero (h : CoeffEnergySolution nu L T u0 g w) (mean0 : MeanZero u0)
    (gmean : MeanZero g) : ∀ t ∈ Icc 0 T, MeanZero (w t) := by
  intro t ht
  have zero : ∀ s, ((-(nu * ‖kappa L 0‖ ^ 2) : ℝ) : ℂ) • w s 0 - B L (w s) (w s) 0 + g 0 = 0 :=
    fun s => by
      rw [show B L (w s) (w s) 0 = 0 from B_meanZero L _ _, show g 0 = 0 from gmean, kappa_zero]
      simp
  rw [MeanZero, h.equation 0 t ht]
  simp only [zero, intervalIntegral.integral_zero, add_zero]
  exact mean0

/-- Restriction to a shorter interval. -/
theorem mono (h : CoeffEnergySolution nu L T u0 g w) {T' : ℝ} (le : T' ≤ T) :
    CoeffEnergySolution nu L T' u0 g w where
  continuous l := (h.continuous l).mono (Icc_subset_Icc le_rfl le)
  finite t ht := h.finite t ⟨ht.1, ht.2.trans le⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun t ht => hC t ⟨ht.1, ht.2.trans le⟩⟩
  solenoidal t ht := h.solenoidal t ⟨ht.1, ht.2.trans le⟩
  dissipation := ne_top_of_le_ne_top h.dissipation
    (lintegral_mono_set (Ioc_subset_Ioc_right le))
  equation l t ht := h.equation l t ⟨ht.1, ht.2.trans le⟩
  energy_le t ht := h.energy_le t ⟨ht.1, ht.2.trans le⟩

end CoeffEnergySolution

end Navier.Stokes3Analytic.WeakStrong

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.WeakStrong.tsum_mul_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.tsum_mul_le_sqrt

/-- info: 'Navier.Stokes3Analytic.WeakStrong.norm_le_sqrt_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.norm_le_sqrt_energy

/-- info: 'Navier.Stokes3Analytic.WeakStrong.norm_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.norm_B_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.modeDiss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.modeDiss_eq

/-- info: 'Navier.Stokes3Analytic.WeakStrong.inD_of_modeDiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.inD_of_modeDiss

/-- info: 'Navier.Stokes3Analytic.WeakStrong.toReal_modeDiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.toReal_modeDiss

/-- info: 'Navier.Stokes3Analytic.WeakStrong.aestronglyMeasurable_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.aestronglyMeasurable_tsum

/-- info: 'Navier.Stokes3Analytic.WeakStrong.continuous_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.continuous_leray

/-- info: 'Navier.Stokes3Analytic.WeakStrong.continuousOn_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.continuousOn_term

/-- info: 'Navier.Stokes3Analytic.WeakStrong.aestronglyMeasurable_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.aestronglyMeasurable_B

/-- info: 'Navier.Stokes3Analytic.WeakStrong.aemeasurable_modeDiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.aemeasurable_modeDiss

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_rhs

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.intervalIntegrable_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.intervalIntegrable_rhs

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.initial

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.meanZero

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.mono
