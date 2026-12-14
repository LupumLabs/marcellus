import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Order

/-! # Short-interval growth of the graph action

The product estimate for an absolutely continuous perturbation with two zero endpoint values
has coefficient `(b - a) / 4`. Split at the midpoint and use the square of the accumulated
absolute derivative on each half.

At each progress value, first change the height at the reference slope, then change the slope
at the competitor height. Separate height convexity and strong slope convexity give the two
tangent estimates. The mixed bound controls the cost of moving the slope derivative back to
the reference height.

Graph minimality supplies the sign of the first variation once the action of the feasible
segment has the claimed derivative at zero.
-/

open MeasureTheory Set Filter
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

private theorem integral_sq_bound {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hsq : IntervalIntegrable (fun s => f s ^ 2) volume a b) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, f s ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let H := b - a
  let A := ∫ s in a..b, f s
  have hH : 0 < H := sub_pos.2 hab
  have hn : 0 ≤ ∫ s in a..b, (H * f s - A) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun s _ => sq_nonneg (H * f s - A)
  let g : ℝ → ℝ := fun s => H ^ 2 * f s ^ 2
  let k : ℝ → ℝ := fun s => (2 * H * A) * f s
  have hg : IntervalIntegrable g volume a b := hsq.const_mul (H ^ 2)
  have hk : IntervalIntegrable k volume a b := hf.const_mul (2 * H * A)
  simp_rw [show ∀ s, (H * f s - A) ^ 2 = g s - k s + A ^ 2 from fun s => by
    dsimp [g, k]; ring] at hn
  rw [intervalIntegral.integral_add (hg.sub hk) intervalIntegrable_const,
    intervalIntegral.integral_sub hg hk] at hn
  simp only [g, k,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hn
  change A ^ 2 ≤ H * ∫ s in a..b, f s ^ 2
  apply le_of_mul_le_mul_left _ hH
  change 0 ≤ H ^ 2 * (∫ s in a..b, f s ^ 2) - (2 * H * A) * A + H * A ^ 2 at hn
  nlinarith only [hn]

private theorem integral_abs_mul_deriv_one_end {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hh : AbsolutelyContinuousOnInterval h a b) (hend : h a = 0 ∨ h b = 0)
    (hsq : IntervalIntegrable (fun s => (deriv h s) ^ 2) volume a b) :
    (∫ s in a..b, |h s * deriv h s|) ≤ (b - a) / 2 * ∫ s in a..b, (deriv h s) ^ 2 := by
  let f : ℝ → ℝ := fun s => |deriv h s|
  let V : ℝ → ℝ := fun s => ∫ t in a..s, f t
  have hf : IntervalIntegrable f volume a b := hh.intervalIntegrable_deriv.abs
  have ha : a ∈ uIcc a b := by simp
  have hV : AbsolutelyContinuousOnInterval V a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral ha
  have hVa : V a = 0 := by simp [V]
  have hVf := hf.continuousOn_mul hV.continuousOn
  have hprod : IntervalIntegrable (fun s => |h s * deriv h s|) volume a b := by
    simpa only [abs_mul] using hf.continuousOn_mul hh.continuousOn.abs
  have hhalf : ∫ s in a..b, V s * f s = (V b) ^ 2 / 2 := by
    have hcalc := hV.integral_deriv_mul_eq_sub hV
    have heq : ∫ s in a..b, (deriv V s * V s + V s * deriv V s) =
        ∫ s in a..b, 2 * (V s * f s) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hf.ae_hasDerivAt_integral] with s hs hmem
      have hd : deriv V s = f s := (hs (uIoc_subset_uIcc hmem) a ha).deriv
      rw [hd]
      ring
    rw [heq, intervalIntegral.integral_const_mul, hVa] at hcalc
    linarith only [hcalc]
  have sub_left (s : ℝ) (hs : s ∈ Icc a b) : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hs.2
  have sub_right (s : ℝ) (hs : s ∈ Icc a b) : uIcc s b ⊆ uIcc a b := by
    rw [uIcc_of_le hs.2, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 le_rfl
  have hfirst : (∫ s in a..b, |h s * deriv h s|) ≤ (V b) ^ 2 / 2 := by
    rcases hend with hzero | hzero
    · rw [← hhalf]
      apply intervalIntegral.integral_mono_on hab hprod hVf
      intro s hs
      have hbnd := intervalIntegral.abs_integral_le_integral_abs (f := deriv h) (μ := volume) hs.1
      rw [(hh.mono (sub_left s hs)).integral_deriv_eq_sub, hzero, sub_zero] at hbnd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
    · have hright : ∫ s in a..b, (V b - V s) * f s = (V b) ^ 2 / 2 := by
        simp_rw [sub_mul]
        rw [intervalIntegral.integral_sub (hf.const_mul (V b)) hVf,
          intervalIntegral.integral_const_mul, hhalf]
        change V b * V b - (V b) ^ 2 / 2 = (V b) ^ 2 / 2
        ring
      rw [← hright]
      apply intervalIntegral.integral_mono_on hab hprod
        (hf.continuousOn_mul (continuousOn_const.sub hV.continuousOn))
      intro s hs
      have hbnd := intervalIntegral.abs_integral_le_integral_abs (f := deriv h) (μ := volume) hs.2
      rw [(hh.mono (sub_right s hs)).integral_deriv_eq_sub, hzero, zero_sub, abs_neg] at hbnd
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (sub_left s hs)) (hf.mono_set (sub_right s hs))
      have heq : (∫ t in s..b, f t) = V b - V s := by
        change V s + (∫ t in s..b, f t) = V b at hsum
        linarith only [hsum]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbnd.trans_eq heq) (abs_nonneg _)
  have henergy : (fun s => f s ^ 2) = fun s => (deriv h s) ^ 2 := by
    funext s
    exact sq_abs _
  have hsecond := integral_sq_bound hab hf (henergy ▸ hsq)
  rw [henergy] at hsecond
  exact hfirst.trans (by linarith only [hsecond])

/-- The two-endpoint Opial inequality for an absolutely continuous real perturbation with
square-integrable derivative. -/
theorem integral_abs_mul_deriv_le {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hh : AbsolutelyContinuousOnInterval h a b) (ha : h a = 0) (hb : h b = 0)
    (hsq : IntervalIntegrable (fun s => (deriv h s) ^ 2) volume a b) :
    (∫ s in a..b, |h s * deriv h s|) ≤ (b - a) / 4 * ∫ s in a..b, (deriv h s) ^ 2 := by
  let c := (a + b) / 2
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have sub₁ : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hcb
  have sub₂ : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hcb, uIcc_of_le hab]
    exact Icc_subset_Icc hac le_rfl
  have hprod : IntervalIntegrable (fun s => |h s * deriv h s|) volume a b := by
    simpa only [abs_mul] using hh.intervalIntegrable_deriv.abs.continuousOn_mul hh.continuousOn.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hprod.mono_set sub₁) (hprod.mono_set sub₂),
    ← intervalIntegral.integral_add_adjacent_intervals (hsq.mono_set sub₁) (hsq.mono_set sub₂)]
  have width₁ : (c - a) / 2 = (b - a) / 4 := by dsimp [c]; ring
  have width₂ : (b - c) / 2 = (b - a) / 4 := by dsimp [c]; ring
  have hleft := integral_abs_mul_deriv_one_end hac (hh.mono sub₁) (Or.inl ha) (hsq.mono_set sub₁)
  have hright := integral_abs_mul_deriv_one_end hcb (hh.mono sub₂) (Or.inr hb) (hsq.mono_set sub₂)
  rw [width₁] at hleft
  rw [width₂] at hright
  rw [mul_add]
  exact add_le_add hleft hright

private theorem convex_tangent_real {f : ℝ → ℝ} {D : Set ℝ} {x z d : ℝ}
    (hcvx : ConvexOn ℝ D f) (hx : x ∈ D) (hz : z ∈ D) (hd : HasDerivAt f d x) :
    f x + d * (z - x) ≤ f z := by
  rcases lt_trichotomy x z with h | rfl | h
  · have hs := hcvx.le_slope_of_hasDerivAt hx hz h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at hs
    linarith only [hs]
  · simp
  · have hs := hcvx.slope_le_of_hasDerivAt hz hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at hs
    nlinarith only [hs]

private theorem strongConvex_tangent_real {f : ℝ → ℝ} {S : Set ℝ} {x z d m : ℝ}
    (hcvx : StrongConvexOn S m f) (hx : x ∈ S) (hz : z ∈ S) (hd : HasDerivAt f d x) :
    f x + d * (z - x) + m / 2 * (z - x) ^ 2 ≤ f z := by
  have hc : ConvexOn ℝ S (fun u => f u - m / 2 * u ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using strongConvexOn_iff_convex.1 hcvx
  have hq := ((hasDerivAt_id' x).pow 2).const_mul (m / 2)
  have ht := convex_tangent_real hc hx hz (hd.sub hq)
  simp only [Nat.cast_ofNat, mul_one] at ht
  nlinarith only [ht]

/-- Separate height convexity and strong slope convexity control the density increment,
with the height change of the slope derivative contributing the mixed error. -/
theorem short_growth_pointwise {f : ℝ → ℝ → ℝ} {D S : Set ℝ} {m K y z w v : ℝ}
    (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ S) (hv : v ∈ S)
    (hHeight : ConvexOn ℝ D (fun u => f u w)) (hSlope : StrongConvexOn S m (f z))
    (hDy : DifferentiableAt ℝ (fun u => f u w) y) (hDw : DifferentiableAt ℝ (f z) w)
    (hMixed : |deriv (f z) w - deriv (f y) w| ≤ K * |z - y|) :
    deriv (fun u => f u w) y * (z - y) + deriv (f y) w * (v - w) +
        m / 2 * (v - w) ^ 2 - K * |(z - y) * (v - w)| ≤ f z v - f y w := by
  have h₁ := convex_tangent_real hHeight hy hz hDy.hasDerivAt
  have h₂ := strongConvex_tangent_real hSlope hw hv hDw.hasDerivAt
  have hm : - (K * |(z - y) * (v - w)|) ≤ (deriv (f z) w - deriv (f y) w) * (v - w) := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMixed (abs_nonneg _)
  nlinarith only [h₁, h₂, hm]

open Join (GraphAdmissible GraphMinimal graphAction)
open JunctionCount (stateDeriv slopeDeriv)

/-- The slope gap of two admissible graphs is square-integrable, since both slopes belong
to `[0, 1]` almost everywhere. -/
theorem intervalIntegrable_sq_slope_gap {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)}
    {a b : ℝ} {Y Z : ℝ → ℝ} (hY : GraphAdmissible F W a b Y)
    (hZ : GraphAdmissible F W a b Z) :
    IntervalIntegrable (fun s => (deriv Z s - deriv Y s) ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hY.ordered]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo a b) := integrableOn_const (by simp)
  have hm : Measurable (fun s => (deriv Z s - deriv Y s) ^ 2) :=
    ((measurable_deriv Z).sub (measurable_deriv Y)).pow_const 2
  refine Integrable.mono' hc hm.aestronglyMeasurable ?_
  filter_upwards [hY.slope, hZ.slope] with s hy hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
  exact ⟨by linarith only [hz.1, hy.2], by linarith only [hz.2, hy.1]⟩

/-- Short-interval growth between admissible graphs with equal endpoints. The integrable
first variation in the direction `Z - Y` is required to be nonnegative. Height convexity,
strong slope convexity and the mixed bound hold on each feasible height slice. -/
theorem graphAction_short_growth {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {a b m K : ℝ}
    {Y Z : ℝ → ℝ} (hY : GraphAdmissible F W a b Y) (hZ : GraphAdmissible F W a b Z)
    (ha : Z a = Y a) (hb : Z b = Y b) (hK : 0 ≤ K)
    (hHeight : ∀ s ∈ Ioo a b, ∀ w ∈ Icc (0 : ℝ) 1,
      ConvexOn ℝ {y | (s, y) ∈ W} (fun y => F (s, y) w))
    (hSlope : ∀ s ∈ Ioo a b, ∀ y, (s, y) ∈ W → StrongConvexOn (Icc (0 : ℝ) 1) m (F (s, y)))
    (hDiff : ∀ s ∈ Ioo a b, ∀ y, (s, y) ∈ W → ∀ w ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun u => F (s, u) w) y ∧ DifferentiableAt ℝ (F (s, y)) w)
    (hMixed : ∀ s ∈ Ioo a b, ∀ y z, (s, y) ∈ W → (s, z) ∈ W → ∀ w ∈ Icc (0 : ℝ) 1,
      |slopeDeriv F (s, z) w - slopeDeriv F (s, y) w| ≤ K * |z - y|)
    (hVar : IntervalIntegrable (fun s =>
      stateDeriv F (s, Y s) (deriv Y s) * (Z s - Y s) +
      slopeDeriv F (s, Y s) (deriv Y s) * (deriv Z s - deriv Y s)) volume a b)
    (hFirst : 0 ≤ ∫ s in a..b, (stateDeriv F (s, Y s) (deriv Y s) * (Z s - Y s) +
      slopeDeriv F (s, Y s) (deriv Y s) * (deriv Z s - deriv Y s))) :
    (m / 2 - K * (b - a) / 4) * (∫ s in a..b, (deriv Z s - deriv Y s) ^ 2) ≤
      graphAction F a b Z - graphAction F a b Y := by
  have hab := hY.ordered
  obtain ⟨CY, hCY⟩ := hY.lipschitz
  obtain ⟨CZ, hCZ⟩ := hZ.lipschitz
  rw [← uIcc_of_le hab] at hCY hCZ
  let h : ℝ → ℝ := fun s => Z s - Y s
  let v : ℝ → ℝ := fun s => deriv Z s - deriv Y s
  let L : ℝ → ℝ := fun s => stateDeriv F (s, Y s) (deriv Y s) * h s +
    slopeDeriv F (s, Y s) (deriv Y s) * v s
  have hac : AbsolutelyContinuousOnInterval h a b :=
    hCZ.absolutelyContinuousOnInterval.fun_sub hCY.absolutelyContinuousOnInterval
  have hder : deriv h =ᵐ[volume.restrict (uIoc a b)] v := by
    rw [uIoc_of_le hab]
    filter_upwards [hZ.ae_differentiableAt, hY.ae_differentiableAt] with s hz hy
    exact (hz.hasDerivAt.sub hy.hasDerivAt).deriv
  have hsq : IntervalIntegrable (fun s => v s ^ 2) volume a b := intervalIntegrable_sq_slope_gap hY hZ
  have hsEq : (fun s => (deriv h s) ^ 2) =ᵐ[volume.restrict (uIoc a b)] (fun s => v s ^ 2) :=
    hder.mono fun _ hs => congrArg (fun x => x ^ 2) hs
  have hpEq : (fun s => |h s * deriv h s|) =ᵐ[volume.restrict (uIoc a b)] (fun s => |h s * v s|) :=
    hder.mono fun s hs => congrArg (fun x => |h s * x|) hs
  have hsq' := hsq.congr_ae hsEq.symm
  have hprod' : IntervalIntegrable (fun s => |h s * deriv h s|) volume a b := by
    simpa only [abs_mul] using hac.intervalIntegrable_deriv.abs.continuousOn_mul hac.continuousOn.abs
  have hprod := hprod'.congr_ae hpEq
  have hOpial := integral_abs_mul_deriv_le hab hac
    (show h a = 0 from sub_eq_zero.2 ha) (show h b = 0 from sub_eq_zero.2 hb) hsq'
  rw [intervalIntegral.integral_congr_ae_restrict hpEq,
    intervalIntegral.integral_congr_ae_restrict hsEq] at hOpial
  have hpoint : ∀ᵐ s ∂volume.restrict (Icc a b),
      L s + m / 2 * (v s) ^ 2 - K * |h s * v s| ≤
        F (s, Z s) (deriv Z s) - F (s, Y s) (deriv Y s) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hY.slope, hZ.slope] with s hs hw hv
    have hy := hY.mem s (Ioo_subset_Icc_self hs)
    have hz := hZ.mem s (Ioo_subset_Icc_self hs)
    exact short_growth_pointwise (f := fun y w => F (s, y) w)
      (D := {y | (s, y) ∈ W}) hy hz hw hv (hHeight s hs _ hw) (hSlope s hs _ hz)
      (hDiff s hs _ hy _ hw).1 (hDiff s hs _ hz _ hw).2 (hMixed s hs _ _ hy hz _ hw)
  change IntervalIntegrable L volume a b at hVar
  change 0 ≤ ∫ s in a..b, L s at hFirst
  have hmono := intervalIntegral.integral_mono_ae_restrict hab
    ((hVar.add (hsq.const_mul (m / 2))).sub (hprod.const_mul K)) (hZ.finite.sub hY.finite) hpoint
  rw [intervalIntegral.integral_sub (hVar.add (hsq.const_mul (m / 2))) (hprod.const_mul K),
    intervalIntegral.integral_add hVar (hsq.const_mul (m / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hZ.finite hY.finite] at hmono
  change (m / 2 - K * (b - a) / 4) * (∫ s in a..b, (v s) ^ 2) ≤
    (∫ s in a..b, F (s, Z s) (deriv Z s)) - ∫ s in a..b, F (s, Y s) (deriv Y s)
  nlinarith only [hmono, mul_le_mul_of_nonneg_left hOpial hK, hFirst]

/-- The first variation is nonnegative at a graph minimizer if the action along the feasible
graph segment has this one-sided derivative at zero. The finiteness of the blended density
and the derivative of the action are explicit premises. -/
theorem graph_firstVariation_nonneg_of_minimal {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)}
    {a b : ℝ} {Y Z : ℝ → ℝ} (hY : GraphMinimal F W a b Y)
    (hZ : GraphAdmissible F W a b Z) (ha : Z a = Y a) (hb : Z b = Y b)
    (hSlices : ∀ s ∈ Icc a b, Convex ℝ {y | (s, y) ∈ W})
    (hBlendFinite : ∀ θ ∈ Icc (0 : ℝ) 1, IntervalIntegrable
      (fun s => F (s, (1 - θ) * Y s + θ * Z s) ((1 - θ) * deriv Y s + θ * deriv Z s))
      volume a b)
    (hActionDerivative : HasDerivWithinAt
      (fun θ : ℝ => graphAction F a b (fun s => (1 - θ) * Y s + θ * Z s))
      (∫ s in a..b, (stateDeriv F (s, Y s) (deriv Y s) * (Z s - Y s) +
        slopeDeriv F (s, Y s) (deriv Y s) * (deriv Z s - deriv Y s))) (Icc 0 1) 0) :
    0 ≤ ∫ s in a..b, (stateDeriv F (s, Y s) (deriv Y s) * (Z s - Y s) +
      slopeDeriv F (s, Y s) (deriv Y s) * (deriv Z s - deriv Y s)) := by
  let blend : ℝ → ℝ → ℝ := fun θ s => (1 - θ) * Y s + θ * Z s
  let J : ℝ → ℝ := fun θ => graphAction F a b (blend θ)
  have hab := hY.admissible.ordered
  obtain ⟨CY, hCY⟩ := hY.admissible.lipschitz
  obtain ⟨CZ, hCZ⟩ := hZ.lipschitz
  have scale (r : ℝ) : LipschitzWith ‖r‖₊ (fun z : ℝ => r * z) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← mul_sub, abs_mul, le_refl]
  have hBlend (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : GraphAdmissible F W a b (blend θ) := by
    have hl : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
    have hsum : 1 - θ + θ = 1 := sub_add_cancel _ _
    have hd : ∀ᵐ s ∂volume.restrict (Ioc a b),
        deriv (blend θ) s = (1 - θ) * deriv Y s + θ * deriv Z s := by
      filter_upwards [hY.admissible.ae_differentiableAt, hZ.ae_differentiableAt] with s hy hz
      exact ((hy.hasDerivAt.const_mul (1 - θ)).add (hz.hasDerivAt.const_mul θ)).deriv
    refine ⟨⟨_, ((scale (1 - θ)).comp_lipschitzOnWith hCY).add
      ((scale θ).comp_lipschitzOnWith hCZ)⟩, ?_, ?_, ?_, hab⟩
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hd
      filter_upwards [hd, hY.admissible.slope, hZ.slope] with s hds hy hz
      rw [hds]
      exact (convex_Icc (𝕜 := ℝ) 0 1) hy hz hl hθ.1 hsum
    · intro s hs
      exact hSlices s hs (hY.admissible.mem s hs) (hZ.mem s hs) hl hθ.1 hsum
    · apply (hBlendFinite θ hθ).congr_ae
      rw [uIoc_of_le hab]
      filter_upwards [hd] with s hs
      change F (s, blend θ s) ((1 - θ) * deriv Y s + θ * deriv Z s) =
        F (s, blend θ s) (deriv (blend θ) s)
      rw [hs]
  have hJ : IsMinOn J (Icc 0 1) 0 := by
    refine isMinOn_iff.2 fun θ hθ => ?_
    have h₀ : blend 0 = Y := by funext s; simp [blend]
    have h₁ : blend θ a = Y a := by simp only [blend, ha]; ring
    have h₂ : blend θ b = Y b := by simp only [blend, hb]; ring
    simpa only [J, h₀] using hY.minimal (blend θ) (hBlend θ hθ) h₁ h₂
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 := by
    simpa only [sub_zero] using
      (sub_mem_posTangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1)
        (by rw [segment_eq_Icc zero_le_one]))
  simpa using hJ.localize.hasFDerivWithinAt_nonneg hActionDerivative.hasFDerivWithinAt hdir

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
