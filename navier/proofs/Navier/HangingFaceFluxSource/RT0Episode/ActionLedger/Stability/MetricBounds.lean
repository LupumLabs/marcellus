import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Coercivity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.HeightConvex
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Residual
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong

/-! # Finite bounds for a reciprocal-affine metric

Positive mass floors on vertices and bounds on the mass gradients give a Lipschitz
constant on the convex hull. Singular positive semidefinite numerator forms are allowed. -/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open PotentialLower (Coord)
open JunctionCount (quad cross)

namespace MassTerm

private theorem form_self_le_trace (T : MassTerm) (psd : T.PSD) (v : Coord) :
    T.form v v ≤ (T.s₁₁ + T.s₂₂) * euclid v ^ 2 := by
  have h := T.form_self_nonneg psd (-v.2, v.1)
  rw [euclid_sq]
  simp only [form] at h ⊢
  nlinarith

private theorem abs_form_le_trace (T : MassTerm) (psd : T.PSD) (v w : Coord) :
    |T.form v w| ≤ (T.s₁₁ + T.s₂₂) * euclid v * euclid w := by
  have q : ∀ t : ℝ, 0 ≤ T.form v v * (t * t) + (2 * T.form v w) * t + T.form w w := by
    intro t
    have h := T.form_self_nonneg psd (t • v + w)
    simp only [form, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h ⊢
    linarith only [h]
  have discr := discrim_le_zero q
  rw [discrim] at discr
  have trace_nonneg : 0 ≤ T.s₁₁ + T.s₂₂ := add_nonneg psd.1 psd.2.1
  have product := mul_le_mul (T.form_self_le_trace psd v) (T.form_self_le_trace psd w)
    (T.form_self_nonneg psd w) (mul_nonneg trace_nonneg (sq_nonneg _))
  rw [← sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (mul_nonneg trace_nonneg (euclid_nonneg _)) (euclid_nonneg _)), sq_abs]
  calc
    _ ≤ T.form v v * T.form w w := by nlinarith only [discr]
    _ ≤ _ := product.trans_eq (by ring)

private theorem abs_mass_sub_le (T : MassTerm) {B : ℝ} (hB : 0 ≤ B)
    (gradient : T.b₁ ^ 2 + T.b₂ ^ 2 ≤ B ^ 2) (x y : Coord) :
    |T.mass y - T.mass x| ≤ B * euclid (y - x) := by
  have bound := mul_le_mul_of_nonneg_right gradient (sq_nonneg (euclid (y - x)))
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (euclid_nonneg _)), sq_abs]
  calc
    _ ≤ (T.b₁ ^ 2 + T.b₂ ^ 2) * euclid (y - x) ^ 2 := by
      rw [euclid_sq]
      simp only [mass, Prod.fst_sub, Prod.snd_sub]
      nlinarith only [sq_nonneg (T.b₁ * (y.2 - x.2) - T.b₂ * (y.1 - x.1))]
    _ ≤ _ := by rw [mul_pow]; exact bound

private theorem mass_floor_convexHull (T : MassTerm) {l : ℝ} {V : Set Coord}
    (vertices : ∀ x ∈ V, l ≤ T.mass x) {x : Coord} (hx : x ∈ convexHull ℝ V) :
    l ≤ T.mass x := by
  refine convexHull_min (t := {y | l ≤ T.mass y}) vertices ?_ hx
  intro y hy z hz a b ha hb hab
  change l ≤ T.mass (a • y + b • z)
  calc
    _ = a * l + b * l := by linear_combination -l * hab
    _ ≤ a * T.mass y + b * T.mass z :=
      add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = _ := by
      simp only [mass, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination T.m₀ * hab

end MassTerm

/-- One sufficient Lipschitz bound from trace bounds and lower mass bounds. -/
noncomputable def metricLipschitzBound {ι : Type*} [Fintype ι] (T : ι → MassTerm) (l B : ι → ℝ) : ℝ :=
  ∑ i, ((T i).s₁₁ + (T i).s₂₂) * B i / (l i) ^ 2

theorem metricLipschitzBound_nonneg {ι : Type*} [Fintype ι] (T : ι → MassTerm) (l B : ι → ℝ)
    (psd : ∀ i, (T i).PSD) (hB : ∀ i, 0 ≤ B i) : 0 ≤ metricLipschitzBound T l B :=
  Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (add_nonneg (psd i).1 (psd i).2.1) (hB i)) (sq_nonneg _)

/-- Vertex checks imply the bilinear Lipschitz bound used by action coercivity. -/
theorem metric_lipschitz_of_vertices {ι : Type*} [Fintype ι] (T : ι → MassTerm) (l B : ι → ℝ)
    {V : Set Coord} (psd : ∀ i, (T i).PSD) (positive : ∀ i, 0 < l i)
    (vertices : ∀ x ∈ V, ∀ i, l i ≤ (T i).mass x) (hB : ∀ i, 0 ≤ B i)
    (gradient : ∀ i, (T i).b₁ ^ 2 + (T i).b₂ ^ 2 ≤ (B i) ^ 2)
    {x y : Coord} (hx : x ∈ convexHull ℝ V) (hy : y ∈ convexHull ℝ V) (z w : Coord) :
    |metric T y z w - metric T x z w| ≤
      metricLipschitzBound T l B * euclid (y - x) * euclid z * euclid w := by
  simp only [metric, metricLipschitzBound, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have lx := (T i).mass_floor_convexHull (fun p hp => vertices p hp i) hx
  have ly := (T i).mass_floor_convexHull (fun p hp => vertices p hp i) hy
  have mx := (positive i).trans_le lx
  have my := (positive i).trans_le ly
  have floor : (l i) ^ 2 ≤ (T i).mass y * (T i).mass x := by
    rw [sq]
    exact mul_le_mul ly lx (positive i).le my.le
  have formBound := (T i).abs_form_le_trace (psd i) z w
  have numerator := mul_le_mul formBound
    ((T i).abs_mass_sub_le (hB i) (gradient i) y x) (abs_nonneg _)
    ((abs_nonneg _).trans formBound)
  have swap : euclid (x - y) = euclid (y - x) := by rw [← neg_sub, euclid_neg]
  rw [swap] at numerator
  rw [div_sub_div _ _ my.ne' mx.ne',
    show (T i).form z w * (T i).mass x - (T i).mass y * (T i).form z w =
      (T i).form z w * ((T i).mass x - (T i).mass y) by ring,
    abs_div, abs_mul, abs_of_pos (mul_pos my mx)]
  calc
    _ ≤ ((T i).s₁₁ + (T i).s₂₂) * euclid z * euclid w * (B i * euclid (y - x)) /
        ((T i).mass y * (T i).mass x) :=
      (div_le_div_iff_of_pos_right (mul_pos my mx)).2 numerator
    _ ≤ ((T i).s₁₁ + (T i).s₂₂) * euclid z * euclid w * (B i * euclid (y - x)) / (l i) ^ 2 :=
      div_le_div_of_nonneg_left ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans numerator)
        (sq_pos_of_pos (positive i)) floor
    _ = _ := by ring

/-- Elliptic bounds give slope curvature at least `lam / √Lam` on the slope box. -/
theorem density_curvature_ge {a b c lam Lam : ℝ} (hlam : 0 < lam)
    (bounds : ∀ u v : ℝ, lam * (u ^ 2 + v ^ 2) ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ∧
      a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ≤ Lam * (u ^ 2 + v ^ 2))
    {w : ℝ} (hw : w ∈ Icc 0 1) :
    lam / Real.sqrt Lam ≤ deriv (deriv fun t => Real.sqrt (quad a b c t)) w := by
  have ha : lam ≤ a := by simpa using (bounds 1 0).1
  have hLam : 0 < Lam := hlam.trans_le (by simpa using (bounds 1 0).1.trans (bounds 1 0).2)
  have hc : lam ≤ c := by simpa using (bounds 0 1).1
  have det : lam * (a + c - lam) ≤ a * c - b ^ 2 := by
    have h : ∀ t : ℝ, 0 ≤ (a - lam) * (t * t) + (2 * b) * t + (c - lam) := by
      intro t
      nlinarith only [(bounds t 1).1]
    have hdisc := discrim_le_zero h
    rw [discrim] at hdisc
    nlinarith only [hdisc]
  have detpos : b ^ 2 < a * c :=
    sub_pos.1 ((mul_pos hlam (by linarith)).trans_le det)
  have pnorm : (1 - w) ^ 2 + w ^ 2 ≤ 1 := by
    have := mul_nonneg hw.1 (sub_nonneg.2 hw.2)
    nlinarith
  have qpos := JunctionCount.quad_pos (hlam.trans_le ha) detpos w
  have qhi : quad a b c w ≤ Lam := by
    calc
      _ ≤ Lam * ((1 - w) ^ 2 + w ^ 2) := (bounds (1 - w) w).2
      _ ≤ Lam := by simpa using mul_le_mul_of_nonneg_left pnorm hLam.le
  have qtrace : quad a b c w ≤ a + c - lam := by
    calc
      _ ≤ (a + c - lam) * ((1 - w) ^ 2 + w ^ 2) := by
        unfold quad
        nlinarith only [(bounds (-w) (1 - w)).1]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left pnorm (show 0 ≤ a + c - lam by linarith)
  have qdet := (mul_le_mul_of_nonneg_left qtrace hlam.le).trans det
  have rootpos := Real.sqrt_pos.2 qpos
  have sq := Real.sq_sqrt qpos.le
  rw [JunctionCount.density_curvature (hlam.trans_le ha) detpos]
  calc
    _ ≤ lam / Real.sqrt (quad a b c w) :=
      div_le_div_of_nonneg_left hlam.le rootpos (Real.sqrt_le_sqrt qhi)
    _ ≤ _ := by
      rw [div_le_div_iff₀ rootpos (pow_pos rootpos 3)]
      simpa only [pow_succ (Real.sqrt (quad a b c w)) 2, sq, mul_assoc] using
        mul_le_mul_of_nonneg_right qdet rootpos.le

/-- The curvature floor supports the strong-convexity premise of graph growth. -/
theorem density_strongConvexOn {a b c lam Lam : ℝ} (hlam : 0 < lam)
    (bounds : ∀ u v : ℝ, lam * (u ^ 2 + v ^ 2) ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ∧
      a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ≤ Lam * (u ^ 2 + v ^ 2)) :
    StrongConvexOn (Icc (0 : ℝ) 1) (lam / Real.sqrt Lam) (fun w => Real.sqrt (quad a b c w)) := by
  let m := lam / Real.sqrt Lam
  let F := fun w => Real.sqrt (quad a b c w)
  have pos (w : ℝ) : 0 < quad a b c w := by
    have hn : 0 < (1 - w) ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (w - 1 / 2)]
    exact (mul_pos hlam hn).trans_le (bounds (1 - w) w).1
  have dF (w : ℝ) : HasDerivAt F (cross a b c w / F w) w := by
    refine ((JunctionCount.hasDerivAt_quad a b c w).sqrt (pos w).ne').congr_deriv ?_
    have hroot := Real.sqrt_pos.2 (pos w)
    dsimp only [F]
    field_simp
  have dc (w : ℝ) : DifferentiableAt ℝ (deriv F) w := by
    have e : deriv F = fun t => cross a b c t / F t := funext fun t => (dF t).deriv
    rw [e]
    exact (by unfold cross; fun_prop : DifferentiableAt ℝ (cross a b c) w).div
      (dF w).differentiableAt (Real.sqrt_pos.2 (pos w)).ne'
  rw [strongConvexOn_iff_convex]
  change ConvexOn ℝ (Icc (0 : ℝ) 1) (fun w => F w - m / 2 * ‖w‖ ^ 2)
  simp only [Real.norm_eq_abs, sq_abs]
  have g' (w : ℝ) : HasDerivAt (fun t => F t - m / 2 * t ^ 2) (deriv F w - m * w) w := by
    have hp : HasDerivAt (fun t : ℝ => m / 2 * t ^ 2) (m * w) w := by
      refine (((hasDerivAt_id w).pow 2).const_mul (m / 2)).congr_deriv ?_
      simp only [id_eq]
      ring
    rw [(dF w).deriv]
    exact ((dF w).sub hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have e : deriv (fun t => F t - m / 2 * t ^ 2) = fun t => deriv F t - m * t :=
    funext fun t => (g' t).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    (fun w _ => (g' w).continuousAt.continuousWithinAt)
    (fun w _ => (g' w).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [e]
    exact fun w _ => ((dc w).sub (by fun_prop)).differentiableWithinAt
  · intro w hw
    change 0 ≤ deriv (deriv (fun t => F t - m / 2 * t ^ 2)) w
    rw [e]
    change 0 ≤ deriv (deriv F - fun t : ℝ => m * t) w
    have dm : HasDerivAt (fun t : ℝ => m * t) m w := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul m
    rw [deriv_sub (dc w) dm.differentiableAt, dm.deriv]
    simpa [m, F] using sub_nonneg.2 (density_curvature_ge hlam bounds (interior_subset hw))

/-- At fixed progress and slope, the perspective graph density is convex in height. -/
theorem graph_density_height_convexOn {ι : Type*} [Fintype ι] (T : ι → MassTerm)
    {D : Set ℝ} (hD : Convex ℝ D) (s w : ℝ) (psd : ∀ i, (T i).PSD)
    (wet : ∀ y ∈ D, ∀ i, 0 < (T i).mass (s - y, y)) :
    ConvexOn ℝ D (fun y => Real.sqrt (lagrangian T (s - y, y) (1 - w, w))) := by
  have mass_eq (i : ι) (y : ℝ) :
      (T i).mass (s - y, y) = ((T i).b₂ - (T i).b₁) * y + ((T i).m₀ + (T i).b₁ * s) := by
    simp only [MassTerm.mass]
    ring
  have h := sqrt_sum_div_convexOn Finset.univ hD
    (fun i _ => (T i).form_self_nonneg (psd i) (1 - w, w))
    (fun i _ y hy => (mass_eq i y) ▸ wet y hy i)
  simpa only [lagrangian, mass_eq] using h

/-- At fixed state, the perspective graph density has an ellipticity-based slope modulus. -/
theorem graph_density_slope_strongConvexOn {ι : Type*} [Fintype ι] (T : ι → MassTerm)
    (x : Coord) {lam Lam : ℝ} (hlam : 0 < lam)
    (bounds : ∀ z : Coord, lam * (z.1 ^ 2 + z.2 ^ 2) ≤ metric T x z z ∧
      metric T x z z ≤ Lam * (z.1 ^ 2 + z.2 ^ 2)) :
    StrongConvexOn (Icc (0 : ℝ) 1) (lam / Real.sqrt Lam)
      (fun w => Real.sqrt (lagrangian T x (1 - w, w))) := by
  let a := ∑ i, (T i).s₁₁ / (T i).mass x
  let b := ∑ i, (T i).s₁₂ / (T i).mass x
  let c := ∑ i, (T i).s₂₂ / (T i).mass x
  have entry (u v : ℝ) : metric T x (u, v) (u, v) = a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
    rw [metric_expand]
    change u * u * a + (u * v + v * u) * b + v * v * c = _
    ring
  have h := density_strongConvexOn hlam fun u v => by simpa only [entry] using bounds (u, v)
  have density_eq (w : ℝ) : lagrangian T x (1 - w, w) = quad a b c w := by
    change metric T x (1 - w, w) (1 - w, w) = _
    exact entry (1 - w) w
  simpa only [density_eq] using h

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
