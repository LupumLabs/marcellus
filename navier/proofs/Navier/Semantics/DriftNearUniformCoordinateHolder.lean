import Navier.Semantics.DriftNearUniformCoordinateReflection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Compact-window moduli for the normalized coordinate and reflected coefficients. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set MeasureTheory
open scoped ContDiff Interval NNReal

set_option autoImplicit false

noncomputable section

section Inverse

variable {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive smooth band in
/-- A single time Lipschitz constant works for every depth of the closed slab. -/
theorem coordinate_time_lipschitz :
    ∃ C : ℝ≥0, ∀ y ∈ Icc 0 h, LipschitzOnWith C (fun t => coordinate h K t y) (Icc 0 T) := by
  obtain ⟨M, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T ×ˢ Icc 0 h) (rate_continuous depth positive smooth band).continuousOn
  refine ⟨M.toNNReal, fun y hy => (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t _ => (coordinate_time depth positive smooth band t y).hasDerivWithinAt) ?_⟩
  intro t ht
  exact_mod_cast (bound (t, y) ⟨ht, hy⟩).trans (Real.le_coe_toNNReal M)

omit smooth in
include depth positive band in
/-- Separate time and space increments for the same physical inverse. -/
theorem originalDepth_joint_bound (continuous : Continuous (Function.uncurry K))
    {C : ℝ≥0}
    (time : ∀ y ∈ Icc 0 h, LipschitzOnWith C (fun t => coordinate h K t y) (Icc 0 T))
    {t s x z : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hx : x ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |originalDepth h K t x - originalDepth h K s z| ≤
      (B * h / κ) * (|x - z| + C * |t - s|) := by
  let y := originalDepth h K s z
  have ymem : y ∈ Icc 0 h := originalDepth_mem depth positive continuous band s z hz
  have ycoord : coordinate h K s y = z :=
    coordinate_originalDepth depth positive continuous band s z hz
  have first := inverse_bound depth positive continuous band t y (originalDepth h K t x)
  rw [coordinate_originalDepth depth positive continuous band t x hx] at first
  have temporal := (time y ymem).dist_le_mul s hs t ht
  rw [Real.dist_eq, Real.dist_eq] at temporal
  have split : x - coordinate h K t y = (x - z) + (coordinate h K s y - coordinate h K t y) := by
    rw [ycoord]
    ring
  have high : 0 < B := positive.trans_le ((band t 0).1.trans (band t 0).2)
  apply first.trans
  apply mul_le_mul_of_nonneg_left _ (div_pos (mul_pos high depth) positive).le
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (by simpa only [abs_sub_comm s t] using temporal))

include depth positive smooth band in
/-- Joint Lipschitz continuity on the closed normalized half-slab. -/
theorem originalDepth_lipschitz :
    ∃ L : ℝ≥0, LipschitzOnWith L (Function.uncurry (originalDepth h K)) (Icc 0 T ×ˢ Icc 0 1) := by
  obtain ⟨C, time⟩ := coordinate_time_lipschitz (T := T) depth positive smooth band
  let A := B * h / κ
  have high : 0 < B := positive.trans_le ((band 0 0).1.trans (band 0 0).2)
  have nonnegative : 0 ≤ A := (div_pos (mul_pos high depth) positive).le
  refine ⟨(A * (1 + (C : ℝ))).toNNReal, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp q hq
  have pointwise := originalDepth_joint_bound depth positive band smooth.continuous time hp.1 hq.1 hp.2 hq.2
  change |originalDepth h K p.1 p.2 - originalDepth h K q.1 q.2| ≤ _ at pointwise
  rw [Real.dist_eq]
  refine pointwise.trans ?_
  have tgap : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have xgap : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ A * (dist p q + (C : ℝ) * dist p q) :=
      mul_le_mul_of_nonneg_left (add_le_add xgap (mul_le_mul_of_nonneg_left tgap C.coe_nonneg)) nonnegative
    _ = (A * (1 + (C : ℝ))) * dist p q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

end Inverse

section Reflection

variable {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (continuous : Continuous (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)
variable {L C : ℝ≥0} {G : ℝ → ℝ → ℝ}

include depth positive continuous band in
private theorem through_lipschitz
    (inverse : LipschitzOnWith L (Function.uncurry (originalDepth h K)) (Icc 0 T ×ˢ Icc 0 1))
    (physical : LipschitzOnWith C (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 h))
    (c : ℝ → ℝ) (clamp : LipschitzWith 1 c)
    (fits : MapsTo c (Icc (-1) 1) (Icc 0 1)) :
    LipschitzOnWith (C * max 1 L)
      (fun p : ℝ × ℝ => G p.1 (originalDepth h K p.1 (c p.2))) (Icc 0 T ×ˢ Icc (-1) 1) := by
  let map (p : ℝ × ℝ) := (p.1, c p.2)
  have mapLip : LipschitzWith 1 map := by
    simpa only [max_self, one_mul, Function.comp_def, map] using
      (LipschitzWith.prod_fst.prodMk (clamp.comp LipschitzWith.prod_snd))
  have mapFits : MapsTo map (Icc 0 T ×ˢ Icc (-1) 1) (Icc 0 T ×ˢ Icc 0 1) :=
    fun _ hp => ⟨hp.1, fits hp.2⟩
  have pull : LipschitzOnWith (max 1 L)
      (fun p : ℝ × ℝ => (p.1, originalDepth h K p.1 p.2)) (Icc 0 T ×ˢ Icc 0 1) :=
    LipschitzWith.prod_fst.lipschitzOnWith.prodMk inverse
  have pullFits : MapsTo (fun p : ℝ × ℝ => (p.1, originalDepth h K p.1 p.2))
      (Icc 0 T ×ˢ Icc 0 1) (Icc 0 T ×ˢ Icc 0 h) :=
    fun p hp => ⟨hp.1, originalDepth_mem depth positive continuous band p.1 p.2 hp.2⟩
  simpa only [mul_one, Function.comp_def, map, Function.uncurry] using
    (physical.comp pull pullFits).comp mapLip.lipschitzOnWith mapFits

include depth positive continuous band in
/-- The even reflection preserves the original half-slab coefficient through the inverse map. -/
theorem reflectedForcing_lipschitz
    (inverse : LipschitzOnWith L (Function.uncurry (originalDepth h K)) (Icc 0 T ×ˢ Icc 0 1))
    (physical : LipschitzOnWith C (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 h)) :
    LipschitzOnWith (C * max 1 L)
      (Function.uncurry (reflectedForcing h K G)) (Icc 0 T ×ˢ Icc (-1) 1) := by
  apply through_lipschitz depth positive continuous band inverse physical (fun x => |x|)
  · exact LipschitzWith.of_dist_le_mul fun x z => by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x z
  · exact fun _ hx => ⟨abs_nonneg _, abs_le.mpr hx⟩

include depth positive continuous band in
/-- The signed difference of the two positive-part pullbacks is Lipschitz across the seam. -/
theorem reflectedDrift_lipschitz
    (inverse : LipschitzOnWith L (Function.uncurry (originalDepth h K)) (Icc 0 T ×ˢ Icc 0 1))
    (physical : LipschitzOnWith C (Function.uncurry (rate h K)) (Icc 0 T ×ˢ Icc 0 h)) :
    LipschitzOnWith (C * max 1 L + C * max 1 L)
      (Function.uncurry (reflectedDrift h K)) (Icc 0 T ×ˢ Icc (-1) 1) := by
  have positivePart : LipschitzWith 1 (fun x : ℝ => max 0 x) :=
    LipschitzWith.id.const_max 0
  have negation : LipschitzWith 1 (fun x : ℝ => -x) :=
    isometry_neg.lipschitz
  have negPart : LipschitzWith 1 (fun x : ℝ => max 0 (-x)) := by
    simpa only [mul_one, Function.comp_def] using positivePart.comp negation
  have plus := through_lipschitz depth positive continuous band inverse physical
    (fun x => max 0 x) positivePart (fun x hx => ⟨le_max_left 0 x, max_le zero_le_one hx.2⟩)
  have minus := through_lipschitz depth positive continuous band inverse physical
    (fun x => max 0 (-x)) negPart
      (fun x hx => ⟨le_max_left 0 (-x), max_le zero_le_one (neg_le.mpr hx.1)⟩)
  exact minus.sub plus

end Reflection

/-- Hölder control on the doubled cylinder with the time exponent halved. -/
def ParabolicHolder (T α : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (-1) 1, ∀ z ∈ Icc (-1) 1,
      |G t x - G s z| ≤ C * (|t - s| ^ (α / 2) + |x - z| ^ α)

private theorem le_mul_power {r D β : ℝ} (nonnegative : 0 ≤ r) (bounded : r ≤ D)
    (exponent : 0 < β) (leOne : β ≤ 1) : r ≤ max 1 D * r ^ β := by
  by_cases h : r ≤ 1
  · have increased : r ≤ r ^ β := by
      by_cases zero : r = 0
      · simp [zero, exponent.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne nonnegative (Ne.symm zero)) h leOne
    exact increased.trans (le_mul_of_one_le_left (Real.rpow_nonneg nonnegative β) (le_max_left _ _))
  · exact (bounded.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right ((zero_le_one' ℝ).trans (le_max_left _ _))
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) exponent.le))

/-- Convert a closed-cylinder product-metric estimate to a parabolic modulus. -/
theorem parabolicHolder_of_lipschitz {T α : ℝ} {G : ℝ → ℝ → ℝ} {C : ℝ≥0}
    (αpos : 0 < α) (αlt : α < 1)
    (lip : LipschitzOnWith C (Function.uncurry G) (Icc 0 T ×ˢ Icc (-1) 1)) :
    ParabolicHolder T α G := by
  let D := max T 2
  have Dtwo : (2 : ℝ) ≤ D := le_max_right _ _
  have Done : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans Dtwo
  refine ⟨(C : ℝ) * D, mul_nonneg C.coe_nonneg (zero_le_one.trans Done), ?_⟩
  intro t ht s hs x hx z hz
  have time : |t - s| ≤ D := abs_le.mpr ⟨by linarith [ht.1, hs.2, le_max_left T (2 : ℝ)],
    by linarith [ht.2, hs.1, le_max_left T (2 : ℝ)]⟩
  have space : |x - z| ≤ D := abs_le.mpr ⟨by linarith [hx.1, hz.2],
    by linarith [hx.2, hz.1]⟩
  have est := lip.dist_le_mul (t, x) ⟨ht, hx⟩ (s, z) ⟨hs, hz⟩
  simp only [Function.uncurry, Prod.dist_eq, Real.dist_eq] at est
  have ptime := le_mul_power (abs_nonneg (t - s)) time (show 0 < α / 2 by positivity)
    (show α / 2 ≤ 1 by linarith)
  have pspace := le_mul_power (abs_nonneg (x - z)) space αpos αlt.le
  rw [max_eq_right Done] at ptime pspace
  refine est.trans ?_
  calc
    _ ≤ (C : ℝ) * (D * |t - s| ^ (α / 2) + D * |x - z| ^ α) :=
      mul_le_mul_of_nonneg_left ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans
        (add_le_add ptime pspace)) C.coe_nonneg
    _ = _ := by ring

section PhysicalData

private theorem slab_lipschitz {h T : ℝ} {f : ℝ × ℝ → ℝ}
    (smooth : ContDiff ℝ 1 f) :
    ∃ C : ℝ≥0, LipschitzOnWith C f (Icc 0 T ×ˢ Icc 0 h) :=
  smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc 0 T).prod (convex_Icc 0 h)) (isCompact_Icc.prod isCompact_Icc)

/-- Integrating to a variable depth separates change of time from change of interval. -/
private theorem primitive_lipschitz {h T : ℝ} (depth : 0 ≤ h)
    {f : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ 1 f) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p => ∫ y in (0 : ℝ)..p.2, f (p.1, y)) (Icc 0 T ×ˢ Icc 0 h) := by
  let slab := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) h
  let P (p : ℝ × ℝ) := ∫ y in (0 : ℝ)..p.2, f (p.1, y)
  have compact : IsCompact slab := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, lip⟩ := slab_lipschitz (T := T) (h := h) smooth
  obtain ⟨M, bound⟩ := compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  let D := M.toNNReal
  have slice (t : ℝ) : Continuous (fun y => f (t, y)) :=
    smooth.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨D + A * h.toNNReal, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  let m := (p.1, q.2)
  have time : |P m - P q| ≤ (A : ℝ) * dist p q * h := by
    have integral : P m - P q = ∫ y in (0 : ℝ)..q.2, f (p.1, y) - f (q.1, y) :=
      (intervalIntegral.integral_sub ((slice p.1).intervalIntegrable 0 q.2)
        ((slice q.1).intervalIntegrable 0 q.2)).symm
    have integrand (y : ℝ) (hy : y ∈ Ι 0 q.2) : ‖f (p.1, y) - f (q.1, y)‖ ≤ (A : ℝ) * dist p q := by
      have inside : y ∈ Icc 0 h :=
        uIcc_subset_Icc ⟨le_rfl, depth⟩ hq.2 (uIoc_subset_uIcc hy)
      have estimate := lip.dist_le_mul (p.1, y) ⟨hp.1, inside⟩ (q.1, y) ⟨hq.1, inside⟩
      have metric : dist (p.1, y) (q.1, y) ≤ dist p q := by
        simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact le_max_left _ _
      rw [← dist_eq_norm]
      exact estimate.trans (mul_le_mul_of_nonneg_left metric A.coe_nonneg)
    rw [integral]
    calc
      _ ≤ (A : ℝ) * dist p q * |q.2 - 0| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const integrand
      _ ≤ _ := by
        rw [sub_zero, abs_of_nonneg hq.2.1]
        exact mul_le_mul_of_nonneg_left hq.2.2 (mul_nonneg A.coe_nonneg dist_nonneg)
  have space : |P p - P m| ≤ (D : ℝ) * dist p q := by
    have integral : P p - P m = ∫ y in q.2..p.2, f (p.1, y) :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
        ((slice p.1).intervalIntegrable 0 q.2) ((slice p.1).intervalIntegrable q.2 p.2)).symm
    have integrand (y : ℝ) (hy : y ∈ Ι q.2 p.2) : ‖f (p.1, y)‖ ≤ (D : ℝ) :=
      (bound (p.1, y) ⟨hp.1, uIcc_subset_Icc hq.2 hp.2 (uIoc_subset_uIcc hy)⟩).trans
        (Real.le_coe_toNNReal M)
    rw [integral]
    calc
      _ ≤ (D : ℝ) * |p.2 - q.2| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const integrand
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _)
        D.coe_nonneg
  change dist (P p) (P q) ≤ _
  rw [Real.dist_eq, show P p - P q = (P p - P m) + (P m - P q) by ring]
  refine (abs_add_le _ _).trans ((add_le_add space time).trans_eq ?_)
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ depth]
  ring

private theorem product_lipschitz {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {A B : ℝ≥0}
    (compact : IsCompact s) (fLip : LipschitzOnWith A f s) (gLip : LipschitzOnWith B g s) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p => f p * g p) s := by
  obtain ⟨M, mf⟩ := compact.exists_bound_of_continuousOn fLip.continuousOn
  obtain ⟨N, ng⟩ := compact.exists_bound_of_continuousOn gLip.continuousOn
  have smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  obtain ⟨C, mulLip⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc (-M) M).prod (convex_Icc (-N) N)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨C * max A B, mulLip.comp (fLip.prodMk gLip) ?_⟩
  intro p hp
  exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using mf p hp),
    abs_le.mp (by simpa only [Real.norm_eq_abs] using ng p hp)⟩

private theorem reciprocal_lipschitz {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {A : ℝ≥0} {d : ℝ}
    (compact : IsCompact s) (fLip : LipschitzOnWith A f s)
    (positive : 0 < d) (lower : ∀ p ∈ s, d ≤ f p) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p => (f p)⁻¹) s := by
  obtain ⟨M, mf⟩ := compact.exists_bound_of_continuousOn fLip.continuousOn
  have smooth : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc d M) := contDiffOn_id.inv
    (fun _ hx => (positive.trans_le hx.1).ne')
  obtain ⟨C, invLip⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc d M) isCompact_Icc
  refine ⟨C * A, invLip.comp fLip ?_⟩
  intro p hp
  exact ⟨lower p hp, (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using mf p hp)⟩

variable {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive smooth band in
/-- The actual transformed diffusion and time rate have compact-window moduli. -/
theorem physical_coefficients_lipschitz :
    (∃ A : ℝ≥0, LipschitzOnWith A (Function.uncurry (diffusivity h K)) (Icc 0 T ×ˢ Icc 0 h)) ∧
    (∃ C : ℝ≥0, LipschitzOnWith C (Function.uncurry (rate h K)) (Icc 0 T ×ˢ Icc 0 h)) := by
  let slab := Icc (0 : ℝ) T ×ˢ Icc 0 h
  have compact : IsCompact slab := isCompact_Icc.prod isCompact_Icc
  have invK : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) :=
    smooth.inv fun p => (positive.trans_le (band p.1 p.2).1).ne'
  have invRate : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      fderiv ℝ (fun x : ℝ × ℝ => (K x.1 x.2)⁻¹) p (1, 0)) :=
    (invK.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨_, reciprocalK⟩ := slab_lipschitz (T := T) (h := h) (invK.of_le (by simp))
  obtain ⟨P, res⟩ := primitive_lipschitz (T := T) depth.le (invK.of_le (by simp))
  obtain ⟨R, resRate⟩ := primitive_lipschitz (T := T) depth.le (invRate.of_le (by simp))
  have bedFits : MapsTo (fun p : ℝ × ℝ => (p.1, h)) slab slab :=
    fun _ hp => ⟨hp.1, depth.le, le_rfl⟩
  have bedLip : LipschitzOnWith 1 (fun p : ℝ × ℝ => (p.1, h)) slab := by
    simpa only [one_mul, Function.comp_def] using
      ((LipschitzWith.prodMk_right h).comp LipschitzWith.prod_fst).lipschitzOnWith (s := slab)
  have total : LipschitzOnWith (P * 1) (fun p : ℝ × ℝ => resistance K p.1 h) slab :=
    res.comp bedLip bedFits
  have totalRate : LipschitzOnWith (R * 1) (fun p : ℝ × ℝ => resistanceRate K p.1 h) slab :=
    resRate.comp bedLip bedFits
  have high : 0 < B := positive.trans_le ((band 0 0).1.trans (band 0 0).2)
  have lower (t : ℝ) : h / B ≤ resistance K t h := by
    obtain ⟨sLow, sHigh⟩ := scale_bounds depth positive smooth.continuous band t
    have sPos := (div_pos positive depth).trans_le sLow
    simpa only [one_div, inv_div, scale, inv_inv] using one_div_le_one_div_of_le sPos sHigh
  obtain ⟨_, scaling⟩ := reciprocal_lipschitz compact total (div_pos depth high) (fun p _ => lower p.1)
  obtain ⟨_, square⟩ := product_lipschitz compact scaling scaling
  obtain ⟨A, principal⟩ := product_lipschitz compact square reciprocalK
  obtain ⟨_, atDepth⟩ := product_lipschitz compact resRate total
  obtain ⟨_, atBed⟩ := product_lipschitz compact res totalRate
  obtain ⟨C, quotient⟩ := product_lipschitz compact (atDepth.sub atBed) square
  refine ⟨⟨A, ?_⟩, ⟨C, ?_⟩⟩
  · change LipschitzOnWith A (fun p : ℝ × ℝ => diffusivity h K p.1 p.2) slab
    simpa only [diffusivity, scale, pow_two, div_eq_mul_inv] using principal
  · change LipschitzOnWith C (fun p : ℝ × ℝ => rate h K p.1 p.2) slab
    simpa only [rate, resistanceRate, resistance, pow_two, div_eq_mul_inv, mul_inv] using quotient

end PhysicalData

section Ramp

variable {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive smooth band in
/-- The reflected original lift data satisfy the parabolic moduli and corner contacts. -/
theorem ramp_reflected_parabolic_data (qEnd α : ℝ) (αpos : 0 < α) (αlt : α < 1) :
    (∀ t : ℝ, ∀ x ∈ Icc (-1) 1, κ ^ 2 / (B * h ^ 2) ≤ reflectedDiffusivity h K t x) ∧
    ParabolicHolder T α (reflectedDiffusivity h K) ∧
    ParabolicHolder T α (reflectedDrift h K) ∧
    ParabolicHolder T α (reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K)) ∧
    reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 (-1) = 0 ∧
    reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 1 = 0 := by
  obtain ⟨_, inverse⟩ := originalDepth_lipschitz (T := T) depth positive smooth band
  obtain ⟨⟨_, principal⟩, ⟨_, first⟩⟩ := physical_coefficients_lipschitz (T := T) depth positive smooth band
  have forcing : ContDiff ℝ ∞ (Function.uncurry (DriftNearUniformRampLift.liftForcing h T qEnd K)) :=
    DriftNearUniformRampLift.liftForcing_contDiff smooth fun t => (positive.trans_le (band t 0).1).ne'
  obtain ⟨_, force⟩ := slab_lipschitz (T := T) (h := h) (forcing.of_le (by simp))
  refine ⟨fun t x _ => reflectedDiffusivity_lower depth positive smooth.continuous band t x, ?_, ?_, ?_, ?_⟩
  · exact parabolicHolder_of_lipschitz αpos αlt
      (reflectedForcing_lipschitz depth positive smooth.continuous band inverse principal)
  · exact parabolicHolder_of_lipschitz αpos αlt
      (reflectedDrift_lipschitz depth positive smooth.continuous band inverse first)
  · exact parabolicHolder_of_lipschitz αpos αlt
      (reflectedForcing_lipschitz depth positive smooth.continuous band inverse force)
  · exact ramp_forcing_initial_beds depth positive smooth.continuous band T qEnd

end Ramp

end
end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.coordinate_time_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.coordinate_time_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.originalDepth_joint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.originalDepth_joint_bound

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.originalDepth_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.originalDepth_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedForcing_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedForcing_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedDrift_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedDrift_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.parabolicHolder_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.parabolicHolder_of_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.physical_coefficients_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.physical_coefficients_lipschitz

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.ramp_reflected_parabolic_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.ramp_reflected_parabolic_data
