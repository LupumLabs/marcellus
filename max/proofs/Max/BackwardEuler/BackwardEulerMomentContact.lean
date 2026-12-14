import Max.BackwardEuler.BackwardEulerMomentCharts

/-! # Laws on a supporting face of a moving Euler moment chart

The schedule type indexes joint atoms. The first component of an atom is its
tangent coordinate, the second its normal coordinate. The scale and error bounds
are evaluated at one parameter, so they may vary across a punctured interval.
-/

namespace Max.BackwardEulerCoupled

open Set Metric

set_option autoImplicit false
noncomputable section

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform estimates for a chart with limiting tangent row `p₀`, exposed
height `F`, and first normal coefficient `b` at scale `s`. -/
structure ContactChartEstimate (p₀ : Ω → E) (F b : Ω → ℝ) (chart : Ω → E × ℝ)
    (s D ω : ℝ) : Prop where
  tangent (z : Ω) : ‖(chart z).1 - p₀ z‖ ≤ D
  normal (z : Ω) : |(chart z).2 - (F z + s * b z)| ≤ s * ω

private theorem tilted_chartHull_lower {chart : Ω → E × ℝ} (slope : E →L[ℝ] ℝ) (s c : ℝ)
    (lower : ∀ z, c ≤ (chart z).2 - s * slope (chart z).1) :
    ∀ y ∈ convexHull ℝ (range chart), c ≤ y.2 - s * slope y.1 := by
  let φ := LinearMap.snd ℝ E ℝ - s • slope.toLinearMap.comp (LinearMap.fst ℝ E ℝ)
  exact convexHull_min (by rintro _ ⟨z, rfl⟩; exact lower z)
    (convex_halfSpace_ge φ.isLinear c)

private theorem ContactChartEstimate.tilted_lower {p₀ : Ω → E} {F b : Ω → ℝ}
    {chart : Ω → E × ℝ} {s D ω c : ℝ}
    (est : ContactChartEstimate p₀ F b chart s D ω) (hs : 0 ≤ s) (slope : E →L[ℝ] ℝ)
    (base : ∀ z, s * c ≤ F z + s * (b z - slope (p₀ z))) :
    ∀ y ∈ convexHull ℝ (range chart), s * (c - ‖slope‖ * D - ω) ≤ y.2 - s * slope y.1 := by
  apply tilted_chartHull_lower slope
  intro z
  have move : slope ((chart z).1 - p₀ z) ≤ ‖slope‖ * D := calc
    _ ≤ |slope ((chart z).1 - p₀ z)| := le_abs_self _
    _ ≤ ‖slope‖ * ‖(chart z).1 - p₀ z‖ := slope.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (est.tangent z) (norm_nonneg _)
  rw [map_sub] at move
  linarith only [base z, (abs_le.mp (est.normal z)).1, mul_le_mul_of_nonneg_left move hs]

/-- Each point of the moving hull satisfies the same tilted lower bound. A
checked collar controls schedules near the face. The global lower bound on the
tilted first coefficient controls the remaining schedules. -/
theorem chartHull_lower_of_contact_collar {p₀ : Ω → E} {F b : Ω → ℝ}
    {chart : Ω → E × ℝ} {s D ω g a₀ W : ℝ}
    (est : ContactChartEstimate p₀ F b chart s D ω) (hs : 0 ≤ s)
    (slope : E →L[ℝ] ℝ) (exposed : ∀ z, 0 ≤ F z)
    (global : ∀ z, -W ≤ b z - slope (p₀ z))
    (collar : ∀ z, F z ≤ a₀ → g ≤ b z - slope (p₀ z))
    (width : s * (W + g) ≤ a₀) :
    ∀ y ∈ convexHull ℝ (range chart), s * (g - ‖slope‖ * D - ω) ≤ y.2 - s * slope y.1 := by
  apply est.tilted_lower hs slope
  intro z
  by_cases inCollar : F z ≤ a₀
  · linarith only [exposed z, mul_le_mul_of_nonneg_left (collar z inCollar) hs]
  · linarith only [lt_of_not_ge inCollar, width, mul_le_mul_of_nonneg_left (global z) hs]

/-- A certified positive rational interval of exclusion. The scale is the
positive power `t ^ (k + 1)` throughout the punctured interval. -/
theorem zero_notMem_chartHull_on_contact_collar (δ : {d : ℚ // 0 < d}) (k : ℕ)
    {p₀ : Ω → E} {F b : Ω → ℝ} {chart : ℝ → Ω → E × ℝ} {D ω : ℝ → ℝ}
    {g a₀ W : ℝ} (hg : 0 < g) (slope : E →L[ℝ] ℝ) (exposed : ∀ z, 0 ≤ F z)
    (global : ∀ z, -W ≤ b z - slope (p₀ z))
    (collar : ∀ z, F z ≤ a₀ → g ≤ b z - slope (p₀ z))
    (bounds : ∀ t ∈ Ioc (0 : ℝ) (δ.val : ℝ),
      ContactChartEstimate p₀ F b (chart t) (t ^ (k + 1)) (D t) (ω t) ∧
      t ^ (k + 1) * (W + g) ≤ a₀ ∧ ‖slope‖ * D t + ω t ≤ g / 2) :
    ∀ t ∈ Ioc (0 : ℝ) (δ.val : ℝ), (0 : E × ℝ) ∉ convexHull ℝ (range (chart t)) := by
  intro t ht member
  obtain ⟨est, width, small⟩ := bounds t ht
  have hs := pow_pos ht.1 (k + 1)
  have gap := chartHull_lower_of_contact_collar est hs.le slope exposed global collar width 0 member
  change t ^ (k + 1) * (g - ‖slope‖ * D t - ω t) ≤ 0 - t ^ (k + 1) * slope 0 at gap
  rw [map_zero, mul_zero, sub_zero] at gap
  exact gap.not_gt (mul_pos hs (by linarith only [small, hg]))

variable {I J : Type*}

/-- A pair of finite joint means belongs to the chart hull with its original
weights and schedule labels. -/
theorem joint_mean_mem_chartHull [Fintype I] (chart : Ω → E × ℝ) (node : I → Ω)
    (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I) :
    (∑ i, w i • (chart (node i)).1, ∑ i, w i * (chart (node i)).2) ∈
      convexHull ℝ (range chart) := by
  apply mem_convexHull_of_exists_fintype w (fun i => chart (node i)) hw.1 hw.2
    (fun i => mem_range_self _)
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

/-- Convex interpolation at zero tangent. The positive-height law receives
weight `-l / (h - l)`. -/
theorem zero_mem_of_balanced_heights {K : Set (E × ℝ)} (hK : Convex ℝ K) {l h : ℝ}
    (low : ((0 : E), l) ∈ K) (high : ((0 : E), h) ∈ K) (hl : l < 0) (hh : 0 < h) :
    (0 : E × ℝ) ∈ K := by
  have den : 0 < h - l := sub_pos.mpr (hl.trans hh)
  have mass : h / (h - l) + -l / (h - l) = 1 := by
    rw [← add_div, ← sub_eq_add_neg, div_self den.ne']
  have law := hK low high (div_nonneg hh.le den.le) (div_nonneg (neg_nonneg.mpr hl.le) den.le) mass
  convert law using 1
  apply Prod.ext
  · simp
  · change (0 : ℝ) = h / (h-l) * l + -l / (h-l) * h
    field_simp
    ring

/-- Contact schedules whose limiting tangent coordinates surround the origin. -/
structure ContactAnchors (J : Type*) (p₀ : Ω → E) (F : Ω → ℝ) (a : ℝ) where
  node : J → Ω
  onFace (j : J) : F (node j) = 0
  cover : closedBall (0 : E) (2 * a) ⊆ convexHull ℝ (range fun j => p₀ (node j))

private theorem weighted_upper [Fintype I] {w x : I → ℝ} (hw : w ∈ stdSimplex ℝ I) {c : ℝ}
    (upper : ∀ i, x i ≤ c) : ∑ i, w i * x i ≤ c := calc
  _ ≤ ∑ i, w i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw.1 i)
  _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

private theorem weighted_norm [Fintype I] {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    {x : I → E} {c : ℝ} (upper : ∀ i, ‖x i‖ ≤ c) : ‖∑ i, w i • x i‖ ≤ c := calc
  _ ≤ ∑ i, ‖w i • x i‖ := norm_sum_le _ _
  _ = ∑ i, w i * ‖x i‖ := Finset.sum_congr rfl fun i _ => by
    rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
  _ ≤ _ := weighted_upper hw upper

/-- Every tangent vector of norm at most `a` is realized by the perturbed
finite anchors. Its accompanying normal coordinate is uniformly bounded. -/
theorem ContactChartEstimate.anchor_heights [Finite J] {p₀ : Ω → E} {F b : Ω → ℝ}
    {chart : Ω → E × ℝ} {s D ω a B : ℝ} (est : ContactChartEstimate p₀ F b chart s D ω)
    (anchors : ContactAnchors J p₀ F a) (ha : 0 < a) (hs : 0 ≤ s) (near : D ≤ a)
    (coeff : ∀ z, |b z| ≤ B) (y : E) (hy : ‖y‖ ≤ a) :
    ∃ n : ℝ, (y, n) ∈ convexHull ℝ (range chart) ∧ |n| ≤ s * (B + ω) := by
  have cover := closedBall_subset_finite_chartHull (ε := D) (by positivity : 0 < 2 * a)
    anchors.cover (new := fun j => (chart (anchors.node j)).1)
    (fun j => (norm_sub_rev _ _).le.trans (est.tangent (anchors.node j)))
  obtain ⟨K, _, w, p, hw, mass, hp, mean⟩ :=
    mem_convexHull_iff_exists_fintype.mp (cover (mem_closedBall_zero_iff.mpr
      (by linarith only [near, hy] : ‖y‖ ≤ 2 * a - D)))
  choose j hj using hp
  let z i := anchors.node (j i)
  have tangent : ∑ i, w i • (chart (z i)).1 = y := by simpa only [z, hj] using mean
  refine ⟨∑ i, w i * (chart (z i)).2, tangent ▸ joint_mean_mem_chartHull chart z w ⟨hw, mass⟩, ?_⟩
  apply weighted_norm (E := ℝ) (w := w) ⟨hw, mass⟩ (x := fun i => (chart (z i)).2)
  intro i
  have face := anchors.onFace (j i)
  change F (z i) = 0 at face
  have err := est.normal (z i)
  rw [face, zero_add] at err
  calc
    |(chart (z i)).2| = |((chart (z i)).2 - s * b (z i)) + s * b (z i)| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ s * (B + ω) := by
      rw [abs_mul, abs_of_nonneg hs]
      linarith only [err, mul_le_mul_of_nonneg_left (coeff (z i)) hs]

private theorem balance_with_anchors {K : Set (E × ℝ)} (conv : Convex ℝ K)
    {a D N n : ℝ} {e : E} (ha : 0 < a) (he : ‖e‖ ≤ D) (start : (e, n) ∈ K)
    (anchors : ∀ y : E, ‖y‖ ≤ a → ∃ h : ℝ, (y, h) ∈ K ∧ |h| ≤ N) :
    ∃ h : ℝ, ((0 : E), a / (a + D) * n + D / (a + D) * h) ∈ K ∧ |h| ≤ N := by
  have hD := (norm_nonneg e).trans he
  have den : 0 < a + D := add_pos_of_pos_of_nonneg ha hD
  have mass : a / (a + D) + D / (a + D) = 1 := by rw [← add_div, div_self den.ne']
  obtain ⟨y, hy, balance⟩ : ∃ y : E, ‖y‖ ≤ a ∧ (a / (a + D)) • e + (D / (a + D)) • y = 0 := by
    by_cases zero : D = 0
    · have eq : e = 0 := norm_le_zero_iff.mp (zero ▸ he)
      exact ⟨0, by simpa using ha.le, by simp [eq]⟩
    · have pos := lt_of_le_of_ne hD (Ne.symm zero)
      refine ⟨(- (a / D)) • e, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ha pos)]
        exact (mul_le_mul_of_nonneg_left he (div_pos ha pos).le).trans_eq (div_mul_cancel₀ _ zero)
      · rw [smul_smul, ← add_smul, show a / (a + D) + D / (a + D) * -(a / D) = 0 by
            field_simp; ring, zero_smul]
  obtain ⟨h, law, bound⟩ := anchors y hy
  refine ⟨h, ?_, bound⟩
  have member := conv start law (div_nonneg ha.le den.le) (div_nonneg hD den.le) mass
  change ((a / (a + D)) • e + (D / (a + D)) • y, _) ∈ K at member
  rwa [balance] at member

/-- A finite contact law with limiting mean tangent zero can be repaired.
The fraction `D/(a+D)` is placed on the contact anchors. The guarantee includes
the case of zero displacement. -/
theorem ContactChartEstimate.repaired_height [Fintype I] [Finite J]
    {p₀ : Ω → E} {F b : Ω → ℝ} {chart : Ω → E × ℝ} {s D ω a B β : ℝ}
    (est : ContactChartEstimate p₀ F b chart s D ω) (anchors : ContactAnchors J p₀ F a)
    (ha : 0 < a) (hs : 0 ≤ s) (near : D ≤ a) (coeff : ∀ z, |b z| ≤ B)
    (node : I → Ω) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    (face : ∀ i, F (node i) = 0) (balanced : ∑ i, w i • p₀ (node i) = 0)
    (cost : ∑ i, w i * b (node i) ≤ β) :
    ∃ l : ℝ, ((0 : E), l) ∈ convexHull ℝ (range chart) ∧
      l ≤ s * (a / (a + D) * β + D / (a + D) * B + ω) := by
  let e := ∑ i, w i • (chart (node i)).1
  let f := ∑ i, w i * (chart (node i)).2
  have small : ‖e‖ ≤ D := by
    have h := weighted_norm hw (fun i => est.tangent (node i))
    simpa only [smul_sub, Finset.sum_sub_distrib, balanced, sub_zero, e] using h
  have normal : f ≤ s * (β + ω) := by
    have h := weighted_upper hw (x := fun i => (chart (node i)).2 - s * b (node i)) (c := s * ω)
      (fun i => by simpa only [face, zero_add] using (abs_le.mp (est.normal (node i))).2)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _) s, ← Finset.mul_sum] at h
    dsimp [f]
    linarith only [h, mul_le_mul_of_nonneg_left cost hs]
  have hD := (norm_nonneg e).trans small
  have den := add_pos_of_pos_of_nonneg ha hD
  have mass : a / (a + D) + D / (a + D) = 1 := by rw [← add_div, div_self den.ne']
  obtain ⟨h, member, bound⟩ := balance_with_anchors (convex_convexHull ℝ (range chart)) ha small
    (joint_mean_mem_chartHull chart node w hw) (est.anchor_heights anchors ha hs near coeff)
  refine ⟨_, member, ?_⟩
  calc
    _ ≤ a / (a + D) * (s * (β + ω)) + D / (a + D) * (s * (B + ω)) :=
      add_le_add (mul_le_mul_of_nonneg_left normal (div_nonneg ha.le den.le))
        (mul_le_mul_of_nonneg_left (abs_le.mp bound).2 (div_nonneg hD den.le))
    _ = _ := by linear_combination s * ω * mass

/-- Balancing the tangent of a single upper schedule against the same anchors
gives a lower bound for an attainable height on the vertical axis. -/
theorem ContactChartEstimate.upper_height [Finite J] {p₀ : Ω → E} {F b : Ω → ℝ}
    {chart : Ω → E × ℝ} {s D ω a B A P : ℝ} (est : ContactChartEstimate p₀ F b chart s D ω)
    (anchors : ContactAnchors J p₀ F a) (ha : 0 < a) (hs : 0 ≤ s) (near : D ≤ a)
    (coeff : ∀ z, |b z| ≤ B) (z : Ω) (height : A ≤ F z) (size : ‖(chart z).1‖ ≤ P) :
    ∃ h : ℝ, ((0 : E), h) ∈ convexHull ℝ (range chart) ∧
      a / (a + P) * A - s * (B + ω) ≤ h := by
  have hP := (norm_nonneg _).trans size
  have den := add_pos_of_pos_of_nonneg ha hP
  have mass : a / (a + P) + P / (a + P) = 1 := by rw [← add_div, div_self den.ne']
  have lower : A - s * (B + ω) ≤ (chart z).2 := by
    linarith only [height, (abs_le.mp (est.normal z)).1, mul_le_mul_of_nonneg_left (abs_le.mp (coeff z)).1 hs]
  obtain ⟨h, member, bound⟩ := balance_with_anchors (convex_convexHull ℝ (range chart)) ha size
    (subset_convexHull ℝ _ (mem_range_self z)) (est.anchor_heights anchors ha hs near coeff)
  refine ⟨_, member, ?_⟩
  calc
    _ = a / (a + P) * (A - s * (B + ω)) + P / (a + P) * (-(s * (B + ω))) := by
      linear_combination s * (B + ω) * mass
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lower (div_nonneg ha.le den.le))
      (mul_le_mul_of_nonneg_left (abs_le.mp bound).1 (div_nonneg hP den.le))

/-- Two finite laws on the same schedule domain realize zero whenever their
tangent means vanish and their normal means have opposite signs. -/
theorem zero_mem_chartHull_of_balanced_laws [Fintype I] [Fintype J]
    (chart : Ω → E × ℝ) (low : I → Ω) (high : J → Ω) (u : I → ℝ) (v : J → ℝ)
    (hu : u ∈ stdSimplex ℝ I) (hv : v ∈ stdSimplex ℝ J)
    (ulo : ∑ i, u i • (chart (low i)).1 = 0) (vhi : ∑ j, v j • (chart (high j)).1 = 0)
    (hn : ∑ i, u i * (chart (low i)).2 < 0) (hp : 0 < ∑ j, v j * (chart (high j)).2) :
    (0 : E × ℝ) ∈ convexHull ℝ (range chart) :=
  zero_mem_of_balanced_heights (convex_convexHull ℝ (range chart))
    (ulo ▸ joint_mean_mem_chartHull chart low u hu)
    (vhi ▸ joint_mean_mem_chartHull chart high v hv) hn hp

/-- Interval admission from a strictly negative, tangentially balanced law on
the limiting face, finite contact anchors, and an upper schedule. The last two
scalar checks keep the repaired negative and positive heights apart. -/
theorem zero_mem_chartHull_on_negative_contact [Fintype I] [Finite J]
    (δ : {d : ℚ // 0 < d}) (k : ℕ) {p₀ : Ω → E} {F b : Ω → ℝ}
    {chart : ℝ → Ω → E × ℝ} {D ω : ℝ → ℝ} {a B A P g : ℝ}
    (anchors : ContactAnchors J p₀ F a) (ha : 0 < a) (hg : 0 < g) (coeff : ∀ z, |b z| ≤ B)
    (node : I → Ω) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    (face : ∀ i, F (node i) = 0) (balanced : ∑ i, w i • p₀ (node i) = 0)
    (cost : ∑ i, w i * b (node i) ≤ -g) (z : Ω) (height : A ≤ F z)
    (bounds : ∀ t ∈ Ioc (0 : ℝ) (δ.val : ℝ),
      ContactChartEstimate p₀ F b (chart t) (t ^ (k + 1)) (D t) (ω t) ∧ D t ≤ a ∧
      ‖(chart t z).1‖ ≤ P ∧ D t / (a + D t) * (B + g) + ω t ≤ g / 2 ∧
      t ^ (k + 1) * (B + ω t) < a / (a + P) * A) :
    ∀ t ∈ Ioc (0 : ℝ) (δ.val : ℝ), (0 : E × ℝ) ∈ convexHull ℝ (range (chart t)) := by
  intro t ht
  have hs := pow_pos ht.1 (k + 1)
  obtain ⟨est, near, size, small, gap⟩ := bounds t ht
  obtain ⟨l, low, hl⟩ := est.repaired_height anchors ha hs.le near coeff node w hw face balanced cost
  obtain ⟨h, high, hh⟩ := est.upper_height anchors ha hs.le near coeff z height size
  have den := add_pos_of_pos_of_nonneg ha ((norm_nonneg _).trans (est.tangent z))
  have mass : a / (a + D t) + D t / (a + D t) = 1 := by rw [← add_div, div_self den.ne']
  apply zero_mem_of_balanced_heights (convex_convexHull ℝ _) low high _ (by linarith only [gap, hh])
  apply lt_of_le_of_lt hl (mul_neg_of_pos_of_neg hs _)
  have rewriteCost : a / (a + D t) * -g + D t / (a + D t) * B + ω t =
      -g + (D t / (a + D t) * (B + g) + ω t) := by linear_combination -g * mass
  rw [rewriteCost]
  linarith only [small, hg]

/-! ## The optimized height on the zero-tangent fiber -/

/-- A dual inequality on the contact schedules lower-bounds the cost of every
tangentially balanced probability law there. Equality for one such law therefore
certifies the contact optimum. -/
theorem contact_dual_le_balanced_cost [Fintype I] {p₀ : Ω → E} {F b : Ω → ℝ} {β : ℝ}
    (slope : E →L[ℝ] ℝ) (dual : ∀ z, F z = 0 → β ≤ b z - slope (p₀ z))
    (node : I → Ω) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    (face : ∀ i, F (node i) = 0) (balanced : ∑ i, w i • p₀ (node i) = 0) :
    β ≤ ∑ i, w i * b (node i) := by
  have tilted := weighted_upper hw (fun i => neg_le_neg (dual (node i) (face i)))
  have mean := congrArg slope balanced
  rw [map_sum, map_zero] at mean
  simp only [map_smul, smul_eq_mul] at mean
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff, mul_sub, Finset.sum_sub_distrib,
    mean, sub_zero] using tilted

/-- The infimum of the normal means among all joint laws of zero tangent mean. -/
def balancedHeight (chart : Ω → E × ℝ) : ℝ :=
  sInf {h : ℝ | ((0 : E), h) ∈ convexHull ℝ (range chart)}

private theorem balanced_height_of_fiber_bounds {chart : Ω → E × ℝ} {s L U l : ℝ}
    (hs : 0 < s) (member : ((0 : E), l) ∈ convexHull ℝ (range chart)) (upper : l ≤ s * U)
    (lower : ∀ h : ℝ, ((0 : E), h) ∈ convexHull ℝ (range chart) → s * L ≤ h) :
    L ≤ balancedHeight chart / s ∧ balancedHeight chart / s ≤ U := by
  let S := {h : ℝ | ((0 : E), h) ∈ convexHull ℝ (range chart)}
  have below := le_csInf (s := S) ⟨l, member⟩ lower
  have above := (csInf_le (s := S) ⟨_, lower⟩ member).trans upper
  exact ⟨(le_div_iff₀ hs).2 (by rwa [mul_comm]), (div_le_iff₀ hs).2 (by rwa [mul_comm])⟩

/-- Uniform cost of the power bound away from contact. At exponent one the
linear loss is absorbed completely whenever `s * C ≤ 1`. -/
def contactPowerError (s C η : ℝ) : ℝ :=
  if η = 1 then 0 else C * (s * C) ^ (η / (1 - η))

private theorem power_departure_lower {x s C η : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hη : η ∈ Ioc (0 : ℝ) 1) (linear : η = 1 → s * C ≤ 1) :
    -(s * contactPowerError s C η) ≤ x - s * C * x ^ η := by
  by_cases one : η = 1
  · have size := linear one
    rw [one, contactPowerError, if_pos rfl, mul_zero, neg_zero, Real.rpow_one]
    simpa only [one_mul] using sub_nonneg.mpr (mul_le_mul_of_nonneg_right size hx)
  rw [contactPowerError, if_neg one]
  have rest : 0 < 1 - η := sub_pos.mpr (lt_of_le_of_ne hη.2 one)
  have hM := mul_nonneg hs hC
  have hpow := Real.rpow_nonneg hx η
  by_cases far : s * C ≤ x ^ (1 - η)
  · have split : x ^ (1 - η) * x ^ η = x := by
      rw [← Real.rpow_add_of_nonneg hx rest.le hη.1.le, sub_add_cancel, Real.rpow_one]
    have bound := (mul_le_mul_of_nonneg_right far hpow).trans_eq split
    exact (neg_nonpos.mpr (mul_nonneg hs (mul_nonneg hC (Real.rpow_nonneg hM _)))).trans
      (sub_nonneg.mpr bound)
  · have small := Real.rpow_le_rpow (Real.rpow_nonneg hx (1 - η)) (le_of_lt (lt_of_not_ge far))
      (div_nonneg hη.1.le rest.le)
    rw [← Real.rpow_mul hx, show (1 - η) * (η / (1 - η)) = η by field_simp] at small
    linarith only [hx, mul_le_mul_of_nonneg_left small hM]

/-- A global power estimate controls all competing laws. A finite primal
contact law and its perturbed anchors give the matching trial height. The
infimum uses the whole joint hull and permits schedules leaving the face. -/
theorem ContactChartEstimate.balanced_height_bounds [Fintype I] [Finite J]
    {p₀ : Ω → E} {F b : Ω → ℝ} {chart : Ω → E × ℝ} {s D ω a B β C η : ℝ}
    (est : ContactChartEstimate p₀ F b chart s D ω) (anchors : ContactAnchors J p₀ F a)
    (ha : 0 < a) (hs : 0 < s) (near : D ≤ a) (coeff : ∀ z, |b z| ≤ B)
    (node : I → Ω) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    (face : ∀ i, F (node i) = 0) (balanced : ∑ i, w i • p₀ (node i) = 0)
    (cost : ∑ i, w i * b (node i) ≤ β)
    (slope : E →L[ℝ] ℝ) (exposed : ∀ z, 0 ≤ F z) (hC : 0 ≤ C)
    (hη : η ∈ Ioc (0 : ℝ) 1) (linear : η = 1 → s * C ≤ 1)
    (power : ∀ z, β - C * (F z) ^ η ≤ b z - slope (p₀ z)) :
    β - contactPowerError s C η - ‖slope‖ * D - ω ≤ balancedHeight chart / s ∧
    balancedHeight chart / s ≤ a / (a + D) * β + D / (a + D) * B + ω := by
  obtain ⟨l, member, upper⟩ := est.repaired_height anchors ha hs.le near coeff node w hw face balanced cost
  have base (z : Ω) : s * (β - contactPowerError s C η) ≤ F z + s * (b z - slope (p₀ z)) := by
    linarith only [power_departure_lower (exposed z) hs.le hC hη linear,
      mul_le_mul_of_nonneg_left (power z) hs.le]
  apply balanced_height_of_fiber_bounds hs member upper
  intro h hh
  simpa only [map_zero, mul_zero, sub_zero] using est.tilted_lower hs.le slope base ((0 : E), h) hh

/-- On compact schedule space a strict contact inequality survives on a
positive-width collar. A minimum of `F` on the closed set of bad schedules
produces the width. -/
theorem exists_contact_collar [TopologicalSpace Ω] [CompactSpace Ω] {F tilted : Ω → ℝ}
    (cF : Continuous F) (ct : Continuous tilted) (exposed : ∀ z, 0 ≤ F z)
    {g β : ℝ} (slack : g < β) (dual : ∀ z, F z = 0 → β ≤ tilted z) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ z, F z ≤ a₀ → g ≤ tilted z := by
  let bad := {z | tilted z ≤ g}
  by_cases ne : bad.Nonempty
  · have closed : IsClosed bad := isClosed_le ct continuous_const
    obtain ⟨z₀, hz₀, minimum⟩ := closed.isCompact.exists_isMinOn ne cF.continuousOn
    have pos : 0 < F z₀ := (exposed z₀).lt_of_ne' fun eq =>
      slack.not_ge ((dual z₀ eq).trans hz₀)
    refine ⟨F z₀ / 2, by positivity, fun z hz => ?_⟩
    by_contra! h
    have lower := (isMinOn_iff.mp minimum) z h.le
    linarith only [hz, lower, pos]
  · exact ⟨1, zero_lt_one, fun z _ => le_of_not_ge fun h => ne ⟨z, h⟩⟩

open Filter
open scoped Topology

/-- For compact schedule space a checked contact primal and dual give the exact
first-order asymptotic of the optimized normal height. The tangent displacement
may decay more slowly than the normal scale. Compactness supplies the collar
widths at every positive slack. -/
theorem balanced_height_tendsto_of_contact_dual [TopologicalSpace Ω] [CompactSpace Ω]
    [Fintype I] [Finite J] (δ : {d : ℚ // 0 < d}) (k : ℕ) {p₀ : Ω → E}
    {F b : Ω → ℝ} {chart : ℝ → Ω → E × ℝ} {D ω : ℝ → ℝ} {a B β : ℝ}
    (anchors : ContactAnchors J p₀ F a) (ha : 0 < a) (coeff : ∀ z, |b z| ≤ B)
    (node : I → Ω) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    (face : ∀ i, F (node i) = 0) (balanced : ∑ i, w i • p₀ (node i) = 0)
    (cost : ∑ i, w i * b (node i) ≤ β) (slope : E →L[ℝ] ℝ)
    (cF : Continuous F) (tilt : Continuous fun z => b z - slope (p₀ z))
    (exposed : ∀ z, 0 ≤ F z) (dual : ∀ z, F z = 0 → β ≤ b z - slope (p₀ z))
    (hD : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 0)) (hω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0))
    (path : ∀ t ∈ Ioc (0 : ℝ) (δ.val : ℝ),
      ContactChartEstimate p₀ F b (chart t) (t ^ (k + 1)) (D t) (ω t)) :
    Tendsto (fun t => balancedHeight (chart t) / t ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 β) := by
  let L := 𝓝[>] (0 : ℝ)
  let U (t : ℝ) := a / (a + D t) * β + D t / (a + D t) * B + ω t
  obtain ⟨m, hm⟩ := (isCompact_range tilt).bddBelow
  have global (z : Ω) : - -m ≤ b z - slope (p₀ z) := by
    simpa only [neg_neg] using hm (mem_range_self z)
  have dpos : 0 < (δ.val : ℝ) := by exact_mod_cast δ.property
  have scale : Tendsto (fun t : ℝ => t ^ (k + 1)) L (𝓝 0) := by
    simpa only [id_eq, zero_pow (Nat.succ_ne_zero k)] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id L (𝓝 0)).pow (k + 1))
  have comparison (g : ℝ) (hg : g < β) : ∀ᶠ t in L,
      g - ‖slope‖ * D t - ω t ≤ balancedHeight (chart t) / t ^ (k + 1) ∧
      balancedHeight (chart t) / t ^ (k + 1) ≤ U t := by
    obtain ⟨a₀, pos, collar⟩ := exists_contact_collar cF tilt exposed hg dual
    have width : Tendsto (fun t : ℝ => t ^ (k + 1) * (-m + g)) L (𝓝 0) := by
      simpa only [zero_mul] using scale.mul_const (-m + g)
    filter_upwards [Ioc_mem_nhdsGT dpos, width.eventually_lt_const pos, hD.eventually_lt_const ha]
      with t ht hwidth near
    have hs := pow_pos ht.1 (k + 1)
    have est := path t ht
    obtain ⟨l, member, upper⟩ := est.repaired_height anchors ha hs.le near.le coeff node w hw face balanced cost
    apply balanced_height_of_fiber_bounds hs member upper
    intro h hh
    simpa only [map_zero, mul_zero, sub_zero] using
      chartHull_lower_of_contact_collar est hs.le slope exposed global collar hwidth.le ((0 : E), h) hh
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨g, hrg, hg⟩ := exists_between hr
    have limit : Tendsto (fun t => g - ‖slope‖ * D t - ω t) L (𝓝 g) := by
      simpa only [mul_zero, sub_zero] using
        ((tendsto_const_nhds (x := g)).sub (hD.const_mul ‖slope‖)).sub hω
    filter_upwards [comparison g hg, limit.eventually_const_lt hrg] with t h ht
    exact ht.trans_le h.1
  · intro r hr
    have den : Tendsto (fun t => a + D t) L (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hD
    have lim : Tendsto U L (𝓝 β) := by
      simpa only [U, Pi.div_apply, div_self ha.ne', zero_div, one_mul, zero_mul, add_zero] using
        ((((tendsto_const_nhds (x := a)).div den ha.ne').mul_const β).add
          ((hD.div den ha.ne').mul_const B)).add hω
    filter_upwards [comparison (β - 1) (by linarith), lim.eventually_lt_const hr] with t h ht
    exact h.2.trans_lt ht

/-! ## Affine pencils with common limiting chart and normal row -/

namespace CubicContactPencil

abbrev Domain := ↥(coupledBaseDomain (1 / 10))

/-- The supporting height vanishes on the slice `u = 1/2`. -/
def exposure (z : Domain) : ℝ := (z.val.1 - 1 / 2) ^ 2

/-- The coefficient of the normal row agrees on all schedules in both pencils. -/
def normalCoefficient (z : Domain) : ℝ := (z.val.2 - 1 / 2) - (z.val.1 - 1 / 2)

private def cubic (u : ℝ) : ℝ := u ^ 3 - 1 / 2

/-- After the first row is divided by `t`, only the second tangent row sees `σ`. -/
def chart (σ t : ℝ) (z : Domain) : (ℝ × ℝ) × ℝ :=
  ((z.val.2 ^ 2 - 9 / 32, z.val.2 - 1 / 2 + σ * t * cubic z.val.1),
    exposure z + t * normalCoefficient z)

/-- Raw coefficients in the centered monomial order `u, u², u³, v, v²`. -/
def coefficients (σ t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  ![![0, 0, 0, 0, t], ![0, 0, σ * t, 1, 0], ![-1 - t, 1, 0, t, 0]]

theorem coefficients_affine (σ t : ℝ) :
    coefficients σ t = coefficients σ 0 + t • (coefficients σ 1 - coefficients σ 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coefficients, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

/-- This minor has one simple zero at the axis. The last two rows at the axis
have an invertible minor with columns `u², v`. -/
theorem pivot_determinants (σ t : ℝ) :
    ((coefficients σ t).submatrix id ![1, 3, 4]).det = -t ∧
    ((coefficients σ 0).submatrix ![1, 2] ![1, 3]).det = -1 ∧
    (coefficients σ 0) 0 = 0 := by
  constructor
  · simp [coefficients, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  constructor
  · norm_num [coefficients, Matrix.det_fin_two, Matrix.submatrix_apply,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  · ext j
    fin_cases j <;> rfl

/-- Joint schedule values with the prescribed common target subtracted. -/
def moments (z : Domain) : Fin 5 → ℝ :=
  ![z.val.1 - 1 / 2, z.val.1 ^ 2 - 1 / 4, cubic z.val.1, z.val.2 - 1 / 2, z.val.2 ^ 2 - 9 / 32]

private def rawLift (t : ℝ) : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun x := ((t * x.1.1, x.1.2), x.2)
  map_add' _ _ := Prod.ext (Prod.ext (mul_add ..) rfl) rfl
  map_smul' _ _ := Prod.ext (Prod.ext (mul_left_comm ..) rfl) rfl

/-- The three evaluated raw rows, retaining the same grouping as the chart. -/
def raw (σ t : ℝ) (z : Domain) : (ℝ × ℝ) × ℝ :=
  let y := (coefficients σ t).mulVec (moments z)
  ((y 0, y 1), y 2)

theorem raw_factor (σ t : ℝ) (z : Domain) :
    raw σ t z = ((t * (chart σ t z).1.1, (chart σ t z).1.2), (chart σ t z).2) := by
  ext <;> simp [raw, coefficients, moments, chart, exposure, normalCoefficient, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two] <;> ring

theorem raw_hull_iff_chart {t : ℝ} (ht : t ≠ 0) (σ : ℝ) :
    (0 : (ℝ × ℝ) × ℝ) ∈ convexHull ℝ (range (raw σ t)) ↔
      (0 : (ℝ × ℝ) × ℝ) ∈ convexHull ℝ (range (chart σ t)) := by
  have image : range (raw σ t) = rawLift t '' range (chart σ t) := by
    rw [← range_comp]
    exact congrArg range (funext (raw_factor σ t))
  rw [image, ← LinearMap.image_convexHull]
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, member, zero⟩
    have hx : t * x = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) zero
    have hy : y = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) zero
    have hz : z = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) zero
    have eq : ((x, y), z) = 0 := Prod.ext (Prod.ext ((mul_eq_zero.mp hx).resolve_left ht) hy) hz
    rwa [eq] at member
  · exact fun h => ⟨0, h, map_zero _⟩

/-- The entire axis chart and the entire normal polynomial coincide. On the
exposed slice the normal coefficient is exactly the second tangent row. -/
theorem common_contact_data (σ τ t : ℝ) :
    chart σ 0 = chart τ 0 ∧ (∀ z, (chart σ t z).2 = (chart τ t z).2) ∧
      (∀ z, 0 ≤ exposure z) ∧ (∀ z, exposure z = 0 ↔ z.val.1 = 1 / 2) ∧
      ∀ z, exposure z = 0 → normalCoefficient z = (chart σ 0 z).1.2 := by
  refine ⟨by funext z; simp [chart], fun _ => rfl, fun z => sq_nonneg _, ?_, ?_⟩
  · intro z
    simp [exposure, sub_eq_zero]
  · intro z h
    have hz : z.val.1 = 1 / 2 := by simpa [exposure, sub_eq_zero] using h
    simp [normalCoefficient, hz, chart]

/-- Every finite law with balanced limiting tangent and contact support has
normal cost zero, for both pencils. -/
theorem balanced_contact_cost {K : Type*} [Fintype K] (σ : ℝ) (node : K → Domain)
    (w : K → ℝ) (face : ∀ i, exposure (node i) = 0)
    (balanced : ∑ i, w i • (chart σ 0 (node i)).1 = 0) : ∑ i, w i * normalCoefficient (node i) = 0 := by
  have h := congrArg (fun x : ℝ × ℝ => x.2) balanced
  change (∑ i, w i • (chart σ 0 (node i)).1).2 = 0 at h
  rw [Prod.snd_sum] at h
  change (∑ i, w i * (chart σ 0 (node i)).1.2) = 0 at h
  simpa only [(common_contact_data σ σ 0).2.2.2.2 _ (face _)] using h

private def levels : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]

private def node (u : ℝ) (hu : u ∈ Icc (2 / 5 : ℝ) 1) (i : Fin 3) : Domain :=
  ⟨(u, levels i), by
    have vlow : (1 / 4 : ℝ) ≤ levels i := by
      fin_cases i <;> norm_num [levels, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    have vhigh : levels i ≤ 1 := by
      fin_cases i <;> norm_num [levels, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    have nonneg : 0 ≤ u := by linarith only [hu.1]
    exact ⟨⟨nonneg, hu.2⟩, ⟨by linarith only [vlow], vhigh⟩, by
      linarith only [mul_le_mul_of_nonneg_left vlow nonneg, hu.1]⟩⟩

private def weights (a j : ℝ) : Fin 3 → ℝ :=
  ![1 / 4 + 8 * a - 10 * j, 1 / 2 - 16 * a + 16 * j, 1 / 4 + 8 * a - 6 * j]

private theorem weights_mem {a j : ℝ} (ha : |a| ≤ 1 / 128) (hj : |j| ≤ 1 / 64) :
    weights a j ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨al, ah⟩ := abs_le.mp ha
  obtain ⟨jl, jh⟩ := abs_le.mp hj
  constructor
  · intro i
    fin_cases i <;> dsimp [weights] <;> linarith
  · rw [Fin.sum_univ_three]
    change (1 / 4 + 8 * a - 10 * j) + (1 / 2 - 16 * a + 16 * j) + (1 / 4 + 8 * a - 6 * j) = 1
    ring

private theorem node_means (σ t u : ℝ) (hu : u ∈ Icc (2 / 5 : ℝ) 1) (a j : ℝ) :
    (∑ i, weights a j i • (chart σ t (node u hu i)).1) = (a, j + σ * t * cubic u) ∧
    (∑ i, weights a j i * (chart σ t (node u hu i)).2) =
      (u - 1 / 2) ^ 2 + t * (j - (u - 1 / 2)) := by
  constructor
  · ext <;> simp [Fin.sum_univ_three, weights, chart, node, levels, Matrix.cons_val_two] <;> ring
  · simp [Fin.sum_univ_three, weights, chart, exposure, normalCoefficient, node, levels,
      Matrix.cons_val_two]
    ring

/-- At the limiting parameter three admissible contact schedules cover a
tangent ball of radius `1/128` in the product norm. -/
theorem limiting_anchors (σ : ℝ) :
    Nonempty (ContactAnchors (Fin 3) (fun z => (chart σ 0 z).1) exposure (1 / 256)) := by
  let u : ℝ := 1 / 2
  have hu : u ∈ Icc (2 / 5 : ℝ) 1 := by norm_num [u]
  refine ⟨⟨node u hu, fun i => by norm_num [exposure, node, u], ?_⟩⟩
  intro y hy
  have bound : ‖y‖ ≤ 1 / 128 := by convert mem_closedBall_zero_iff.mp hy using 1; norm_num
  have ha : |y.1| ≤ 1 / 128 := (norm_fst_le y).trans bound
  have hj : |y.2| ≤ 1 / 64 := (norm_snd_le y).trans (by linarith only [bound])
  have hw := weights_mem ha hj
  apply mem_convexHull_of_exists_fintype (weights y.1 y.2)
    (fun i => (chart σ 0 (node u hu i)).1) hw.1 hw.2 (fun i => mem_range_self i)
  simpa using (node_means σ 0 u hu y.1 y.2).1

/-- The three positive masses on the limiting face attain the common balanced
normal cost zero in the full chart. -/
theorem axis_contact_law (σ : ℝ) :
    ∃ (z : Fin 3 → Domain) (w : Fin 3 → ℝ), w ∈ stdSimplex ℝ (Fin 3) ∧
      (∀ i, 0 < w i) ∧ (∀ i, exposure (z i) = 0) ∧
      (∑ i, w i • (chart σ 0 (z i)).1) = 0 ∧ (∑ i, w i * normalCoefficient (z i)) = 0 := by
  have hu : (1 / 2 : ℝ) ∈ Icc (2 / 5 : ℝ) 1 := by norm_num
  let z := node (1 / 2) hu
  have face (i : Fin 3) : exposure (z i) = 0 := by norm_num [exposure, z, node]
  have bal : (∑ i, weights 0 0 i • (chart σ 0 (z i)).1) = 0 := by
    convert (node_means σ 0 (1 / 2) hu 0 0).1 using 1
    exact Prod.ext rfl (by simp)
  refine ⟨z, weights 0 0, weights_mem (by norm_num) (by norm_num), ?_, face, bal,
    balanced_contact_cost σ z (weights 0 0) face bal⟩
  intro i
  fin_cases i <;> norm_num [weights, Matrix.cons_val_two]

private def cubicSlope (u : ℝ) : ℝ := u ^ 2 + u / 2 + 1 / 4

private theorem cubicSlope_bound {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |cubicSlope u| ≤ 2 := by
  dsimp [cubicSlope]
  rw [abs_of_nonneg (by linarith only [sq_nonneg u, hu.1])]
  linarith only [pow_le_one₀ hu.1 hu.2 (n := 2), hu.2]

private theorem tilted_cubic_bound {σ u : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    |σ * t * cubicSlope u| ≤ 2 * |t| := calc
  _ = |σ| * |t| * |cubicSlope u| := by simp only [abs_mul]
  _ ≤ (1 * |t|) * 2 := mul_le_mul (mul_le_mul_of_nonneg_right hσ (abs_nonneg t))
    (cubicSlope_bound hu) (abs_nonneg _) (by positivity)
  _ = _ := by ring

/-- Leading coefficient of the minimum normal height at zero tangent. -/
def quadraticCoefficient (σ : ℝ) : ℝ := -1 / 4 + 3 / 8 * σ

/-- Completing the square gives a lower bound on every joint law, including
laws with schedules outside the limiting contact slice. -/
theorem hull_second_order_lower {σ : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) :
    ∀ y ∈ convexHull ℝ (range (chart σ t)),
      t ^ 2 * (quadraticCoefficient σ - |t| - t ^ 2) ≤ y.2 - t * y.1.2 := by
  apply tilted_chartHull_lower (ContinuousLinearMap.snd ℝ ℝ ℝ)
  intro z
  let u := z.val.1
  let x := u - 1 / 2
  let m := σ * t * cubicSlope u
  have hm : |m| ≤ 2 * |t| := tilted_cubic_bound hσ t z.property.1
  have mq : m ^ 2 ≤ 4 * t ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg m) (by positivity : 0 ≤ 2 * |t|)).mpr hm
    rw [sq_abs, mul_pow (2 : ℝ) |t|, sq_abs] at h
    linarith only [h]
  have penalty : m / 2 + m ^ 2 / 4 ≤ |t| + t ^ 2 := by
    linarith only [(le_abs_self m).trans hm, mq]
  have square : (chart σ t z).2 - t * (chart σ t z).1.2 =
      (x - t * (1 + m) / 2) ^ 2 + t ^ 2 * (quadraticCoefficient σ - (m / 2 + m ^ 2 / 4)) := by
    dsimp [x, m, u, cubicSlope, cubic, chart, exposure, normalCoefficient, quadraticCoefficient]
    ring
  change _ ≤ (chart σ t z).2 - t * (chart σ t z).1.2
  rw [square]
  linarith only [sq_nonneg (x - t * (1 + m) / 2), mul_le_mul_of_nonneg_left penalty (sq_nonneg t)]

private theorem slice_height {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 1 / 32)
    (u : ℝ) (hu : u ∈ Icc (2 / 5 : ℝ) 1) :
    ((0 : ℝ × ℝ), (u - 1 / 2) ^ 2 + t * (-(σ * t * cubic u) - (u - 1 / 2))) ∈
      convexHull ℝ (range (chart σ t)) := by
  have nonneg : 0 ≤ u := by linarith only [hu.1]
  have hc : |cubic u| ≤ 1 / 2 := by
    dsimp [cubic]
    exact abs_le.mpr ⟨by linarith only [pow_nonneg nonneg 3],
      by linarith only [pow_le_one₀ nonneg hu.2 (n := 3)]⟩
  have small : |-(σ * t * cubic u)| ≤ 1 / 64 := calc
    _ = |σ| * |t| * |cubic u| := by simp only [abs_mul, abs_neg]
    _ ≤ (1 * (1 / 32)) * (1 / 2) := mul_le_mul
      (mul_le_mul hσ ht (abs_nonneg t) zero_le_one) hc (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num
  let j := -(σ * t * cubic u)
  have law := joint_mean_mem_chartHull (chart σ t) (node u hu) (weights 0 j)
    (weights_mem (by norm_num) small)
  obtain ⟨tangent, normal⟩ := node_means σ t u hu 0 j
  rw [tangent, normal] at law
  have bal : (0, j + σ * t * cubic u) = (0 : ℝ × ℝ) := Prod.ext rfl (neg_add_cancel _)
  simpa only [bal, j] using law

/-- The moving slice `u = (1+t)/2` gives a tangentially balanced trial law
whose deviation from the quadratic coefficient is at most `t² |t|`. -/
theorem second_order_trial {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 1 / 32) :
    ∃ h : ℝ, ((0 : ℝ × ℝ), h) ∈ convexHull ℝ (range (chart σ t)) ∧
      |h - t ^ 2 * quadraticCoefficient σ| ≤ t ^ 2 * |t| := by
  let u := (1 + t) / 2
  have hu : u ∈ Icc (2 / 5 : ℝ) 1 := by
    dsimp only [u, mem_Icc]
    constructor <;> linarith only [(abs_le.mp ht).1, (abs_le.mp ht).2]
  refine ⟨_, slice_height hσ ht u hu, ?_⟩
  have hm := tilted_cubic_bound hσ t (u := u) ⟨by linarith only [hu.1], hu.2⟩
  have diff : (u - 1 / 2) ^ 2 + t * (-(σ * t * cubic u) - (u - 1 / 2)) -
      t ^ 2 * quadraticCoefficient σ = -(t ^ 2 * (σ * t * cubicSlope u)) / 2 := by
    dsimp [u, cubic, cubicSlope, quadraticCoefficient]
    ring
  rw [diff, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

/-- The rescaled optimal balanced height is within `|t| + t²` of its exact
second-order coefficient for either sign of the parameter. -/
theorem balanced_height_second_order {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : t ≠ 0) (small : |t| ≤ 1 / 32) :
    |balancedHeight (chart σ t) / t ^ 2 - quadraticCoefficient σ| ≤ |t| + t ^ 2 := by
  let S := {h : ℝ | ((0 : ℝ × ℝ), h) ∈ convexHull ℝ (range (chart σ t))}
  have lower (h : ℝ) (hh : h ∈ S) : t ^ 2 * (quadraticCoefficient σ - |t| - t ^ 2) ≤ h := by
    have bound := hull_second_order_lower hσ t ((0 : ℝ × ℝ), h) hh
    change _ ≤ h - t * 0 at bound
    simpa only [mul_zero, sub_zero] using bound
  obtain ⟨h, law, bound⟩ := second_order_trial hσ small
  have hlo := le_csInf (s := S) ⟨h, law⟩ lower
  have hhi := csInf_le (s := S) ⟨_, lower⟩ law
  have hpos := sq_pos_of_ne_zero ht
  change _ ≤ balancedHeight (chart σ t) at hlo
  change balancedHeight (chart σ t) ≤ h at hhi
  apply abs_le.mpr
  constructor
  · have lo : quadraticCoefficient σ - |t| - t ^ 2 ≤ balancedHeight (chart σ t) / t ^ 2 :=
      (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
    linarith only [lo]
  · have hi : balancedHeight (chart σ t) / t ^ 2 ≤ quadraticCoefficient σ + |t| :=
      (div_le_iff₀ hpos).mpr (by linarith only [hhi, (abs_le.mp bound).2])
    linarith only [hi, hpos]

private theorem positive_excluded {t : ℝ} (ht : t ≠ 0) (small : |t| ≤ 1 / 32) :
    (0 : (ℝ × ℝ) × ℝ) ∉ convexHull ℝ (range (chart 1 t)) := by
  intro member
  have lo := hull_second_order_lower (σ := 1) (by norm_num) t 0 member
  have ht2 := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1 / 32)).mpr small
  rw [sq_abs] at ht2
  have gap : 0 < quadraticCoefficient 1 - |t| - t ^ 2 := by
    norm_num [quadraticCoefficient]
    linarith only [small, ht2]
  change t ^ 2 * (quadraticCoefficient 1 - |t| - t ^ 2) ≤ 0 - t * 0 at lo
  rw [mul_zero, sub_zero] at lo
  exact lo.not_gt (mul_pos (sq_pos_of_ne_zero ht) gap)

private theorem negative_admitted {t : ℝ} (ht : t ≠ 0) (small : |t| ≤ 1 / 32) :
    (0 : (ℝ × ℝ) × ℝ) ∈ convexHull ℝ (range (chart (-1) t)) := by
  have low := slice_height (σ := -1) (by norm_num) small (1 / 2) (by norm_num)
  have high := slice_height (σ := -1) (by norm_num) small 1 (by norm_num)
  apply zero_mem_of_balanced_heights (convex_convexHull ℝ _) low high
  · norm_num [cubic]
    nlinarith only [sq_pos_of_ne_zero ht]
  · norm_num [cubic]
    linarith only [(abs_le.mp small).2, sq_nonneg t]

/-- The affine raw pencils have opposite answers on both punctured sides of
the same rank drop. They have the same full limiting chart and the same first
normal coefficient on the whole admissible schedule domain. -/
theorem opposite_raw_decisions {t : ℝ} (ht : 0 < |t|) (small : |t| ≤ 1 / 32) :
    (0 : (ℝ × ℝ) × ℝ) ∉ convexHull ℝ (range (raw 1 t)) ∧
      (0 : (ℝ × ℝ) × ℝ) ∈ convexHull ℝ (range (raw (-1) t)) := by
  have ne := abs_pos.mp ht
  rw [raw_hull_iff_chart ne, raw_hull_iff_chart ne]
  exact ⟨positive_excluded ne small, negative_admitted ne small⟩

end CubicContactPencil

/-- info: 'Max.BackwardEulerCoupled.chartHull_lower_of_contact_collar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartHull_lower_of_contact_collar

/-- info: 'Max.BackwardEulerCoupled.zero_notMem_chartHull_on_contact_collar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_notMem_chartHull_on_contact_collar

/-- info: 'Max.BackwardEulerCoupled.ContactChartEstimate.anchor_heights' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContactChartEstimate.anchor_heights

/-- info: 'Max.BackwardEulerCoupled.ContactChartEstimate.repaired_height' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContactChartEstimate.repaired_height

/-- info: 'Max.BackwardEulerCoupled.zero_mem_chartHull_of_balanced_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_mem_chartHull_of_balanced_laws

/-- info: 'Max.BackwardEulerCoupled.zero_mem_chartHull_on_negative_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_mem_chartHull_on_negative_contact

/-- info: 'Max.BackwardEulerCoupled.ContactChartEstimate.balanced_height_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContactChartEstimate.balanced_height_bounds

/-- info: 'Max.BackwardEulerCoupled.balanced_height_tendsto_of_contact_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms balanced_height_tendsto_of_contact_dual

/-- info: 'Max.BackwardEulerCoupled.CubicContactPencil.opposite_raw_decisions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CubicContactPencil.opposite_raw_decisions

/-- info: 'Max.BackwardEulerCoupled.CubicContactPencil.balanced_height_second_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CubicContactPencil.balanced_height_second_order

end

end Max.BackwardEulerCoupled
