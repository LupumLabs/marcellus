import Max.BackwardEuler.BackwardEulerMomentRadius
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Recovering finite laws on queried moment columns

Directions and columns use the maximum norm on `Fin m → ℝ`. The dot product pairs
these coordinates with a dual direction whose normalization uses the sum of
absolute entries. The enclosure supplied by a central-cut search may change
adaptively with its selected columns.
-/

namespace Max.LossRelative

open Set Metric MeasureTheory

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {J Ω : Type*}

/-- The normalization used before querying continuous support. -/
def momentQueryL1 (u : Fin m → ℝ) : ℝ := ∑ i, |u i|

/-- The search queries this direction at a nonzero center. -/
def momentQueryDirection (u : Fin m → ℝ) : Fin m → ℝ := (momentQueryL1 u)⁻¹ • u

private theorem coordinate_le_queryL1 (u : Fin m → ℝ) (i : Fin m) :
    |u i| ≤ momentQueryL1 u :=
  Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)

private theorem queryL1_pos {u : Fin m → ℝ} (hu : u ≠ 0) : 0 < momentQueryL1 u := by
  by_contra! h
  exact hu (funext fun i => abs_nonpos_iff.mp ((coordinate_le_queryL1 u i).trans h))

private theorem queryL1_smul (c : ℝ) (u : Fin m → ℝ) :
    momentQueryL1 (c • u) = |c| * momentQueryL1 u := by
  simp [momentQueryL1, Finset.mul_sum, abs_mul]

theorem momentQueryDirection_unit {u : Fin m → ℝ} (hu : u ≠ 0) :
    momentQueryL1 (momentQueryDirection u) = 1 := by
  rw [momentQueryDirection, queryL1_smul, abs_of_pos (inv_pos.mpr (queryL1_pos hu)),
    inv_mul_cancel₀ (queryL1_pos hu).ne']

/-- The search box for unnormalized dual centers. -/
def momentDualBox (m : ℕ) : Set (Fin m → ℝ) := {u | ∀ i, |u i| ≤ 1}

private theorem queryL1_le_dim {u : Fin m → ℝ} (h : u ∈ momentDualBox m) :
    momentQueryL1 u ≤ m := by
  simpa [momentQueryL1] using
    (Finset.sum_le_card_nsmul Finset.univ (fun i => |u i|) (1 : ℝ) (fun i _ => h i))

private theorem abs_dotProduct_le_queryL1 (u z : Fin m → ℝ) {η : ℝ}
    (error : ∀ i, |z i| ≤ η) : |u ⬝ᵥ z| ≤ momentQueryL1 u * η := by
  calc
    _ ≤ ∑ i, |u i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * η := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (error i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- A normalized additive support witness for the entire continuous family
bounds the rounded row at the actual, unnormalized center. At a zero center any
selected node suffices. -/
theorem momentQuery_row_le {φ : Ω → Fin m → ℝ} {u v q : Fin m → ℝ} {σ η : ℝ}
    (x : Ω) (member : v ∈ convexHull ℝ (range φ))
    (support : u ≠ 0 → ∀ z, momentQueryDirection u ⬝ᵥ φ z ≤ momentQueryDirection u ⬝ᵥ φ x + σ)
    (rounded : ∀ i, |φ x i - q i| ≤ η) :
    u ⬝ᵥ (v - q) ≤ momentQueryL1 u * (σ + η) := by
  by_cases zero : u = 0
  · simp [zero, momentQueryL1]
  have pos := queryL1_pos zero
  let a := momentQueryDirection u
  have hull : convexHull ℝ (range φ) ⊆ {z | a ⬝ᵥ z ≤ a ⬝ᵥ φ x + σ} := by
    apply convexHull_min _ (convex_halfSpace_le ((dotProductEquiv ℝ (Fin m)) a).isLinear _)
    rintro _ ⟨z, rfl⟩
    exact support zero z
  have unscale (z : Fin m → ℝ) : momentQueryL1 u * (a ⬝ᵥ z) = u ⬝ᵥ z := by
    simp only [a, momentQueryDirection, smul_dotProduct, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ pos.ne', one_mul]
  have near := (le_abs_self _).trans (abs_dotProduct_le_queryL1 u (φ x - q) rounded)
  have target : a ⬝ᵥ v ≤ a ⬝ᵥ φ x + σ := hull member
  have raw := mul_le_mul_of_nonneg_left target pos.le
  rw [mul_add, unscale, unscale] at raw
  rw [dotProduct_sub] at near ⊢
  linarith only [raw, near]

/-- The original threshold row is preserved by the central cut at an in-box
center whenever the combined support and column budgets fit below the threshold. -/
theorem momentQuery_central_cut {φ : Ω → Fin m → ℝ} {u v q : Fin m → ℝ} {σ η ρ : ℝ}
    (x : Ω) (member : v ∈ convexHull ℝ (range φ)) (box : u ∈ momentDualBox m)
    (errors : 0 ≤ σ + η) (budget : (m : ℝ) * (σ + η) < ρ)
    (support : u ≠ 0 → ∀ z, momentQueryDirection u ⬝ᵥ φ z ≤ momentQueryDirection u ⬝ᵥ φ x + σ)
    (rounded : ∀ i, |φ x i - q i| ≤ η) :
    u ⬝ᵥ (v - q) < ρ ∧
      {y | ρ ≤ y ⬝ᵥ (v - q)} ⊆ {y | 0 ≤ (y - u) ⬝ᵥ (v - q)} := by
  have cut := (momentQuery_row_le x member support rounded).trans_lt
    ((mul_le_mul_of_nonneg_right (queryL1_le_dim box) errors).trans_lt budget)
  refine ⟨cut, fun y hy => ?_⟩
  change 0 ≤ (y - u) ⬝ᵥ (v - q)
  rw [sub_dotProduct]
  exact sub_nonneg.mpr (cut.le.trans hy)

/-- All original rows from the retained columns, intersected with the dual box. -/
def momentDualRows (v : Fin m → ℝ) (q : J → Fin m → ℝ) (ρ : ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ momentDualBox m ∧ ∀ j, ρ ≤ y ⬝ᵥ (v - q j)}

/-- A finite nonempty hull disjoint from a closed maximum-norm ball has a normalized
coordinate separator. Evaluating at the opposite signed corner of the ball
accounts exactly for the sum of absolute coefficients. -/
theorem exists_momentQuery_separator [Finite J] [Nonempty J] {v : Fin m → ℝ}
    {q : J → Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (apart : Disjoint (convexHull ℝ (range q)) (closedBall v r)) :
    ∃ w : Fin m → ℝ, momentQueryL1 w = 1 ∧ ∀ j, r < w ⬝ᵥ (v - q j) := by
  classical
  obtain ⟨f, a, b, below, gap, above⟩ := geometric_hahn_banach_closed_compact
    (convex_convexHull ℝ _) ((finite_range q).isClosed_convexHull ℝ)
    (convex_closedBall v r) (isCompact_closedBall v r) apart
  let u := (dotProductEquiv ℝ (Fin m)).symm f.toLinearMap
  have eval (z : Fin m → ℝ) : u ⬝ᵥ z = f z :=
    congrArg (fun g : Module.Dual ℝ (Fin m → ℝ) => g z)
      ((dotProductEquiv ℝ (Fin m)).apply_symm_apply f.toLinearMap)
  let s : Fin m → ℝ := fun i => if 0 ≤ u i then 1 else -1
  have abs_s (i : Fin m) : |s i| = 1 := by by_cases h : 0 ≤ u i <;> simp [s, h]
  have corner : v - r • s ∈ closedBall v r := by
    rw [mem_closedBall, dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    change |v i - r * s i - v i| ≤ r
    rw [show v i - r * s i - v i = -(r * s i) by ring, abs_neg, abs_mul, abs_of_nonneg hr,
      abs_s, mul_one]
  have signEval : u ⬝ᵥ s = momentQueryL1 u := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ u i
    · simp [s, hi, abs_of_nonneg hi]
    · simp [s, hi, abs_of_neg (lt_of_not_ge hi)]
  have unnormalized (j : J) : r * momentQueryL1 u < u ⬝ᵥ (v - q j) := by
    have strict := ((below _ (subset_convexHull ℝ _ (mem_range_self j))).trans gap).trans
      (above _ corner)
    rw [← eval, ← eval, dotProduct_sub, dotProduct_smul, smul_eq_mul, signEval] at strict
    rw [dotProduct_sub]
    linarith only [strict]
  have nonzero : u ≠ 0 := by
    intro h
    have hgap := unnormalized (Classical.ofNonempty : J)
    simp [h, momentQueryL1] at hgap
  refine ⟨momentQueryDirection u, momentQueryDirection_unit nonzero, fun j => ?_⟩
  rw [momentQueryDirection, smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul]
  exact (lt_div_iff₀ (queryL1_pos nonzero)).mpr (unnormalized j)

/-- Missing the radius-`4ρ` target ball leaves a radius-`ρ/(2m)` closed ball
inside all original dual rows. This ball is in the maximum norm, so it also
contains the Euclidean ball of the same radius in these coordinates. -/
theorem exists_closedBall_subset_momentDualRows [Finite J] [Nonempty J] (hm : 0 < m)
    {v : Fin m → ℝ} {q : J → Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (small : ρ ≤ 1)
    (target : v ∈ Icc (0 : Fin m → ℝ) 1) (columns : ∀ j, q j ∈ Icc (0 : Fin m → ℝ) 1)
    (apart : Disjoint (convexHull ℝ (range q)) (closedBall v (4 * ρ))) :
    ∃ c : Fin m → ℝ, closedBall c (ρ / (2 * m)) ⊆ momentDualRows v q ρ := by
  obtain ⟨w, unit, sep⟩ := exists_momentQuery_separator (by positivity : 0 ≤ 4 * ρ) apart
  let c := (1 / 2 : ℝ) • w
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdim : (0 : ℝ) < m := by exact_mod_cast hm
  have denom : (0 : ℝ) < 2 * m := by positivity
  have rad : 0 ≤ ρ / (2 * m) := (div_pos hρ denom).le
  have radHalf : ρ / (2 * m) ≤ 1 / 2 := (div_le_iff₀ denom).mpr (by linarith)
  have scale : (m : ℝ) * (ρ / (2 * m)) = ρ / 2 := by field_simp
  refine ⟨c, fun y hy => ?_⟩
  have move (i : Fin m) : |y i - c i| ≤ ρ / (2 * m) := by
    simpa only [Real.dist_eq] using (dist_pi_le_iff rad).mp (mem_closedBall.mp hy) i
  constructor
  · intro i
    have wi := coordinate_le_queryL1 w i
    rw [unit] at wi
    have ci : |c i| ≤ 1 / 2 := by
      change |(1 / 2 : ℝ) * w i| ≤ 1 / 2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [wi]
    have triangle := abs_add_le (y i - c i) (c i)
    rw [sub_add_cancel] at triangle
    linarith only [triangle, move i, radHalf, ci]
  · intro j
    let n := v - q j
    have normal : n ∈ momentDualBox m := by
      intro i
      change |v i - q j i| ≤ 1
      exact abs_le.mpr ⟨by linarith only [show 0 ≤ v i from target.1 i, show q j i ≤ 1 from (columns j).2 i],
        by linarith only [show v i ≤ 1 from target.2 i, show 0 ≤ q j i from (columns j).1 i]⟩
    have shiftBound := abs_dotProduct_le_queryL1 n (y - c) move
    have shift := shiftBound.trans ((mul_le_mul_of_nonneg_right (queryL1_le_dim normal) rad).trans_eq scale)
    rw [dotProduct_comm, sub_dotProduct, abs_le] at shift
    have center : 2 * ρ < c ⬝ᵥ n := by
      change 2 * ρ < ((1 / 2 : ℝ) • w) ⬝ᵥ (v - q j)
      rw [smul_dotProduct, smul_eq_mul]
      linarith only [sep j]
    change ρ ≤ y ⬝ᵥ n
    linarith only [shift.1, center, hρ]

/-- In the Euclidean coordinates of the raw moment hull, strict maximum-norm
distance from the recorded hull leaves the same explicit Euclidean radius. -/
theorem exists_euclidean_dual_ball_of_momentHull_distance [Finite J] [Nonempty J]
    (hm : 0 < m) {v : Fin m → ℝ} {q : J → Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (small : ρ ≤ 1) (target : v ∈ Icc (0 : Fin m → ℝ) 1)
    (columns : ∀ j, q j ∈ Icc (0 : Fin m → ℝ) 1)
    (far : 4 * ρ < infDist v (convexHull ℝ (range q))) :
    ∃ c : EuclideanSpace ℝ (Fin m), closedBall c (ρ / (2 * m)) ⊆
      (fun y : EuclideanSpace ℝ (Fin m) => y.ofLp) ⁻¹' momentDualRows v q ρ := by
  have apart : Disjoint (convexHull ℝ (range q)) (closedBall v (4 * ρ)) := by
    apply Set.disjoint_left.mpr
    intro z hz hball
    have bound := infDist_le_dist_of_mem (x := v) hz
    rw [dist_comm v z] at bound
    exact far.not_ge (bound.trans (mem_closedBall.mp hball))
  obtain ⟨c, inside⟩ := exists_closedBall_subset_momentDualRows hm hρ small target columns apart
  refine ⟨WithLp.toLp 2 c, fun y hy => inside ?_⟩
  rw [mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  exact (PiLp.dist_apply_le y (WithLp.toLp 2 c) i).trans (mem_closedBall.mp hy)

/-- A central cut either faces an outside-box center or records a support query. -/
inductive MomentDiscoveryCut (m : ℕ) (J : Type*) where
  | lower (i : Fin m)
  | upper (i : Fin m)
  | query (j : J)

/-- The exact center check for the indicated orientation. -/
def MomentDiscoveryCut.Valid (v : Fin m → ℝ) (q : J → Fin m → ℝ) (ρ : ℝ)
    (center : Fin m → ℝ) : MomentDiscoveryCut m J → Prop
  | .lower i => center i < -1
  | .upper i => 1 < center i
  | .query j => center ⬝ᵥ (v - q j) < ρ

/-- The halfspace actually retained by the central cut through `center`. -/
def MomentDiscoveryCut.halfspace (v : Fin m → ℝ) (q : J → Fin m → ℝ)
    (center : Fin m → ℝ) : MomentDiscoveryCut m J → Set (Fin m → ℝ)
  | .lower i => {y | center i ≤ y i}
  | .upper i => {y | y i ≤ center i}
  | .query j => {y | 0 ≤ (y - center) ⬝ᵥ (v - q j)}

/-- Only a support cut contributes a queried column. -/
def MomentDiscoveryCut.indices : MomentDiscoveryCut m J → Finset J
  | .lower _ => ∅
  | .upper _ => ∅
  | .query j => {j}

/-- The complete set of indices selected by this history. Repeated queries
contribute the same original row if they use the same column index. -/
def momentQueriedIndices {T : ℕ} (step : Fin T → MomentDiscoveryCut m J) : Finset J := by
  classical
  exact Finset.univ.biUnion (fun t => (step t).indices)

theorem mem_momentQueriedIndices {T : ℕ} {step : Fin T → MomentDiscoveryCut m J} {j : J} :
    j ∈ momentQueriedIndices step ↔ ∃ t, step t = .query j := by
  classical
  have member (c : MomentDiscoveryCut m J) : j ∈ c.indices ↔ c = .query j := by
    cases c <;> simp [MomentDiscoveryCut.indices, eq_comm]
  simp [momentQueriedIndices, member]

/-- Every adaptive step preserves the final intersection. The only enclosure
contract is containment of the previous region intersected with that step's
central halfspace. No relationship between future centers and rows is assumed. -/
theorem momentDualRows_subset_last_region {T : ℕ} (step : Fin T → MomentDiscoveryCut m J)
    (v : Fin m → ℝ) (q : J → Fin m → ℝ) (ρ : ℝ) (center : Fin T → Fin m → ℝ)
    (region : ℕ → Set (Fin m → ℝ)) (initial : momentDualBox m ⊆ region 0)
    (valid : ∀ t, (step t).Valid v q ρ (center t))
    (update : ∀ t : Fin T, region t.val ∩ (step t).halfspace v q (center t) ⊆ region (t.val + 1)) :
    momentDualRows v (fun j : momentQueriedIndices step => q j.val) ρ ⊆ region T := by
  intro y hy
  have keep (t : Fin T) : y ∈ (step t).halfspace v q (center t) := by
    have check := valid t
    cases h : step t with
    | lower i =>
      rw [h] at check
      exact check.le.trans (abs_le.mp (hy.1 i)).1
    | upper i =>
      rw [h] at check
      exact (abs_le.mp (hy.1 i)).2.trans check.le
    | query j =>
      rw [h] at check
      change 0 ≤ (y - center t) ⬝ᵥ (v - q j)
      rw [sub_dotProduct]
      exact sub_nonneg.mpr (check.le.trans (hy.2 ⟨j, mem_momentQueriedIndices.mpr ⟨t, h⟩⟩))
  have contains (k : ℕ) (hk : k ≤ T) : y ∈ region k := by
    induction k with
    | zero => exact initial hy.1
    | succ k ih =>
      let t : Fin T := ⟨k, hk⟩
      exact update t ⟨ih (by omega), keep t⟩
  exact contains T le_rfl

/-- A ball-exclusion certificate for any enclosure of the original rows yields
a probability vector on the supplied finite table. The bound is attained. -/
theorem exists_moment_law_of_no_dual_ball [Fintype J] [Nonempty J] (hm : 0 < m)
    {v : Fin m → ℝ} {q : J → Fin m → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (small : ρ ≤ 1)
    (target : v ∈ Icc (0 : Fin m → ℝ) 1) (columns : ∀ j, q j ∈ Icc (0 : Fin m → ℝ) 1)
    {E : Set (Fin m → ℝ)} (encloses : momentDualRows v q ρ ⊆ E)
    (excludes : ∀ c, ¬ closedBall c (ρ / (2 * m)) ⊆ E) :
    ∃ w ∈ stdSimplex ℝ J, dist (∑ j, w j • q j) v ≤ 4 * ρ := by
  classical
  have meets : ¬ Disjoint (convexHull ℝ (range q)) (closedBall v (4 * ρ)) := by
    intro apart
    obtain ⟨c, hc⟩ := exists_closedBall_subset_momentDualRows hm hρ small target columns apart
    exact excludes c (hc.trans encloses)
  obtain ⟨z, hz, near⟩ := Set.not_disjoint_iff.mp meets
  let L := Fintype.linearCombination ℝ q
  have image : L '' range (fun j : J => Pi.single j (1 : ℝ)) = range q := by
    rw [← range_comp]
    simp [L, Function.comp_def, Fintype.linearCombination_apply_single]
  rw [← image, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, mem_closedBall.mp near⟩

/-- Uniform rounding of columns transfers to every probability law with the
same error, independently of the number of queries. -/
theorem dist_moment_law_le_of_columns [Fintype J] {w : J → ℝ} (hw : w ∈ stdSimplex ℝ J)
    (p q : J → Fin m → ℝ) {η : ℝ} (rounded : ∀ j, dist (p j) (q j) ≤ η) :
    dist (∑ j, w j • p j) (∑ j, w j • q j) ≤ η := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ j, ‖w j • (p j - q j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, w j * η := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 j)]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using rounded j) (hw.1 j)
    _ = η := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- A final volume bound produces weights indexed only by the actual support
queries of this run. Evaluating the same law on its true columns costs at most
the certified uniform column error. The volume uses the product Lebesgue
measure and the explicitly inscribed maximum-norm ball. -/
theorem exists_queried_moment_law_of_volume {T : ℕ} (step : Fin T → MomentDiscoveryCut m J)
    (hm : 0 < m) {v : Fin m → ℝ} {p q : J → Fin m → ℝ} {ρ η : ℝ}
    (hρ : 0 < ρ) (small : ρ ≤ 1) (nonempty : (momentQueriedIndices step).Nonempty)
    (target : v ∈ Icc (0 : Fin m → ℝ) 1)
    (columns : ∀ j ∈ momentQueriedIndices step, q j ∈ Icc (0 : Fin m → ℝ) 1)
    (rounded : ∀ j ∈ momentQueriedIndices step, dist (p j) (q j) ≤ η)
    (center : Fin T → Fin m → ℝ) (region : ℕ → Set (Fin m → ℝ))
    (initial : momentDualBox m ⊆ region 0) (valid : ∀ t, (step t).Valid v q ρ (center t))
    (update : ∀ t : Fin T, region t.val ∩ (step t).halfspace v q (center t) ⊆ region (t.val + 1))
    (volumeBound : volume (region T) < ENNReal.ofReal ((2 * (ρ / (2 * m))) ^ m)) :
    ∃ w ∈ stdSimplex ℝ (momentQueriedIndices step),
      dist (∑ j : momentQueriedIndices step, w j • q j.val) v ≤ 4 * ρ ∧
      dist (∑ j : momentQueriedIndices step, w j • p j.val) v ≤ 4 * ρ + η := by
  classical
  letI : Nonempty (momentQueriedIndices step) := nonempty.to_subtype
  have encloses := momentDualRows_subset_last_region step v q ρ center region initial valid update
  have excludes (c : Fin m → ℝ) : ¬ closedBall c (ρ / (2 * m)) ⊆ region T := by
    intro h
    have mono := measure_mono (μ := volume) h
    rw [Real.volume_pi_closedBall c (by positivity), Fintype.card_fin] at mono
    exact volumeBound.not_ge mono
  obtain ⟨w, hw, near⟩ := exists_moment_law_of_no_dual_ball hm hρ small target
    (fun j : momentQueriedIndices step => columns j.val j.property) encloses excludes
  refine ⟨w, hw, near, ?_⟩
  have transfer := dist_moment_law_le_of_columns hw (fun j => p j.val) (fun j => q j.val)
    (fun j => rounded j.val j.property)
  exact (dist_triangle _ _ _).trans ((add_le_add transfer near).trans_eq (add_comm _ _))

/-- For a finite law on unit-cube columns, any positive common denominator
`M` suffices to round the masses with maximum-norm error at most `card J / M`.
Floor each scaled mass and give all remaining units to one index. -/
theorem exists_grid_mass_of_moment_law [Fintype J] [Nonempty J] {w : J → ℝ}
    (hw : w ∈ stdSimplex ℝ J) (q : J → Fin m → ℝ)
    (columns : ∀ j, q j ∈ Icc (0 : Fin m → ℝ) 1) {M : ℕ} (hM : 0 < M) :
    ∃ k : J → ℕ, (∑ j, k j) = M ∧
      (fun j => (k j : ℚ) / (M : ℚ)) ∈ stdSimplex ℚ J ∧
      dist (∑ j, ((k j : ℝ) / M) • q j) (∑ j, w j • q j) ≤ (Fintype.card J : ℝ) / M := by
  classical
  let j₀ : J := Classical.ofNonempty
  have pos : (0 : ℝ) < M := by exact_mod_cast hM
  let a (j : J) := ⌊(M : ℝ) * w j⌋₊
  have floorLe (j : J) : (a j : ℝ) ≤ M * w j := Nat.floor_le (mul_nonneg pos.le (hw.1 j))
  have sumLe : ∑ j, a j ≤ M := by
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => floorLe j)
    rw [← Finset.mul_sum, hw.2, mul_one] at bound
    exact_mod_cast bound
  let rest := M - ∑ j, a j
  let k (j : J) := a j + if j = j₀ then rest else 0
  have mass : ∑ j, k j = M := by
    simp [k, rest, Finset.sum_add_distrib, Nat.add_sub_of_le sumLe]
  refine ⟨k, mass, ⟨fun j => by positivity, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, mass, div_self (by exact_mod_cast hM.ne')]
  let e (j : J) := w j - (a j : ℝ) / M
  let r := (rest : ℝ) / M
  have lower (j : J) : 0 ≤ e j := by
    change 0 ≤ w j - (a j : ℝ) / M
    exact sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa [mul_comm] using floorLe j))
  have upper (j : J) : e j ≤ 1 / M := by
    have bound : (M : ℝ) * w j < (a j : ℝ) + 1 := Nat.lt_floor_add_one _
    change w j - (a j : ℝ) / M ≤ 1 / M
    apply (le_div_iff₀ pos).mpr
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith only [bound, mul_comm (M : ℝ) (w j)]
  have total : ∑ j, e j = r := by
    simp only [e, Finset.sum_sub_distrib, hw.2, ← Finset.sum_div, r, rest, Nat.cast_sub sumLe,
      Nat.cast_sum, sub_div, div_self pos.ne']
  have loss : (∑ j, e j) ≤ (Fintype.card J : ℝ) / M := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => upper j)
  have coefficient (j : J) : (k j : ℝ) / M = (a j : ℝ) / M + if j = j₀ then r else 0 := by
    by_cases h : j = j₀ <;> simp [k, h, r, add_div]
  have roundedMean : (∑ j, ((k j : ℝ) / M) • q j) = (∑ j, ((a j : ℝ) / M) • q j) + r • q j₀ := by
    simp_rw [coefficient, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    simp
  have difference : (∑ j, ((k j : ℝ) / M) • q j) - (∑ j, w j • q j) =
      ∑ j, e j • (q j₀ - q j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, total, roundedMean]
    simp only [e, sub_smul, Finset.sum_sub_distrib]
    abel
  have diameter (j : J) : ‖q j₀ - q j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖q j₀ i - q j i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith only [show 0 ≤ q j₀ i from (columns j₀).1 i, show q j i ≤ 1 from (columns j).2 i]
    · linarith only [show q j₀ i ≤ 1 from (columns j₀).2 i, show 0 ≤ q j i from (columns j).1 i]
  rw [dist_eq_norm, difference]
  calc
    _ ≤ ∑ j, ‖e j • (q j₀ - q j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, e j := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lower j)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (diameter j) (lower j)
    _ ≤ _ := loss

/-- A sparse law carried by the given table, with strictly positive integer
numerators and the announced common denominator. The residual evaluates the
specified columns themselves. -/
def HasSparseGridMomentLaw (p : J → Fin m → ℝ) (v : Fin m → ℝ) (M : ℕ) (tol : ℝ) : Prop :=
  ∃ (n : ℕ) (j : Fin n → J) (a : Fin n → ℕ), 0 < n ∧ n ≤ m + 1 ∧
    (∀ k, 0 < a k) ∧ (∑ k, a k) = M ∧
    (fun k => (a k : ℚ) / (M : ℚ)) ∈ stdSimplex ℚ (Fin n) ∧
    dist (∑ k, ((a k : ℝ) / M) • p (j k)) v ≤ tol

private theorem sum_positive_grid {K A : Type*} [Fintype K] [AddCommMonoid A]
    (a : K → ℕ) (f : K → A) (zero : ∀ k, a k = 0 → f k = 0) :
    (∑ k : {k // 0 < a k}, f k.val) = ∑ k, f k := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro k hk
  exact zero k (Nat.eq_zero_of_not_pos fun hp => hk ⟨⟨k, hp⟩, rfl⟩)

/-- Carathéodory reduction precedes mass rounding. Thus its error budget uses
at most `m+1` original masses even if the queried table was much larger.
Deleting zero numerators preserves the exact sum and the evaluated mean. -/
theorem exists_sparse_grid_moment_law_of_hull {p q : J → Fin m → ℝ} {z v : Fin m → ℝ}
    {δ η : ℝ} (columns : ∀ j, q j ∈ Icc (0 : Fin m → ℝ) 1)
    (rounded : ∀ j, dist (p j) (q j) ≤ η) (hz : z ∈ convexHull ℝ (range q))
    (near : dist z v ≤ δ) {M : ℕ} (hM : 0 < M) :
    HasSparseGridMomentLaw p v M (δ + ((m : ℝ) + 1) / M + η) := by
  classical
  obtain ⟨K, inst, point, w, supported, independent, positive, total, mean⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  letI : Nonempty K := by
    by_contra missing
    haveI := not_nonempty_iff.mp missing
    simp at total
  choose index matched using fun k => supported (mem_range_self k)
  have card : Fintype.card K ≤ m + 1 := by
    simpa only [Module.finrank_fin_fun] using independent.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let Q (k : K) := q (index k)
  let P (k : K) := p (index k)
  obtain ⟨a, mass, _, cost⟩ := exists_grid_mass_of_moment_law
    (show w ∈ stdSimplex ℝ K from ⟨fun k => (positive k).le, total⟩) Q
    (fun k => columns (index k)) hM
  let u (k : K) : ℝ := (a k : ℝ) / M
  have prob : u ∈ stdSimplex ℝ K := by
    refine ⟨fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    change ∑ k, (a k : ℝ) / M = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, mass, div_self (by exact_mod_cast hM.ne')]
  have transfer := dist_moment_law_le_of_columns prob P Q (fun k => rounded (index k))
  have fit : dist (∑ k, u k • Q k) z ≤ (Fintype.card K : ℝ) / M := by
    rw [← mean]
    simpa only [u, Q, matched] using cost
  have budget : (Fintype.card K : ℝ) / M ≤ ((m : ℝ) + 1) / M :=
    div_le_div_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)
  have trueFit : dist (∑ k, u k • P k) v ≤ δ + ((m : ℝ) + 1) / M + η := by
    linarith only [dist_triangle (∑ k, u k • P k) (∑ k, u k • Q k) v,
      dist_triangle (∑ k, u k • Q k) z v, transfer, fit, near, budget]
  let live := {k : K // 0 < a k}
  have positiveMass : ∃ k, 0 < a k := by
    by_contra! no
    have vanishes (k : K) : a k = 0 := Nat.eq_zero_of_le_zero (no k)
    simp [vanishes] at mass
    exact hM.ne mass
  let e := (Fintype.equivFin live).symm
  have sumMass : ∑ i, a (e i).val = M := (e.sum_comp fun k : live => a k.val).trans
    ((sum_positive_grid a a (fun _ h => h)).trans mass)
  refine ⟨Fintype.card live, fun i => index (e i).val, fun i => a (e i).val,
    Fintype.card_pos_iff.mpr (nonempty_subtype.mpr positiveMass),
    (Fintype.card_subtype_le _).trans card, fun i => (e i).property, sumMass,
    ⟨fun k => by positivity, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, sumMass, div_self (by exact_mod_cast hM.ne')]
  · change dist (∑ i, (fun k : live => u k.val • P k.val) (e i)) v ≤ _
    rw [e.sum_comp (fun k : live => u k.val • P k.val), sum_positive_grid a (fun k => u k • P k) (fun k zero => by simp [u, zero])]
    exact trueFit

/-- An already fitted single column gives an immediate rational law at any
positive denominator. This also covers a query whose rounded column equals
the target once its true column has been replayed. -/
theorem sparse_grid_moment_law_of_singleton (p : J → Fin m → ℝ) (j : J) {v : Fin m → ℝ}
    {η : ℝ} (fit : dist (p j) v ≤ η) {M : ℕ} (hM : 0 < M) : HasSparseGridMomentLaw p v M η := by
  refine ⟨1, fun _ => j, fun _ => M, by decide, by omega, fun _ => hM, by simp,
    ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · simp [div_self (show (M : ℚ) ≠ 0 by exact_mod_cast hM.ne')]
  · simpa [div_self (show (M : ℝ) ≠ 0 by exact_mod_cast hM.ne')] using fit


/-- A query cut supplies approximate support over the whole given family,
using the normalized center. Outside the box only the corresponding sign
check is required. -/
def MomentDiscoveryCut.OracleAt (φ : Ω → Fin m → ℝ) (node : J → Ω) (σ : ℝ)
    (center : Fin m → ℝ) : MomentDiscoveryCut m J → Prop
  | .lower i => center i < -1
  | .upper i => 1 < center i
  | .query j => center ∈ momentDualBox m ∧ (center ≠ 0 → ∀ x,
      momentQueryDirection center ⬝ᵥ φ x ≤ momentQueryDirection center ⬝ᵥ φ (node j) + σ)

theorem MomentDiscoveryCut.valid_of_oracle {φ : Ω → Fin m → ℝ} {node : J → Ω}
    {σ η ρ : ℝ} {center v : Fin m → ℝ} {q : J → Fin m → ℝ} (step : MomentDiscoveryCut m J)
    (member : v ∈ convexHull ℝ (range φ)) (errors : 0 ≤ σ + η)
    (budget : (m : ℝ) * (σ + η) < ρ) (oracle : step.OracleAt φ node σ center)
    (rounded : ∀ j, step = .query j → dist (φ (node j)) (q j) ≤ η) :
    step.Valid v q ρ center := by
  cases step with
  | lower i => exact oracle
  | upper i => exact oracle
  | query j =>
    apply (momentQuery_central_cut (node j) member oracle.1 errors budget oracle.2 ?_).1
    intro i
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans (rounded j rfl)

/-- A certified search transcript gives a common-denominator law on at most
`m+1` actual queried nodes. The input to the geometry is an enclosure update
and a final volume bound. Floors of real masses and Carathéodory reduction in
this proof give existence; a search procedure has to supply the transcript
and find the masses to realize a time bound. -/
theorem exists_sparse_queried_grid_law_of_support {T : ℕ} (step : Fin T → MomentDiscoveryCut m J)
    (hm : 0 < m) (φ : Ω → Fin m → ℝ) (node : J → Ω) {v : Fin m → ℝ} (q : J → Fin m → ℝ)
    {ρ σ η : ℝ} (hρ : 0 < ρ) (small : ρ ≤ 1) (errors : 0 ≤ σ + η)
    (budget : (m : ℝ) * (σ + η) < ρ) (nonempty : (momentQueriedIndices step).Nonempty)
    (member : v ∈ convexHull ℝ (range φ)) (target : v ∈ Icc (0 : Fin m → ℝ) 1)
    (columns : ∀ j ∈ momentQueriedIndices step, q j ∈ Icc (0 : Fin m → ℝ) 1)
    (rounded : ∀ j ∈ momentQueriedIndices step, dist (φ (node j)) (q j) ≤ η)
    (center : Fin T → Fin m → ℝ) (region : ℕ → Set (Fin m → ℝ))
    (initial : momentDualBox m ⊆ region 0) (oracle : ∀ t, (step t).OracleAt φ node σ (center t))
    (update : ∀ t : Fin T, region t.val ∩ (step t).halfspace v q (center t) ⊆ region (t.val + 1))
    (volumeBound : volume (region T) < ENNReal.ofReal ((2 * (ρ / (2 * m))) ^ m))
    {M : ℕ} (hM : 0 < M) : HasSparseGridMomentLaw
      (fun j : momentQueriedIndices step => φ (node j.val)) v M (4 * ρ + ((m : ℝ) + 1) / M + η) := by
  have valid (t : Fin T) := (step t).valid_of_oracle member errors budget (oracle t)
    (fun j h => rounded j (mem_momentQueriedIndices.mpr ⟨t, h⟩))
  obtain ⟨w, hw, near, _⟩ := exists_queried_moment_law_of_volume step hm hρ small nonempty
    target columns rounded center region initial valid update volumeBound
  let Q (j : momentQueriedIndices step) := q j.val
  exact exists_sparse_grid_moment_law_of_hull (fun j => columns j.val j.property)
    (fun j => rounded j.val j.property)
    (mem_convexHull_of_exists_fintype w Q hw.1 hw.2 (fun j => ⟨j, rfl⟩) rfl) near hM

/-- The Euclidean power-moment hull used by the raw-radius theorem maps to
the coordinate hull used by support queries, with the identical cutoff. -/
theorem ofLp_mem_moment_query_hull {b : ℝ} (degree : Fin m → ℕ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ eulerPowerMomentHull b degree) :
    v.ofLp ∈ convexHull ℝ (range fun x : Icc b 1 => fun i => (x : ℝ) ^ degree i) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  let curve (x : ℝ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x ^ degree i)
  have image : L '' (curve '' Icc b 1) = range (fun x : Icc b 1 => fun i => (x : ℝ) ^ degree i) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x.val, x.property, rfl⟩, rfl⟩
  change L v ∈ _
  rw [← image, ← L.image_convexHull]
  exact mem_image_of_mem L hv

/-- Dropping the queried column at one loses both the exact midpoint law and
containment in the central halfspace generated by that column. -/
theorem discarding_queried_column_can_lose_fit :
    let v : Fin 1 → ℝ := fun _ => 1 / 2
    let q : Bool → Fin 1 → ℝ := fun j _ => if j then 1 else 0
    v ∈ convexHull ℝ (range q) ∧
      Disjoint (convexHull ℝ {q false}) (closedBall v (1 / 4)) ∧
      ¬ momentDualRows v (fun _ : Unit => q false) (1 / 16) ⊆
        (MomentDiscoveryCut.query true).halfspace v q 0 := by
  dsimp only
  constructor
  · refine mem_convexHull_of_exists_fintype (R := ℝ) (E := Fin 1 → ℝ) (fun _ : Bool => (1 / 2 : ℝ))
      (fun (j : Bool) (_ : Fin 1) => if j then (1 : ℝ) else 0) (fun _ => by norm_num)
      (by norm_num [Fintype.sum_bool]) (fun j => ⟨j, rfl⟩) ?_
    ext i
    norm_num [Fintype.sum_bool]
  constructor
  · rw [convexHull_singleton, Set.disjoint_singleton_left]
    intro h
    have bad := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp (mem_closedBall.mp h) 0
    norm_num [Real.dist_eq] at bad
  · intro subset
    have inside : (1 : Fin 1 → ℝ) ∈
        momentDualRows (fun _ => 1 / 2) (fun _ : Unit => fun _ => 0) (1 / 16) := by
      constructor
      · intro i
        norm_num
      · intro j
        norm_num [dotProduct, Fin.sum_univ_one]
    have cut := subset inside
    norm_num [MomentDiscoveryCut.halfspace, dotProduct, Fin.sum_univ_one] at cut

/-- info: 'Max.LossRelative.momentQuery_central_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms momentQuery_central_cut

/-- info: 'Max.LossRelative.exists_momentQuery_separator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_momentQuery_separator

/-- info: 'Max.LossRelative.exists_closedBall_subset_momentDualRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_closedBall_subset_momentDualRows

/-- info: 'Max.LossRelative.momentDualRows_subset_last_region' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms momentDualRows_subset_last_region

/-- info: 'Max.LossRelative.exists_queried_moment_law_of_volume' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_queried_moment_law_of_volume

/-- info: 'Max.LossRelative.discarding_queried_column_can_lose_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discarding_queried_column_can_lose_fit

/-- info: 'Max.LossRelative.exists_grid_mass_of_moment_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_grid_mass_of_moment_law

/-- info: 'Max.LossRelative.exists_sparse_grid_moment_law_of_hull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sparse_grid_moment_law_of_hull

/-- info: 'Max.LossRelative.exists_sparse_queried_grid_law_of_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sparse_queried_grid_law_of_support

/-- info: 'Max.LossRelative.exists_euclidean_dual_ball_of_momentHull_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_euclidean_dual_ball_of_momentHull_distance

end

end Max.LossRelative
