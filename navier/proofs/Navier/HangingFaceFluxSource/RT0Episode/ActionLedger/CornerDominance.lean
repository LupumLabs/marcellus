import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ActiveControls
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Global optimality of a stopped-coordinate corner route

The metric is `G(x) = Σᵢ Sᵢ / mᵢ(x)` from the lane's cells. The first slab runs to the first
hit of `x₁ = 1` at `τ`, at a free contact `(1, z)`. Affine supports of the jointly convex
action at the bottom and right reference arcs integrate to a lower price for every
competitor. The reference clocks are hypotheses with constant metric speed; no existence
theory for an optimal clock is used.
-/

open MeasureTheory Set
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance

open PotentialLower (Coord rate AC Cell Potential Verified action dot)

noncomputable section

/-! ## Cell forms and the metric entries -/

/-- `S₁₁`, `S₁₂`, `S₂₂` and the mass slopes of one cell. -/
def s11 (K : Cell) : ℝ := K.quadratic (1, 0)

def s22 (K : Cell) : ℝ := K.quadratic (0, 1)

def s12 (K : Cell) : ℝ := Cell.twiceGram K.square (K.faces (1, 0)) (K.faces (0, 1)) / 2

def slope1 (K : Cell) : ℝ := K.mass (1, 0) - K.mass (0, 0)

def slope2 (K : Cell) : ℝ := K.mass (0, 1) - K.mass (0, 0)

theorem quadratic_expand (K : Cell) (v : Coord) :
    K.quadratic v = s11 K * v.1 ^ 2 + 2 * s12 K * v.1 * v.2 + s22 K * v.2 ^ 2 := by
  simp only [s11, s12, s22, Cell.quadratic, PhaseLift.cellQuadratic, Cell.twiceGram, Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

theorem tangent_first (K : Cell) (c : ℝ) (v : Coord) :
    dot (K.tangent (c, 0)) v = 2 * c * (s11 K * v.1 + s12 K * v.2) := by
  rw [Cell.tangent_dot]
  simp only [s11, s12, Cell.quadratic, PhaseLift.cellQuadratic, Cell.twiceGram, Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

theorem tangent_second (K : Cell) (c : ℝ) (v : Coord) :
    dot (K.tangent (0, c)) v = 2 * c * (s12 K * v.1 + s22 K * v.2) := by
  rw [Cell.tangent_dot]
  simp only [s22, s12, Cell.quadratic, PhaseLift.cellQuadratic, Cell.twiceGram, Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

theorem mass_expand (K : Cell) (x : Coord) :
    K.mass x = K.mass (0, 0) + slope1 K * x.1 + slope2 K * x.2 := by
  simp only [slope1, slope2, Cell.mass, Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
  ring

variable {ι : Type*} [Fintype ι]

def g11 (cells : ι → Cell) (x : Coord) : ℝ := ∑ i, s11 (cells i) / (cells i).mass x

def g12 (cells : ι → Cell) (x : Coord) : ℝ := ∑ i, s12 (cells i) / (cells i).mass x

def g22 (cells : ι → Cell) (x : Coord) : ℝ := ∑ i, s22 (cells i) / (cells i).mass x

/-- The action density is `vᵀ G(x) v`. -/
theorem action_expand (cells : ι → Cell) (x v : Coord) :
    action cells x v = g11 cells x * v.1 ^ 2 + 2 * g12 cells x * v.1 * v.2 +
      g22 cells x * v.2 ^ 2 := by
  simp only [action, g11, g12, g22, quadratic_expand, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `a(s) = G₁₁(s, 0)` on the bottom face. -/
def bottom (cells : ι → Cell) (s : ℝ) : ℝ := g11 cells (s, 0)

/-- `a'(s)`, the derivative of the rational extension along the bottom face. -/
def bottomSlope (cells : ι → Cell) (s : ℝ) : ℝ :=
  -∑ i, s11 (cells i) * slope1 (cells i) / (cells i).mass (s, 0) ^ 2

/-- `∂₂G₁₁(s, 0)`. -/
def bottomNormal (cells : ι → Cell) (s : ℝ) : ℝ :=
  -∑ i, s11 (cells i) * slope2 (cells i) / (cells i).mass (s, 0) ^ 2

/-- `b(v) = G₂₂(1, v)` on the right face. -/
def right (cells : ι → Cell) (v : ℝ) : ℝ := g22 cells (1, v)

def rightSlope (cells : ι → Cell) (v : ℝ) : ℝ :=
  -∑ i, s22 (cells i) * slope2 (cells i) / (cells i).mass (1, v) ^ 2

private theorem reciprocal_hasDerivAt (c m₀ k y : ℝ) (h : m₀ + k * y ≠ 0) :
    HasDerivAt (fun u => c / (m₀ + k * u)) (-(c * k) / (m₀ + k * y) ^ 2) y := by
  have d := (hasDerivAt_const y c).div (((hasDerivAt_id' y).const_mul k).const_add m₀) h
  exact d.congr_deriv (by ring)

theorem bottom_hasDerivAt (cells : ι → Cell) {s : ℝ} (wet : ∀ i, (cells i).mass (s, 0) ≠ 0) :
    HasDerivAt (bottom cells) (bottomSlope cells s) s := by
  have e : bottom cells = fun u => ∑ i, s11 (cells i) /
      ((cells i).mass (0, 0) + slope1 (cells i) * u) := by
    funext u
    simp only [bottom, g11]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mass_expand (cells i) (u, 0)]
    simp
  rw [e, bottomSlope, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hm : (cells i).mass (0, 0) + slope1 (cells i) * s ≠ 0 := by
    have h := wet i
    rw [mass_expand (cells i) (s, 0)] at h
    simpa using h
  have mass : (cells i).mass (s, 0) = (cells i).mass (0, 0) + slope1 (cells i) * s := by
    rw [mass_expand (cells i) (s, 0)]
    simp
  rw [mass]
  exact (reciprocal_hasDerivAt _ _ _ s hm).congr_deriv (by ring)

theorem bottomNormal_hasDerivAt (cells : ι → Cell) {s : ℝ}
    (wet : ∀ i, (cells i).mass (s, 0) ≠ 0) :
    HasDerivAt (fun y => g11 cells (s, y)) (bottomNormal cells s) 0 := by
  have e : (fun y => g11 cells (s, y)) = fun y => ∑ i, s11 (cells i) /
      (((cells i).mass (0, 0) + slope1 (cells i) * s) + slope2 (cells i) * y) := by
    funext y
    simp only [g11]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mass_expand (cells i) (s, y)]
  rw [e, bottomNormal, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have mass : (cells i).mass (s, 0) =
      (cells i).mass (0, 0) + slope1 (cells i) * s + slope2 (cells i) * 0 := by
    rw [mass_expand (cells i) (s, 0)]
  have hm := wet i
  rw [mass] at hm ⊢
  exact (reciprocal_hasDerivAt _ _ _ 0 hm).congr_deriv (by ring)

theorem right_hasDerivAt (cells : ι → Cell) {v : ℝ} (wet : ∀ i, (cells i).mass (1, v) ≠ 0) :
    HasDerivAt (right cells) (rightSlope cells v) v := by
  have e : right cells = fun u => ∑ i, s22 (cells i) /
      (((cells i).mass (0, 0) + slope1 (cells i)) + slope2 (cells i) * u) := by
    funext u
    simp only [right, g22]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mass_expand (cells i) (1, u)]
    simp
  rw [e, rightSlope, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have mass : (cells i).mass (1, v) =
      (cells i).mass (0, 0) + slope1 (cells i) + slope2 (cells i) * v := by
    rw [mass_expand (cells i) (1, v)]
    simp
  have hm := wet i
  rw [mass] at hm ⊢
  exact (reciprocal_hasDerivAt _ _ _ v hm).congr_deriv (by ring)

/-! ## Reference clocks -/

theorem lipschitz_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
  intro t ht
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC t ht).trans (le_max_left _ _)

theorem ac_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := lipschitz_of_hasDerivAt hd hc
  rw [← uIcc_of_le hab] at hK
  exact hK.absolutelyContinuousOnInterval

/-- A reference clock on `[a, b]` for the scalar metric `g`: it runs from `0` to `1` with
continuous positive speed and constant metric speed `g(pos) speed² = energy`. -/
structure MetricClock (g : ℝ → ℝ) (a b : ℝ) (pos speed : ℝ → ℝ) (energy : ℝ) : Prop where
  start : pos a = 0
  finish : pos b = 1
  deriv : ∀ t ∈ Icc a b, HasDerivAt pos (speed t) t
  speed_cont : ContinuousOn speed (Icc a b)
  speed_pos : ∀ t ∈ Icc a b, 0 < speed t
  metric : ∀ t ∈ Icc a b, g (pos t) * speed t ^ 2 = energy

namespace MetricClock

variable {g : ℝ → ℝ} {a b : ℝ} {pos speed : ℝ → ℝ} {energy : ℝ}

theorem continuousOn (C : MetricClock g a b pos speed energy) : ContinuousOn pos (Icc a b) :=
  fun t ht => (C.deriv t ht).continuousAt.continuousWithinAt

theorem strictMonoOn (C : MetricClock g a b pos speed energy) : StrictMonoOn pos (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) C.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(C.deriv t (Ioo_subset_Icc_self ht)).deriv]
  exact C.speed_pos t (Ioo_subset_Icc_self ht)

theorem range (C : MetricClock g a b pos speed energy) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    pos t ∈ Icc (0 : ℝ) 1 := by
  have h₁ := C.strictMonoOn.monotoneOn ⟨le_rfl, hab⟩ ht ht.1
  have h₂ := C.strictMonoOn.monotoneOn ht ⟨hab, le_rfl⟩ ht.2
  rw [C.start] at h₁
  rw [C.finish] at h₂
  exact ⟨h₁, h₂⟩

theorem lt_one (C : MetricClock g a b pos speed energy) {t : ℝ} (ht : t ∈ Ico a b) :
    pos t < 1 := by
  have h := C.strictMonoOn ⟨ht.1, ht.2.le⟩ ⟨ht.1.trans ht.2.le, le_rfl⟩ ht.2
  rwa [C.finish] at h

theorem energy_pos (C : MetricClock g a b pos speed energy) (hab : a ≤ b)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) : 0 < energy := by
  rw [← C.metric a ⟨le_rfl, hab⟩]
  exact mul_pos (hg _ (C.range hab ⟨le_rfl, hab⟩)) (pow_pos (C.speed_pos a ⟨le_rfl, hab⟩) 2)

theorem momentum_eq (C : MetricClock g a b pos speed energy) (hab : a ≤ b)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) {t : ℝ} (ht : t ∈ Icc a b) :
    2 * Real.sqrt (energy * g (pos t)) = 2 * g (pos t) * speed t := by
  have e : energy * g (pos t) = (g (pos t) * speed t) ^ 2 := by
    rw [← C.metric t ht]
    ring
  rw [e, Real.sqrt_sq (mul_pos (hg _ (C.range hab ht)) (C.speed_pos t ht)).le]
  ring

/-- Euler identity of the scalar problem: the momentum `2 √(E g(pos)) = 2 g(pos) speed` has
derivative `g'(pos) speed²`. -/
theorem momentum_hasDerivAt (C : MetricClock g a b pos speed energy) (hab : a ≤ b)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) {g' : ℝ → ℝ}
    (hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun t => 2 * Real.sqrt (energy * g (pos t))) (g' (pos t) * speed t ^ 2) t := by
  have hr := C.range hab ht
  have inner : HasDerivAt (fun t => energy * g (pos t)) (energy * (g' (pos t) * speed t)) t :=
    ((hg' _ hr).comp t (C.deriv t ht)).const_mul energy
  have hpos : 0 < energy * g (pos t) := mul_pos (C.energy_pos hab hg) (hg _ hr)
  refine ((inner.sqrt hpos.ne').const_mul 2).congr_deriv ?_
  have hs : Real.sqrt (energy * g (pos t)) = g (pos t) * speed t := by
    have := C.momentum_eq hab hg ht
    linarith
  have g0 := (hg _ hr).ne'
  have s0 := (C.speed_pos t ht).ne'
  rw [hs, ← C.metric t ht]
  field_simp

/-- Mean value theorem: the energy is the metric at some point over the squared duration. -/
theorem energy_eq_at (C : MetricClock g a b pos speed energy) (hab : a < b) :
    ∃ ξ ∈ Ioo a b, energy = g (pos ξ) / (b - a) ^ 2 := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope pos speed hab C.continuousOn
    (fun t ht => C.deriv t (Ioo_subset_Icc_self ht))
  rw [C.start, C.finish] at h
  refine ⟨ξ, hξ, ?_⟩
  rw [← C.metric ξ (Ioo_subset_Icc_self hξ), h]
  have : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp
  ring

theorem le_energy (C : MetricClock g a b pos speed energy) (hab : a < b) {lo : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, lo ≤ g s) : lo / (b - a) ^ 2 ≤ energy := by
  obtain ⟨ξ, hξ, e⟩ := C.energy_eq_at hab
  rw [e]
  exact div_le_div_of_nonneg_right (h _ (C.range hab.le (Ioo_subset_Icc_self hξ)))
    (sq_nonneg _)

theorem energy_le (C : MetricClock g a b pos speed energy) (hab : a < b) {hi : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ hi) : energy ≤ hi / (b - a) ^ 2 := by
  obtain ⟨ξ, hξ, e⟩ := C.energy_eq_at hab
  rw [e]
  exact div_le_div_of_nonneg_right (h _ (C.range hab.le (Ioo_subset_Icc_self hξ)))
    (sq_nonneg _)

/-- The speed floor `√(lo/hi)/(b - a)`. -/
theorem speed_floor (C : MetricClock g a b pos speed energy) (hab : a < b) {lo hi : ℝ}
    (hlo : 0 < lo) (hbounds : ∀ s ∈ Icc (0 : ℝ) 1, lo ≤ g s ∧ g s ≤ hi) {t : ℝ}
    (ht : t ∈ Icc a b) : Real.sqrt (lo / hi) / (b - a) ≤ speed t := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hr := C.range hab.le ht
  have gpos : 0 < g (pos t) := hlo.trans_le (hbounds _ hr).1
  have hhi : 0 < hi := gpos.trans_le (hbounds _ hr).2
  have hE := C.le_energy hab fun s hs => (hbounds s hs).1
  have key : lo / hi / (b - a) ^ 2 ≤ speed t ^ 2 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have e := C.metric t ht
    rw [div_le_iff₀ (by positivity)] at hE
    nlinarith [(hbounds _ hr).2, sq_nonneg (speed t), sq_nonneg (b - a),
      mul_le_mul_of_nonneg_left (hbounds _ hr).2 (mul_nonneg (sq_nonneg (speed t))
        (sq_nonneg (b - a)))]
  calc Real.sqrt (lo / hi) / (b - a) = Real.sqrt (lo / hi / (b - a) ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd.le]
    _ ≤ Real.sqrt (speed t ^ 2) := Real.sqrt_le_sqrt key
    _ = speed t := Real.sqrt_sq (C.speed_pos t ht).le

/-- Change of variables: `√E (b - a) = ∫₀¹ √g`. -/
theorem integral_identity (C : MetricClock g a b pos speed energy) (hab : a < b)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) (hgc : ContinuousOn g (Icc 0 1)) :
    Real.sqrt energy * (b - a) = ∫ s in (0 : ℝ)..1, Real.sqrt (g s) := by
  have cov := intervalIntegral.integral_comp_mul_deriv' (f := pos) (f' := speed)
    (g := fun s => Real.sqrt (g s)) (a := a) (b := b)
    (fun t ht => C.deriv t (by rwa [uIcc_of_le hab.le] at ht))
    (by rw [uIcc_of_le hab.le]; exact C.speed_cont)
    (by
      refine (Real.continuous_sqrt.comp_continuousOn hgc).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact C.range hab.le (by rwa [uIcc_of_le hab.le] at ht))
  rw [C.start, C.finish] at cov
  rw [← cov]
  have pointwise : EqOn (fun t => ((fun s => Real.sqrt (g s)) ∘ pos) t * speed t)
      (fun _ => Real.sqrt energy) (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    simp only [Function.comp]
    rw [← Real.sqrt_sq (C.speed_pos t ht).le, ← Real.sqrt_mul (hg _ (C.range hab.le ht)).le,
      C.metric t ht]
  rw [intervalIntegral.integral_congr pointwise, intervalIntegral.integral_const, smul_eq_mul]
  ring

end MetricClock

/-! ## Continuity of the edge profiles -/

theorem mass_continuous (K : Cell) : Continuous K.mass := by
  unfold Cell.mass Cell.faces Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net
  fun_prop

theorem bottomSlope_continuousOn (cells : ι → Cell)
    (edge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (s, 0)) :
    ContinuousOn (bottomSlope cells) (Icc 0 1) := by
  unfold bottomSlope
  refine (continuousOn_finsetSum _ fun i _ => ?_).neg
  exact continuousOn_const.div ((((mass_continuous (cells i)).comp
    (continuous_id.prodMk continuous_const)).pow 2).continuousOn)
    (fun s hs => pow_ne_zero 2 (edge s hs i).ne')

theorem rightSlope_continuousOn (cells : ι → Cell)
    (edge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (1, s)) :
    ContinuousOn (rightSlope cells) (Icc 0 1) := by
  unfold rightSlope
  refine (continuousOn_finsetSum _ fun i _ => ?_).neg
  exact continuousOn_const.div ((((mass_continuous (cells i)).comp
    (continuous_const.prodMk continuous_id)).pow 2).continuousOn)
    (fun s hs => pow_ne_zero 2 (edge s hs i).ne')

/-! ## The bottom slab -/

/-- `2 √(E a(u))`, the momentum `2 a(u) u'` of the bottom reference. -/
def bottomMomentum (cells : ι → Cell) (u : ℝ → ℝ) (E : ℝ) (t : ℝ) : ℝ :=
  2 * Real.sqrt (E * bottom cells (u t))

/-- The affine support at `((u, 0), (u', 0))`, with the normal coefficient lowered to the
constant `2k`. -/
def bottomPotential (cells : ι → Cell) (u : ℝ → ℝ) (E k : ℝ) : Potential :=
  ⟨fun t => -bottomMomentum cells u E t * u t + E * t, bottomMomentum cells u E, fun _ => 2 * k⟩

def bottomTest (cells : ι → Cell) (u w : ℝ → ℝ) (t : ℝ) (i : ι) : Coord :=
  (w t / (cells i).mass (u t, 0), 0)

/-- The bottom affine support passes the lane's state and rate tests on every state of `D`
and every rate with a nonnegative second coordinate. -/
theorem bottom_verified (cells : ι → Cell) {D : Set Coord} {τ E k : ℝ} {u w : ℝ → ℝ}
    (hτ : 0 < τ) (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x) (lower : ∀ x ∈ D, 0 ≤ x.2)
    (edge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (s, 0))
    (positive : ∀ s ∈ Icc (0 : ℝ) 1, 0 < bottom cells s)
    (normal : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal cells s)
    (clock : MetricClock (bottom cells) 0 τ u w E)
    (cross : ∀ t ∈ Icc 0 τ, k ≤ w t * g12 cells (u t, 0)) :
    Verified cells D {v | 0 ≤ v.2} (bottomPotential cells u E k) (bottomTest cells u w) 0 τ := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := bottom_hasDerivAt cells (fun i => (edge s hs i).ne')
  have mom (t : ℝ) (ht : t ∈ Icc 0 τ) := clock.momentum_hasDerivAt hτ.le positive hd ht
  have momCont : ContinuousOn (bottomMomentum cells u E) (Icc 0 τ) :=
    fun t ht => (mom t ht).continuousAt.continuousWithinAt
  have slopeCont : ContinuousOn (fun t => bottomSlope cells (u t) * w t ^ 2) (Icc 0 τ) :=
    ((bottomSlope_continuousOn cells edge).comp clock.continuousOn
      (fun t ht => clock.range hτ.le ht)).mul (clock.speed_cont.pow 2)
  have off (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivAt (bottomPotential cells u E k).offset
      (-(bottomSlope cells (u t) * w t ^ 2) * u t - bottomMomentum cells u E t * w t + E) t := by
    have h := (((mom t ht).neg.mul (clock.deriv t ht)).add ((hasDerivAt_id' t).const_mul E))
    refine h.congr_deriv ?_
    simp only [bottomMomentum, Pi.neg_apply]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, wet, ?_, ?_⟩
  · refine ac_of_hasDerivAt hτ.le off ?_
    exact ((slopeCont.neg.mul clock.continuousOn).sub (momCont.mul clock.speed_cont)).add
      continuousOn_const
  · exact ac_of_hasDerivAt hτ.le mom slopeCont
  · exact (LipschitzWith.const (2 * k)).lipschitzOnWith.absolutelyContinuousOnInterval
  · intro t ht v hv
    have hr := clock.range hτ.le ht
    have hw := (clock.speed_pos t ht).le
    have momEq := clock.momentum_eq hτ.le positive ht
    have sum : ∑ i, dot ((cells i).tangent (bottomTest cells u w t i)) v =
        2 * w t * (bottom cells (u t) * v.1 + g12 cells (u t, 0) * v.2) := by
      simp only [bottomTest, tangent_first, bottom, g11, g12, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [sum]
    change bottomMomentum cells u E t * v.1 + 2 * k * v.2 ≤ _
    rw [bottomMomentum, momEq]
    nlinarith [mul_le_mul_of_nonneg_right (cross t ht) (show (0 : ℝ) ≤ v.2 from hv)]
  · intro t ht x hx
    have hr := clock.range hτ.le ht
    have momEq := clock.momentum_eq hτ.le positive ht
    have metric := clock.metric t ht
    have sum : ∑ i, (cells i).mass x * (cells i).quadratic (bottomTest cells u w t i) =
        w t ^ 2 * bottom cells (u t) - w t ^ 2 * (x.1 - u t) * bottomSlope cells (u t) -
          w t ^ 2 * x.2 * bottomNormal cells (u t) := by
      simp only [bottom, g11, bottomSlope, bottomNormal, Finset.mul_sum, mul_neg, sub_neg_eq_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm := (edge (u t) hr i).ne'
      have shift : (cells i).mass x = (cells i).mass (u t, 0) +
          slope1 (cells i) * (x.1 - u t) + slope2 (cells i) * x.2 := by
        rw [mass_expand (cells i) x, mass_expand (cells i) (u t, 0)]
        ring
      rw [shift, quadratic_expand]
      simp only [bottomTest]
      field_simp
      ring
    have dfirst : deriv (bottomPotential cells u E k).first t =
        bottomSlope cells (u t) * w t ^ 2 := (mom t ht).deriv
    have dsecond : deriv (bottomPotential cells u E k).second t = 0 := deriv_const t (2 * k)
    simp only [Potential.timePart, dot]
    rw [(off t ht).deriv, dfirst, dsecond, sum]
    simp only [bottomMomentum] at momEq ⊢
    rw [momEq, ← metric]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (w t)) (lower x hx)) (normal _ hr)]

/-! ## The right slab -/

/-- `2 √(E b(V))`, the momentum `2 b(V) V'` of the right reference. -/
def rightMomentum (cells : ι → Cell) (V : ℝ → ℝ) (E : ℝ) (t : ℝ) : ℝ :=
  2 * Real.sqrt (E * right cells (V t))

/-- The affine support at `((1, V), (0, V'))` on the stopped face `x₁ = 1`. -/
def rightPotential (cells : ι → Cell) (V : ℝ → ℝ) (E : ℝ) : Potential :=
  ⟨fun t => -rightMomentum cells V E t * V t + E * t, fun _ => 0, rightMomentum cells V E⟩

def rightTest (cells : ι → Cell) (V y : ℝ → ℝ) (t : ℝ) (i : ι) : Coord :=
  (0, y t / (cells i).mass (1, V t))

/-- On the face `x₁ = 1` with zero first rate the right support is exact in the state and
rate tests. -/
theorem right_verified (cells : ι → Cell) {D : Set Coord} {τ T E : ℝ} {V y : ℝ → ℝ}
    (hT : τ < T) (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x)
    (edge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (1, s))
    (positive : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s)
    (clock : MetricClock (right cells) τ T V y E) :
    Verified cells {x | x ∈ D ∧ x.1 = 1} {v | v.1 = 0} (rightPotential cells V E)
      (rightTest cells V y) τ T := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := right_hasDerivAt cells (fun i => (edge s hs i).ne')
  have mom (t : ℝ) (ht : t ∈ Icc τ T) := clock.momentum_hasDerivAt hT.le positive hd ht
  have momCont : ContinuousOn (rightMomentum cells V E) (Icc τ T) :=
    fun t ht => (mom t ht).continuousAt.continuousWithinAt
  have slopeCont : ContinuousOn (fun t => rightSlope cells (V t) * y t ^ 2) (Icc τ T) :=
    ((rightSlope_continuousOn cells edge).comp clock.continuousOn
      (fun t ht => clock.range hT.le ht)).mul (clock.speed_cont.pow 2)
  have off (t : ℝ) (ht : t ∈ Icc τ T) : HasDerivAt (rightPotential cells V E).offset
      (-(rightSlope cells (V t) * y t ^ 2) * V t - rightMomentum cells V E t * y t + E) t := by
    have h := (((mom t ht).neg.mul (clock.deriv t ht)).add ((hasDerivAt_id' t).const_mul E))
    refine h.congr_deriv ?_
    simp only [rightMomentum, Pi.neg_apply]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => wet x hx.1, ?_, ?_⟩
  · refine ac_of_hasDerivAt hT.le off ?_
    exact ((slopeCont.neg.mul clock.continuousOn).sub (momCont.mul clock.speed_cont)).add
      continuousOn_const
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact ac_of_hasDerivAt hT.le mom slopeCont
  · intro t ht v hv
    have momEq := clock.momentum_eq hT.le positive ht
    have hv1 : v.1 = 0 := hv
    have sum : ∑ i, dot ((cells i).tangent (rightTest cells V y t i)) v =
        2 * y t * (g12 cells (1, V t) * v.1 + right cells (V t) * v.2) := by
      simp only [rightTest, tangent_second, right, g22, g12, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [sum]
    change 0 * v.1 + rightMomentum cells V E t * v.2 ≤ _
    rw [rightMomentum, momEq, hv1]
    ring_nf
    rfl
  · rintro t ht x ⟨hx, hx1⟩
    have hr := clock.range hT.le ht
    have momEq := clock.momentum_eq hT.le positive ht
    have metric := clock.metric t ht
    have sum : ∑ i, (cells i).mass x * (cells i).quadratic (rightTest cells V y t i) =
        y t ^ 2 * right cells (V t) - y t ^ 2 * (x.2 - V t) * rightSlope cells (V t) := by
      simp only [right, g22, rightSlope, Finset.mul_sum, mul_neg, sub_neg_eq_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm := (edge (V t) hr i).ne'
      have shift : (cells i).mass x = (cells i).mass (1, V t) + slope2 (cells i) * (x.2 - V t) := by
        rw [mass_expand (cells i) x, mass_expand (cells i) (1, V t), hx1]
        ring
      rw [shift, quadratic_expand]
      simp only [rightTest]
      field_simp
      ring
    have dfirst : deriv (rightPotential cells V E).first t = 0 := deriv_const t 0
    have dsecond : deriv (rightPotential cells V E).second t =
        rightSlope cells (V t) * y t ^ 2 := (mom t ht).deriv
    simp only [Potential.timePart, dot]
    rw [(off t ht).deriv, dfirst, dsecond, sum]
    simp only [rightMomentum] at momEq ⊢
    rw [momEq, ← metric]
    nlinarith

/-! ## A competitor stops its first transfer after contact -/

/-- With a forward first rate, `x₁(τ) = 1` and `x₁ ≤ 1`, the first coordinate stays at one. -/
theorem stopped_after_contact {r : ℝ → Coord} {τ T : ℝ} (hτ : 0 ≤ τ) (hT : τ ≤ T)
    (hr : AC r 0 T)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1)
    (hit : (r τ).1 = 1) (cap : ∀ t ∈ Icc 0 T, (r t).1 ≤ 1) :
    ∀ t ∈ Icc τ T, (r t).1 = 1 := by
  intro t ht
  have sub : uIcc τ t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (hτ.trans hT)]
    exact Icc_subset_Icc hτ ht.2
  have ac := hr.first.mono sub
  have grow : 0 ≤ (r t).1 - (r τ).1 := by
    rw [← ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1]
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hτ ht.2) forward
  linarith [cap t ⟨hτ.trans ht.1, ht.2⟩]

/-! ## Global corner optimality -/

private theorem edge_mem {D : Set Coord} (convex : Convex ℝ D) {p q : Coord} (hp : p ∈ D)
    (hq : q ∈ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • p + s • q ∈ D :=
  convex hp hq (by linarith [hs.2]) hs.1 (by ring)

/-- Report Theorem 3 with explicit reference clocks of energies `E₁` and `E₂`. Every
absolutely continuous competitor in `D` with forward rates, endpoints `(0, 0)` and `(1, 1)`,
`x₁(τ) = 1` at a free contact `(1, z)` and integrable action density costs at least
`E₁ τ + E₂ (T - τ) + 2γz`. Only the contact equation is used; strictness of the prefix is
not needed for the bound. -/
theorem corner_lower_energy {cells : ι → Cell} {D : Set Coord} {τ T alo ahi bhi c E₁ E₂ : ℝ}
    {u w V y : ℝ → ℝ} (hτ : 0 < τ) (hT : τ < T)
    (convex : Convex ℝ D) (origin : ((0, 0) : Coord) ∈ D) (corner : ((1, 0) : Coord) ∈ D)
    (top : ((1, 1) : Coord) ∈ D) (box : ∀ x ∈ D, 0 ≤ x.2 ∧ x.1 ≤ 1)
    (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x)
    (halo : 0 < alo) (ha : ∀ s ∈ Icc (0 : ℝ) 1, alo ≤ bottom cells s ∧ bottom cells s ≤ ahi)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s ∧ right cells s ≤ bhi)
    (hc : 0 ≤ c) (cross : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ g12 cells (s, 0))
    (normal : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal cells s)
    (bottomClock : MetricClock (bottom cells) 0 τ u w E₁)
    (rightClock : MetricClock (right cells) τ T V y E₂)
    {r : ℝ → Coord} (hr : AC r 0 T) (start : r 0 = (0, 0)) (finish : r T = (1, 1))
    (states : ∀ t ∈ Icc 0 T, r t ∈ D)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r τ).1 = 1)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc 0 T)) :
    E₁ * τ + E₂ * (T - τ) + 2 * (c * Real.sqrt (alo / ahi) / τ - bhi / (T - τ)) * (r τ).2 ≤
      ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) := by
  have edgeB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (s, 0) := fun s hs i => by
    have h := wet _ (edge_mem convex origin corner hs) i
    convert h using 2
    ext <;> simp
  have edgeR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (1, s) := fun s hs i => by
    have h := wet _ (edge_mem convex corner top hs) i
    convert h using 2
    ext <;> simp
  have posB : ∀ s ∈ Icc (0 : ℝ) 1, 0 < bottom cells s := fun s hs => halo.trans_le (ha s hs).1
  have posR : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s := fun s hs => (hb s hs).1
  set k := c * Real.sqrt (alo / ahi) / τ with hk
  have crossK : ∀ t ∈ Icc 0 τ, k ≤ w t * g12 cells (u t, 0) := by
    intro t ht
    have floor := bottomClock.speed_floor hτ halo ha ht
    rw [sub_zero] at floor
    have hw := (bottomClock.speed_pos t ht).le
    have hg := cross _ (bottomClock.range hτ.le ht)
    calc k = c * (Real.sqrt (alo / ahi) / τ) := by rw [hk]; ring
      _ ≤ c * w t := mul_le_mul_of_nonneg_left floor hc
      _ ≤ g12 cells (u t, 0) * w t := mul_le_mul_of_nonneg_right hg hw
      _ = w t * g12 cells (u t, 0) := by ring
  have V₁ := bottom_verified cells hτ wet (fun x hx => (box x hx).1) edgeB posB normal bottomClock
    crossK
  have V₂ := right_verified cells hT wet edgeR posR rightClock
  have stopped := stopped_after_contact hτ.le hT.le hr (forward.mono fun _ h => h.1) hit
    (fun t ht => (box _ (states t ht)).2)
  have acL : AC r 0 τ := hr.mono (by
    rw [uIcc_of_le hτ.le, uIcc_of_le (hτ.le.trans hT.le)]
    exact Icc_subset_Icc le_rfl hT.le)
  have acR : AC r τ T := hr.mono (by
    rw [uIcc_of_le hT.le, uIcc_of_le (hτ.le.trans hT.le)]
    exact Icc_subset_Icc hτ.le le_rfl)
  have finL := finite.mono_set (Ioc_subset_Ioc le_rfl hT.le)
  have finR := finite.mono_set (Ioc_subset_Ioc hτ.le le_rfl)
  have adm₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 τ), r t ∈ D ∧ rate r t ∈ {v : Coord | 0 ≤ v.2} := by
    have fw := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hT.le) forward
    filter_upwards [fw, ae_restrict_mem measurableSet_Ioc] with t hf ht
    exact ⟨states t ⟨ht.1.le, ht.2.trans hT.le⟩, hf.2⟩
  have adm₂ : ∀ᵐ t ∂volume.restrict (Ioc τ T),
      r t ∈ {x | x ∈ D ∧ x.1 = 1} ∧ rate r t ∈ {v : Coord | v.1 = 0} := by
    have ends : ∀ᵐ t ∂volume.restrict (Ioc τ T), t ≠ T :=
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne T)
    filter_upwards [ends, ae_restrict_mem measurableSet_Ioc] with t hne ht
    have inside : t ∈ Ioo τ T := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    refine ⟨⟨states t ⟨hτ.le.trans ht.1.le, ht.2⟩, stopped t ⟨ht.1.le, ht.2⟩⟩, ?_⟩
    have near : (fun s => (r s).1) =ᶠ[nhds t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds inside.1 inside.2)
        fun s hs => stopped s ⟨hs.1.le, hs.2.le⟩
    change deriv (fun s => (r s).1) t = 0
    rw [near.deriv_eq, deriv_const]
  have low₁ := V₁.lower hτ.le acL adm₁ finL
  have low₂ := V₂.lower hT.le acR adm₂ finR
  have zpos : 0 ≤ (r τ).2 := (box _ (states τ ⟨hτ.le, hT.le⟩)).1
  set z := (r τ).2 with hz
  have rτ : r τ = (1, z) := Prod.ext hit rfl
  simp only [Potential.eval, Potential.slope, bottomPotential, rightPotential, dot, start, finish,
    rτ, bottomClock.start, bottomClock.finish, rightClock.start, rightClock.finish] at low₁ low₂
  have momBound : rightMomentum cells V E₂ τ ≤ 2 * (bhi / (T - τ)) := by
    have hd : 0 < T - τ := sub_pos.mpr hT
    have hE := rightClock.energy_le hT fun s hs => (hb s hs).2
    have h0 := hb 0 ⟨le_rfl, zero_le_one⟩
    have hE0 : 0 ≤ E₂ := (rightClock.energy_pos hT.le posR).le
    have hbhi : 0 ≤ bhi := h0.1.le.trans h0.2
    unfold rightMomentum
    rw [rightClock.start]
    have prod : E₂ * right cells 0 ≤ (bhi / (T - τ)) ^ 2 := by
      calc E₂ * right cells 0 ≤ bhi / (T - τ) ^ 2 * bhi :=
            mul_le_mul hE h0.2 h0.1.le (by positivity)
        _ = (bhi / (T - τ)) ^ 2 := by field_simp
    have := Real.sqrt_le_sqrt prod
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have split : ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) =
      (∫ t in (0 : ℝ)..τ, action cells (r t) (rate r t)) +
        ∫ t in τ..T, action cells (r t) (rate r t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 finL)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 finR)).symm
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_right momBound zpos]

/-- Report Theorem 3 in the integral form `E* = I₁²/τ + I₂²/(T - τ)`, with
`I₁ = ∫₀¹ √a` and `I₂ = ∫₀¹ √b`. -/
theorem corner_lower {cells : ι → Cell} {D : Set Coord} {τ T alo ahi bhi c E₁ E₂ : ℝ}
    {u w V y : ℝ → ℝ} (hτ : 0 < τ) (hT : τ < T)
    (convex : Convex ℝ D) (origin : ((0, 0) : Coord) ∈ D) (corner : ((1, 0) : Coord) ∈ D)
    (top : ((1, 1) : Coord) ∈ D) (box : ∀ x ∈ D, 0 ≤ x.2 ∧ x.1 ≤ 1)
    (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x)
    (halo : 0 < alo) (ha : ∀ s ∈ Icc (0 : ℝ) 1, alo ≤ bottom cells s ∧ bottom cells s ≤ ahi)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s ∧ right cells s ≤ bhi)
    (hc : 0 ≤ c) (cross : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ g12 cells (s, 0))
    (normal : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal cells s)
    (bottomClock : MetricClock (bottom cells) 0 τ u w E₁)
    (rightClock : MetricClock (right cells) τ T V y E₂)
    {r : ℝ → Coord} (hr : AC r 0 T) (start : r 0 = (0, 0)) (finish : r T = (1, 1))
    (states : ∀ t ∈ Icc 0 T, r t ∈ D)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r τ).1 = 1)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc 0 T)) :
    (∫ s in (0 : ℝ)..1, Real.sqrt (bottom cells s)) ^ 2 / τ +
        (∫ s in (0 : ℝ)..1, Real.sqrt (right cells s)) ^ 2 / (T - τ) +
        2 * (c * Real.sqrt (alo / ahi) / τ - bhi / (T - τ)) * (r τ).2 ≤
      ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) := by
  have h := corner_lower_energy hτ hT convex origin corner top box wet halo ha hb hc cross normal
    bottomClock rightClock hr start finish states forward hit finite
  have edgeB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (s, 0) := fun s hs i => by
    have h := wet _ (edge_mem convex origin corner hs) i
    convert h using 2
    ext <;> simp
  have edgeR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass (1, s) := fun s hs i => by
    have h := wet _ (edge_mem convex corner top hs) i
    convert h using 2
    ext <;> simp
  have posB : ∀ s ∈ Icc (0 : ℝ) 1, 0 < bottom cells s := fun s hs => halo.trans_le (ha s hs).1
  have posR : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s := fun s hs => (hb s hs).1
  have contB : ContinuousOn (bottom cells) (Icc 0 1) := fun s hs =>
    (bottom_hasDerivAt cells fun i => (edgeB s hs i).ne').continuousAt.continuousWithinAt
  have contR : ContinuousOn (right cells) (Icc 0 1) := fun s hs =>
    (right_hasDerivAt cells fun i => (edgeR s hs i).ne').continuousAt.continuousWithinAt
  have i₁ := bottomClock.integral_identity hτ posB contB
  have i₂ := rightClock.integral_identity hT posR contR
  have e₁ := (bottomClock.energy_pos hτ.le posB).le
  have e₂ := (rightClock.energy_pos hT.le posR).le
  rw [← i₁, ← i₂, mul_pow, mul_pow, Real.sq_sqrt e₁, Real.sq_sqrt e₂, sub_zero]
  have hd : 0 < T - τ := sub_pos.mpr hT
  have q₁ : E₁ * τ ^ 2 / τ = E₁ * τ := by field_simp
  have q₂ : E₂ * (T - τ) ^ 2 / (T - τ) = E₂ * (T - τ) := by field_simp
  rw [q₁, q₂]
  exact h

/-- The corner condition `(C)` is exactly the sign of the contact coefficient `γ`. -/
theorem gamma_nonneg_iff {τ T alo ahi bhi c : ℝ} (hτ : 0 < τ) (hT : τ < T) (hc : 0 ≤ c)
    (halo : 0 < alo) (hahi : 0 < ahi) (hbhi : 0 ≤ bhi) :
    0 ≤ c * Real.sqrt (alo / ahi) / τ - bhi / (T - τ) ↔
      bhi ^ 2 * ahi * τ ^ 2 ≤ c ^ 2 * alo * (T - τ) ^ 2 := by
  have hd : 0 < T - τ := sub_pos.mpr hT
  have hs : 0 ≤ Real.sqrt (alo / ahi) := Real.sqrt_nonneg _
  have sq : Real.sqrt (alo / ahi) ^ 2 = alo / ahi := Real.sq_sqrt (by positivity)
  rw [sub_nonneg, div_le_div_iff₀ hd hτ]
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_pow, mul_pow, mul_pow, sq]
  have e : c ^ 2 * (alo / ahi) * (T - τ) ^ 2 = c ^ 2 * alo * (T - τ) ^ 2 / ahi := by ring
  rw [e, le_div_iff₀ hahi]
  constructor <;> intro h <;> linarith

/-- The energy-form bound for the extended physical action of the uniform RT₀
reconstruction, which needs no finiteness hypothesis. -/
theorem corner_extended_lower {cells : ι → Cell} {D : Set Coord}
    {τ T alo ahi bhi c E₁ E₂ : ℝ} {u w V y : ℝ → ℝ} (hτ : 0 < τ) (hT : τ < T)
    (convex : Convex ℝ D) (origin : ((0, 0) : Coord) ∈ D) (corner : ((1, 0) : Coord) ∈ D)
    (top : ((1, 1) : Coord) ∈ D) (box : ∀ x ∈ D, 0 ≤ x.2 ∧ x.1 ≤ 1)
    (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x)
    (halo : 0 < alo) (ha : ∀ s ∈ Icc (0 : ℝ) 1, alo ≤ bottom cells s ∧ bottom cells s ≤ ahi)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s ∧ right cells s ≤ bhi)
    (hc : 0 ≤ c) (cross : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ g12 cells (s, 0))
    (normal : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal cells s)
    (bottomClock : MetricClock (bottom cells) 0 τ u w E₁)
    (rightClock : MetricClock (right cells) τ T V y E₂)
    {r : ℝ → Coord} (hr : AC r 0 T) (start : r 0 = (0, 0)) (finish : r T = (1, 1))
    (states : ∀ t ∈ Icc 0 T, r t ∈ D)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r τ).1 = 1) :
    ENNReal.ofReal (E₁ * τ + E₂ * (T - τ) +
        2 * (c * Real.sqrt (alo / ahi) / τ - bhi / (T - τ)) * (r τ).2) ≤
      PotentialLower.extendedAction cells r 0 T := by
  have hT0 : 0 ≤ T := hτ.le.trans hT.le
  refine PotentialLower.extendedAction_lower hT0 hr ?_ fun finite => ?_
  · intro i
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun t ht => wet _ (states t (Ioc_subset_Icc_self ht)) i
  · obtain ⟨hi, h⟩ := PotentialLower.kineticAction_eq hT0 finite
    rw [h]
    exact corner_lower_energy hτ hT convex origin corner top box wet halo ha hb hc cross normal
      bottomClock rightClock hr start finish states forward hit hi

/-! ## The corner route attains the bound -/

/-- The bottom face during `[0, τ]` and the right face afterwards, on the reference clocks. -/
def cornerRoute (u V : ℝ → ℝ) (τ : ℝ) : ℝ → Coord :=
  ActiveControls.glue τ (fun t => (u t, 0)) (fun t => (1, V t))

private theorem piecewise_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = c * (b - a) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t hb ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem lipschitz_edge {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc a b)) (k : ℝ) :
    ActiveControls.Lipschitz (fun t => (f t, k)) a b ∧
      ActiveControls.Lipschitz (fun t => (k, f t)) a b := by
  obtain ⟨K, hK⟩ := lipschitz_of_hasDerivAt hd hc
  have hk := ((LipschitzWith.const k).lipschitzOnWith (s := Icc a b)).weaken (zero_le (a := K))
  exact ⟨⟨K, hK, hk⟩, ⟨K, hk, hK⟩⟩

/-- The corner route is admitted, first meets `x₁ = 1` at `τ`, keeps `x₂ = 0` before and
`x₁ = 1` after, and its action is `E₁ τ + E₂ (T - τ)`. -/
theorem corner_attains {cells : ι → Cell} {D : Set Coord} {τ T E₁ E₂ : ℝ} {u w V y : ℝ → ℝ}
    (hτ : 0 < τ) (hT : τ < T) (convex : Convex ℝ D) (origin : ((0, 0) : Coord) ∈ D)
    (corner : ((1, 0) : Coord) ∈ D) (top : ((1, 1) : Coord) ∈ D)
    (bottomClock : MetricClock (bottom cells) 0 τ u w E₁)
    (rightClock : MetricClock (right cells) τ T V y E₂) :
    AC (cornerRoute u V τ) 0 T ∧ cornerRoute u V τ 0 = (0, 0) ∧ cornerRoute u V τ T = (1, 1) ∧
      (∀ t ∈ Icc 0 T, cornerRoute u V τ t ∈ D) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        0 ≤ (rate (cornerRoute u V τ) t).1 ∧ 0 ≤ (rate (cornerRoute u V τ) t).2) ∧
      (cornerRoute u V τ τ).1 = 1 ∧ (∀ t ∈ Ico 0 τ, (cornerRoute u V τ t).1 < 1) ∧
      (∀ t ∈ Icc 0 τ, (cornerRoute u V τ t).2 = 0) ∧
      (∀ t ∈ Icc τ T, (cornerRoute u V τ t).1 = 1) ∧
      IntegrableOn (fun t => action cells (cornerRoute u V τ t) (rate (cornerRoute u V τ) t))
        (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, action cells (cornerRoute u V τ t) (rate (cornerRoute u V τ) t) =
        E₁ * τ + E₂ * (T - τ) := by
  set r := cornerRoute u V τ with hr
  have left (t : ℝ) (ht : t ≤ τ) : r t = (u t, 0) := ActiveControls.glue_left ht
  have rightSide (t : ℝ) (ht : τ < t) : r t = (1, V t) := ActiveControls.glue_right ht
  have rateL (t : ℝ) (ht : t ∈ Ioo 0 τ) : rate r t = (w t, 0) := by
    rw [hr, cornerRoute, ActiveControls.rate_glue_left ht.2]
    simp only [rate, (bottomClock.deriv t (Ioo_subset_Icc_self ht)).deriv, deriv_const]
  have rateR (t : ℝ) (ht : t ∈ Ioo τ T) : rate r t = (0, y t) := by
    rw [hr, cornerRoute, ActiveControls.rate_glue_right ht.1]
    simp only [rate, (rightClock.deriv t (Ioo_subset_Icc_self ht)).deriv, deriv_const]
  have lip : ActiveControls.Lipschitz r 0 T := by
    refine (lipschitz_edge bottomClock.deriv bottomClock.speed_cont 0).1.glue
      (lipschitz_edge rightClock.deriv rightClock.speed_cont 1).2 ?_
    simp only [bottomClock.finish, rightClock.start]
  have endL := ActiveControls.glue_left (f := fun t => ((u t, 0) : Coord))
    (g := fun t => ((1, V t) : Coord)) (le_refl τ)
  have mem : ∀ t ∈ Icc 0 T, r t ∈ D := by
    intro t ht
    rcases le_or_gt t τ with h | h
    · rw [left t h]
      have hs := bottomClock.range hτ.le ⟨ht.1, h⟩
      have e := edge_mem convex origin corner hs
      convert e using 1
      ext <;> simp
    · rw [rightSide t h]
      have hs := rightClock.range hT.le ⟨h.le, ht.2⟩
      have e := edge_mem convex corner top hs
      convert e using 1
      ext <;> simp
  have actL : ∀ t ∈ Ioo 0 τ, action cells (r t) (rate r t) = E₁ := by
    intro t ht
    rw [left t ht.2.le, rateL t ht, action_expand, ← bottomClock.metric t (Ioo_subset_Icc_self ht)]
    simp [bottom]
  have actR : ∀ t ∈ Ioo τ T, action cells (r t) (rate r t) = E₂ := by
    intro t ht
    rw [rightSide t ht.1, rateR t ht, action_expand, ← rightClock.metric t (Ioo_subset_Icc_self ht)]
    simp [right]
  obtain ⟨iL, vL⟩ := piecewise_integral hτ.le actL
  obtain ⟨iR, vR⟩ := piecewise_integral hT.le actR
  refine ⟨lip.ac (hτ.le.trans hT.le), ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left 0 hτ.le, bottomClock.start]
  · rw [rightSide T hT, rightClock.finish]
  · have ends : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ≠ τ ∧ t ≠ T :=
      (ae_restrict_of_ae ((volume : Measure ℝ).ae_ne τ)).and
        (ae_restrict_of_ae ((volume : Measure ℝ).ae_ne T))
    filter_upwards [ends, ae_restrict_mem measurableSet_Ioc] with t hne ht
    rcases lt_or_gt_of_ne hne.1 with h | h
    · rw [rateL t ⟨ht.1, h⟩]
      exact ⟨(bottomClock.speed_pos t ⟨ht.1.le, h.le⟩).le, le_rfl⟩
    · rw [rateR t ⟨h, lt_of_le_of_ne ht.2 hne.2⟩]
      exact ⟨le_rfl, (rightClock.speed_pos t ⟨h.le, ht.2⟩).le⟩
  · rw [left τ le_rfl, bottomClock.finish]
  · intro t ht
    rw [left t ht.2.le]
    exact bottomClock.lt_one ht
  · intro t ht
    rw [left t ht.2]
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, left τ le_rfl, bottomClock.finish]
    · rw [rightSide t h]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ.le.trans hT.le)).1 (iL.trans iR)
  · rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    ring

/-- Under the corner condition `(C)` the corner route is a global minimizer over every
competitor of `corner_lower_energy` with integrable action, with any contact `(1, z)` on the
free section. -/
theorem corner_optimal {cells : ι → Cell} {D : Set Coord} {τ T alo ahi bhi c E₁ E₂ : ℝ}
    {u w V y : ℝ → ℝ} (hτ : 0 < τ) (hT : τ < T)
    (convex : Convex ℝ D) (origin : ((0, 0) : Coord) ∈ D) (corner : ((1, 0) : Coord) ∈ D)
    (top : ((1, 1) : Coord) ∈ D) (box : ∀ x ∈ D, 0 ≤ x.2 ∧ x.1 ≤ 1)
    (wet : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x)
    (halo : 0 < alo) (ha : ∀ s ∈ Icc (0 : ℝ) 1, alo ≤ bottom cells s ∧ bottom cells s ≤ ahi)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right cells s ∧ right cells s ≤ bhi)
    (hc : 0 ≤ c) (cross : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ g12 cells (s, 0))
    (normal : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal cells s)
    (condition : bhi ^ 2 * ahi * τ ^ 2 ≤ c ^ 2 * alo * (T - τ) ^ 2)
    (bottomClock : MetricClock (bottom cells) 0 τ u w E₁)
    (rightClock : MetricClock (right cells) τ T V y E₂)
    {r : ℝ → Coord} (hr : AC r 0 T) (start : r 0 = (0, 0)) (finish : r T = (1, 1))
    (states : ∀ t ∈ Icc 0 T, r t ∈ D)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r τ).1 = 1)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc 0 T)) :
    ∫ t in (0 : ℝ)..T, action cells (cornerRoute u V τ t) (rate (cornerRoute u V τ) t) ≤
      ∫ t in (0 : ℝ)..T, action cells (r t) (rate r t) := by
  have low := corner_lower_energy hτ hT convex origin corner top box wet halo ha hb hc cross
    normal bottomClock rightClock hr start finish states forward hit finite
  have h0 := hb 0 ⟨le_rfl, zero_le_one⟩
  have hahi : 0 < ahi := halo.trans_le ((ha 0 ⟨le_rfl, zero_le_one⟩).1.trans
    (ha 0 ⟨le_rfl, zero_le_one⟩).2)
  have γ := (gamma_nonneg_iff hτ hT hc halo hahi (h0.1.le.trans h0.2)).2 condition
  have zpos : 0 ≤ (r τ).2 := (box _ (states τ ⟨hτ.le, hT.le⟩)).1
  rw [(corner_attains hτ hT convex origin corner top bottomClock rightClock).2.2.2.2.2.2.2.2.2.2]
  nlinarith [mul_nonneg γ zpos]

/-! ## Three unit squares with initial amounts two

Masses `2 - x₁`, `2 + x₁ - x₂`, `2 + x₂` on the triangle, `T = 1`, `τ = 1/8`, contact on
`x₁ = 1`. -/

open ActiveControls (threeCells unitSquare eastFace westFace noFace)
open PotentialLower.Staged (domain)

/-- Three adjacent unit squares in a row, all initial amounts two. -/
abbrev squares : Fin 3 → Cell := threeCells 2 2 2

private theorem squares_coefficients :
    s11 (squares 0) = 1 / 3 ∧ s11 (squares 1) = 1 / 3 ∧ s11 (squares 2) = 0 ∧
      s12 (squares 0) = 0 ∧ s12 (squares 1) = 1 / 6 ∧ s12 (squares 2) = 0 ∧
      s22 (squares 0) = 0 ∧ s22 (squares 1) = 1 / 3 ∧ s22 (squares 2) = 1 / 3 ∧
      slope1 (squares 0) = -1 ∧ slope1 (squares 1) = 1 ∧ slope1 (squares 2) = 0 ∧
      slope2 (squares 0) = 0 ∧ slope2 (squares 1) = -1 ∧ slope2 (squares 2) = 1 := by
  obtain ⟨p₀, p₁, p₂⟩ := ActiveControls.threeCells_quadratic 2 2 2 (1, 0)
  obtain ⟨q₀, q₁, q₂⟩ := ActiveControls.threeCells_quadratic 2 2 2 (0, 1)
  obtain ⟨d₀, d₁, d₂⟩ := ActiveControls.threeCells_quadratic 2 2 2 (1, 1)
  obtain ⟨m₀, m₁, m₂⟩ := ActiveControls.threeCells_mass 2 2 2 (0, 0)
  obtain ⟨u₀, u₁, u₂⟩ := ActiveControls.threeCells_mass 2 2 2 (1, 0)
  obtain ⟨v₀, v₁, v₂⟩ := ActiveControls.threeCells_mass 2 2 2 (0, 1)
  norm_num at p₀ p₁ p₂ q₀ q₁ q₂ d₀ d₁ d₂ m₀ m₁ m₂ u₀ u₁ u₂ v₀ v₁ v₂
  have e₀ := quadratic_expand (squares 0) (1, 1)
  have e₁ := quadratic_expand (squares 1) (1, 1)
  have e₂ := quadratic_expand (squares 2) (1, 1)
  simp only [s11, s22] at e₀ e₁ e₂
  norm_num [p₀, p₁, p₂, q₀, q₁, q₂, d₀, d₁, d₂] at e₀ e₁ e₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | linarith
    | (simp only [s11]; linarith)
    | (simp only [s22]; linarith)
    | (simp only [slope1]; linarith)
    | (simp only [slope2]; linarith)

private theorem squares_mass (x : Coord) :
    (squares 0).mass x = 2 - x.1 ∧ (squares 1).mass x = 2 + x.1 - x.2 ∧
      (squares 2).mass x = 2 + x.2 :=
  ActiveControls.threeCells_mass 2 2 2 x

theorem bottom_squares (s : ℝ) (h₁ : 2 - s ≠ 0) (h₂ : 2 + s ≠ 0) :
    bottom squares s = 4 / (3 * (4 - s ^ 2)) := by
  obtain ⟨a₀, a₁, a₂, -⟩ := squares_coefficients
  obtain ⟨m₀, m₁, m₂⟩ := squares_mass (s, 0)
  simp only [bottom, g11, Fin.sum_univ_three, a₀, a₁, a₂, m₀, m₁, m₂]
  have h : 4 - s ^ 2 ≠ 0 := by
    have : 4 - s ^ 2 = (2 - s) * (2 + s) := by ring
    rw [this]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

theorem cross_squares (s : ℝ) (h₂ : 2 + s ≠ 0) : g12 squares (s, 0) = 1 / (6 * (2 + s)) := by
  obtain ⟨-, -, -, c₀, c₁, c₂, -⟩ := squares_coefficients
  obtain ⟨m₀, m₁, m₂⟩ := squares_mass (s, 0)
  simp only [g12, Fin.sum_univ_three, c₀, c₁, c₂, m₀, m₁, m₂]
  field_simp
  ring

theorem bottomNormal_squares (s : ℝ) (h₂ : 2 + s ≠ 0) :
    bottomNormal squares s = 1 / (3 * (2 + s) ^ 2) := by
  obtain ⟨a₀, a₁, a₂, -, -, -, -, -, -, -, -, -, n₀, n₁, n₂⟩ := squares_coefficients
  obtain ⟨m₀, m₁, m₂⟩ := squares_mass (s, 0)
  simp only [bottomNormal, Fin.sum_univ_three, a₀, a₁, a₂, n₀, n₁, n₂, m₀, m₁, m₂]
  have h : 2 + s - 0 ≠ 0 := by simpa using h₂
  field_simp
  ring

theorem right_squares (v : ℝ) (h₁ : 3 - v ≠ 0) (h₂ : 2 + v ≠ 0) :
    right squares v = 5 / (3 * (3 - v) * (2 + v)) := by
  obtain ⟨-, -, -, -, -, -, b₀, b₁, b₂, -⟩ := squares_coefficients
  obtain ⟨m₀, m₁, m₂⟩ := squares_mass (1, v)
  simp only [right, g22, Fin.sum_univ_three, b₀, b₁, b₂, m₀, m₁, m₂]
  have e : (2 : ℝ) + 1 - v = 3 - v := by ring
  rw [e]
  field_simp
  ring

theorem domain_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₂, x₂₁, x₁⟩ := hx
  obtain ⟨y₂, y₂₁, y₁⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;>
    nlinarith [mul_nonneg ha x₂, mul_nonneg hb y₂, mul_le_mul_of_nonneg_left x₂₁ ha,
      mul_le_mul_of_nonneg_left y₂₁ hb, mul_le_mul_of_nonneg_left x₁ ha,
      mul_le_mul_of_nonneg_left y₁ hb]

theorem squares_wet {x : Coord} (hx : x ∈ domain) (i : Fin 3) : 1 ≤ (squares i).mass x := by
  obtain ⟨h₂, h₂₁, h₁⟩ := hx
  obtain ⟨m₀, m₁, m₂⟩ := squares_mass x
  fin_cases i
  · change 1 ≤ (squares 0).mass x
    rw [m₀]; linarith
  · change 1 ≤ (squares 1).mass x
    rw [m₁]; linarith
  · change 1 ≤ (squares 2).mass x
    rw [m₂]; linarith

/-- Face bounds `a ∈ [1/3, 4/9]`, `0 < b ≤ 5/18`, `G₁₂ ≥ 1/18`, `∂₂G₁₁ ≥ 0` on `[0, 1]`, and
the margin of condition `(C)` is `47/186624`. -/
theorem squares_bounds :
    (∀ s ∈ Icc (0 : ℝ) 1, 1 / 3 ≤ bottom squares s ∧ bottom squares s ≤ 4 / 9) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < right squares s ∧ right squares s ≤ 5 / 18) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 1 / 18 ≤ g12 squares (s, 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ bottomNormal squares s) ∧
      (1 / 18 : ℝ) ^ 2 * (1 / 3) * (1 - 1 / 8) ^ 2 - (5 / 18) ^ 2 * (4 / 9) * (1 / 8) ^ 2 =
        47 / 186624 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, by norm_num⟩
  · rw [bottom_squares s (by linarith [hs.2]) (by linarith [hs.1])]
    have h3 : 3 ≤ 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h4 : 4 - s ^ 2 ≤ 4 := by nlinarith [hs.1]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  · rw [right_squares s (by linarith [hs.2]) (by linarith [hs.1])]
    have h6 : 6 ≤ (3 - s) * (2 + s) := by nlinarith [hs.1, hs.2]
    constructor
    · apply div_pos (by norm_num)
      nlinarith
    · rw [div_le_iff₀ (by nlinarith)]
      nlinarith
  · rw [cross_squares s (by linarith [hs.1]), le_div_iff₀ (by linarith [hs.1])]
    linarith [hs.2]
  · rw [bottomNormal_squares s (by linarith [hs.1])]
    positivity

/-- `U(t) = 2 sin(4πt/3)`, the bottom clock `2 sin(πs/6)` in physical time `t = s/8`. -/
def bottomClockPos (t : ℝ) : ℝ := 2 * Real.sin (4 * Real.pi * t / 3)

def bottomClockSpeed (t : ℝ) : ℝ := 8 * Real.pi / 3 * Real.cos (4 * Real.pi * t / 3)

/-- `V(t) = 1/2 + (5/2) sin(α(2s - 1))` with `α = arcsin(1/5)` and `s = (8t - 1)/7`. -/
def rightClockPos (t : ℝ) : ℝ :=
  1 / 2 + 5 / 2 * Real.sin (Real.arcsin (1 / 5) * (16 * t - 9) / 7)

def rightClockSpeed (t : ℝ) : ℝ :=
  40 * Real.arcsin (1 / 5) / 7 * Real.cos (Real.arcsin (1 / 5) * (16 * t - 9) / 7)

private theorem sin_bounds_of_cos_pos {θ : ℝ} (h : 0 < Real.cos θ) :
    -1 < Real.sin θ ∧ Real.sin θ < 1 := by
  have e := Real.sin_sq_add_cos_sq θ
  constructor <;> nlinarith [sq_nonneg (Real.sin θ + 1), sq_nonneg (Real.sin θ - 1)]

theorem squares_bottomClock :
    MetricClock (bottom squares) 0 (1 / 8) bottomClockPos bottomClockSpeed
      (64 * Real.pi ^ 2 / 27) := by
  have hπ := Real.pi_pos
  have cosPos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 8)) : 0 < Real.cos (4 * Real.pi * t / 3) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨by simp [bottomClockPos], ?_, fun t _ => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have e : 4 * Real.pi * (1 / 8) / 3 = Real.pi / 6 := by ring
    simp only [bottomClockPos, e, Real.sin_pi_div_six]
    norm_num
  · have inner : HasDerivAt (fun t => 4 * Real.pi * t / 3) (4 * Real.pi / 3) t :=
      (((hasDerivAt_id' t).const_mul (4 * Real.pi)).div_const 3).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin _).comp t inner).const_mul 2).congr_deriv
      (by simp only [bottomClockSpeed]; ring)
  · exact (by unfold bottomClockSpeed; fun_prop : Continuous bottomClockSpeed).continuousOn
  · exact mul_pos (by positivity) (cosPos t ht)
  · have hc := cosPos t ht
    obtain ⟨l, u⟩ := sin_bounds_of_cos_pos hc
    simp only [bottomClockPos, bottomClockSpeed]
    rw [bottom_squares _ (by linarith) (by linarith)]
    have e := Real.sin_sq_add_cos_sq (4 * Real.pi * t / 3)
    have hq : 4 - (2 * Real.sin (4 * Real.pi * t / 3)) ^ 2 =
        4 * Real.cos (4 * Real.pi * t / 3) ^ 2 := by
      linear_combination (-4) * e
    rw [hq]
    field_simp
    ring

theorem squares_rightClock :
    MetricClock (right squares) (1 / 8) 1 rightClockPos rightClockSpeed
      (1280 * Real.arcsin (1 / 5) ^ 2 / 147) := by
  set α := Real.arcsin (1 / 5) with hα
  have sα : Real.sin α = 1 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have α0 : 0 < α := Real.arcsin_pos.2 (by norm_num)
  have α1 : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by norm_num)
  have cosPos (t : ℝ) (ht : t ∈ Icc (1 / 8 : ℝ) 1) : 0 < Real.cos (α * (16 * t - 9) / 7) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨?_, ?_, fun t _ => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have e : α * (16 * (1 / 8) - 9) / 7 = -α := by ring
    simp only [rightClockPos, ← hα, e, Real.sin_neg, sα]
    norm_num
  · have e : α * (16 * 1 - 9) / 7 = α := by ring
    simp only [rightClockPos, ← hα, e, sα]
    norm_num
  · have inner : HasDerivAt (fun t => α * (16 * t - 9) / 7) (16 * α / 7) t :=
      ((((hasDerivAt_id' t).const_mul 16).sub_const 9).const_mul α |>.div_const 7).congr_deriv
        (by ring)
    exact ((((Real.hasDerivAt_sin _).comp t inner).const_mul (5 / 2)).const_add (1 / 2)).congr_deriv
      (by simp only [rightClockSpeed, ← hα]; ring)
  · exact (by unfold rightClockSpeed; fun_prop : Continuous rightClockSpeed).continuousOn
  · exact mul_pos (by positivity) (cosPos t ht)
  · have hc := cosPos t ht
    obtain ⟨l, u⟩ := sin_bounds_of_cos_pos hc
    simp only [rightClockPos, rightClockSpeed, ← hα]
    rw [right_squares _ (by linarith) (by linarith)]
    have e := Real.sin_sq_add_cos_sq (α * (16 * t - 9) / 7)
    have hq : 3 * (3 - (1 / 2 + 5 / 2 * Real.sin (α * (16 * t - 9) / 7))) *
        (2 + (1 / 2 + 5 / 2 * Real.sin (α * (16 * t - 9) / 7))) =
          75 / 4 * Real.cos (α * (16 * t - 9) / 7) ^ 2 := by
      linear_combination (-75 / 4) * e
    rw [hq]
    field_simp
    ring

private theorem squares_box : ∀ x ∈ domain, 0 ≤ x.2 ∧ x.1 ≤ 1 := fun _ hx => ⟨hx.1, hx.2.2⟩

private theorem squares_wet' : ∀ x ∈ domain, ∀ i, 0 < (squares i).mass x :=
  fun _ hx i => one_pos.trans_le (squares_wet hx i)

private theorem squares_corners :
    ((0, 0) : Coord) ∈ domain ∧ ((1, 0) : Coord) ∈ domain ∧ ((1, 1) : Coord) ∈ domain := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [domain]

private theorem squares_gamma :
    1 / 18 * Real.sqrt (1 / 3 / (4 / 9)) / (1 / 8) - 5 / 18 / (1 - 1 / 8) =
      2 * Real.sqrt 3 / 9 - 20 / 63 := by
  have e : Real.sqrt (1 / 3 / (4 / 9)) = Real.sqrt 3 / 2 := by
    rw [show (1 / 3 / (4 / 9) : ℝ) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [e]
  ring

/-- The contact coefficient of the three-square instance is positive. -/
theorem squares_gamma_pos : 0 < 2 * Real.sqrt 3 / 9 - 20 / 63 := by
  have h : (10 / 7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
  linarith

/-- In the three-square model every admitted path with integrable action, with any free
contact `(1, z)` at `τ = 1/8`, costs at least `E* + 2γz` with
`E* = 8π²/27 + 160 arcsin(1/5)²/21` and `γ = 2√3/9 - 20/63 > 0`. -/
theorem squares_lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ domain)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 8)).1 = 1)
    (finite : IntegrableOn (fun t => action squares (r t) (rate r t)) (Ioc 0 1)) :
    8 * Real.pi ^ 2 / 27 + 160 * Real.arcsin (1 / 5) ^ 2 / 21 +
        2 * (2 * Real.sqrt 3 / 9 - 20 / 63) * (r (1 / 8)).2 ≤
      ∫ t in (0 : ℝ)..1, action squares (r t) (rate r t) := by
  obtain ⟨ha, hb, hc, hn, -⟩ := squares_bounds
  obtain ⟨o, k, e⟩ := squares_corners
  have h := corner_lower_energy (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
    domain_convex o k e squares_box squares_wet' (by norm_num) ha hb (by norm_num) hc hn
    squares_bottomClock squares_rightClock hr start finish states forward hit finite
  rw [squares_gamma] at h
  linarith

/-- The stopped-coordinate corner route on the sine clocks is admitted, first meets `x₁ = 1`
at `1/8`, and attains `E*`. -/
theorem squares_attains :
    let r := cornerRoute bottomClockPos rightClockPos (1 / 8)
    AC r 0 1 ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ domain) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2) ∧
      (r (1 / 8)).1 = 1 ∧ (∀ t ∈ Ico (0 : ℝ) (1 / 8), (r t).1 < 1) ∧
      IntegrableOn (fun t => action squares (r t) (rate r t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action squares (r t) (rate r t) =
        8 * Real.pi ^ 2 / 27 + 160 * Real.arcsin (1 / 5) ^ 2 / 21 := by
  obtain ⟨o, k, e⟩ := squares_corners
  obtain ⟨ac, h0, h1, mem, fw, hit, before, -, -, int, val⟩ :=
    corner_attains (cells := squares) (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1) domain_convex o k e squares_bottomClock squares_rightClock
  refine ⟨ac, h0, h1, mem, fw, hit, before, int, ?_⟩
  rw [val]
  ring

/-- Rational brackets for the optimum: `3 < E* < 7/2 < 244/63`. The last is the upper bound
on the cost of two linear clocks obtained from the face maxima of the metric. -/
theorem squares_optimum_bracket :
    3 < 8 * Real.pi ^ 2 / 27 + 160 * Real.arcsin (1 / 5) ^ 2 / 21 ∧
      8 * Real.pi ^ 2 / 27 + 160 * Real.arcsin (1 / 5) ^ 2 / 21 < 7 / 2 ∧
      (7 / 2 : ℝ) < 244 / 63 := by
  have p₁ := Real.pi_gt_d2
  have p₂ := Real.pi_lt_d2
  set α := Real.arcsin (1 / 5) with hα
  have sα : Real.sin α = 1 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have α0 : 0 < α := Real.arcsin_pos.2 (by norm_num)
  have lo : 1 / 5 ≤ α := sα ▸ Real.sin_le α0.le
  have hi : α < 1 / 4 := by
    have s := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have q : Real.arcsin (Real.sin (1 / 4)) = 1 / 4 :=
      Real.arcsin_sin (by linarith) (by linarith)
    rw [← q, hα]
    exact Real.arcsin_lt_arcsin (by norm_num) (by linarith) (Real.sin_le_one _)
  refine ⟨?_, ?_, by norm_num⟩
  · nlinarith [mul_le_mul lo lo (by norm_num) α0.le]
  · nlinarith [mul_lt_mul'' hi hi α0.le α0.le]

/-- The integral form of the optimum: `I₁ = ∫₀¹ √a` and `I₂ = ∫₀¹ √b` satisfy
`I₁² = π²/27` and `I₂² = 20 arcsin(1/5)²/3`, so `I₁²/τ + I₂²/(T - τ) = E*`. -/
theorem squares_integrals :
    (∫ s in (0 : ℝ)..1, Real.sqrt (bottom squares s)) ^ 2 = Real.pi ^ 2 / 27 ∧
      (∫ s in (0 : ℝ)..1, Real.sqrt (right squares s)) ^ 2 = 20 * Real.arcsin (1 / 5) ^ 2 / 3 := by
  obtain ⟨ha, hb, -⟩ := squares_bounds
  have posB : ∀ s ∈ Icc (0 : ℝ) 1, 0 < bottom squares s := fun s hs =>
    (by norm_num : (0 : ℝ) < 1 / 3).trans_le (ha s hs).1
  have posR : ∀ s ∈ Icc (0 : ℝ) 1, 0 < right squares s := fun s hs => (hb s hs).1
  have contB : ContinuousOn (bottom squares) (Icc 0 1) := fun s hs =>
    (bottom_hasDerivAt squares fun i =>
      (squares_wet' _ (by
        refine ⟨le_rfl, hs.1, hs.2⟩) i).ne').continuousAt.continuousWithinAt
  have contR : ContinuousOn (right squares) (Icc 0 1) := fun s hs =>
    (right_hasDerivAt squares fun i =>
      (squares_wet' _ (by
        refine ⟨hs.1, hs.2, le_rfl⟩) i).ne').continuousAt.continuousWithinAt
  have i₁ := squares_bottomClock.integral_identity (by norm_num) posB contB
  have i₂ := squares_rightClock.integral_identity (by norm_num) posR contR
  rw [← i₁, ← i₂, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor <;> ring

/-- Every admitted path in the three-square model, including paths of infinite action, has
extended physical action at least `E* + 2γz`. -/
theorem squares_extended_lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ domain)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 8)).1 = 1) :
    ENNReal.ofReal (8 * Real.pi ^ 2 / 27 + 160 * Real.arcsin (1 / 5) ^ 2 / 21 +
        2 * (2 * Real.sqrt 3 / 9 - 20 / 63) * (r (1 / 8)).2) ≤
      PotentialLower.extendedAction squares r 0 1 := by
  refine PotentialLower.extendedAction_lower zero_le_one hr ?_ fun finite => ?_
  · intro i
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun t ht => squares_wet' _ (states t (Ioc_subset_Icc_self ht)) i
  · obtain ⟨hi, h⟩ := PotentialLower.kineticAction_eq zero_le_one finite
    rw [h]
    exact squares_lower hr start finish states forward hit hi

/-- Global optimality of the stopped-coordinate corner route in the three-square model over
the whole free contact section. -/
theorem squares_global_optimum {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ domain)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 8)).1 = 1)
    (finite : IntegrableOn (fun t => action squares (r t) (rate r t)) (Ioc 0 1)) :
    let corner := cornerRoute bottomClockPos rightClockPos (1 / 8)
    ∫ t in (0 : ℝ)..1, action squares (corner t) (rate corner t) ≤
      ∫ t in (0 : ℝ)..1, action squares (r t) (rate r t) := by
  intro corner
  have low := squares_lower hr start finish states forward hit finite
  have val := squares_attains.2.2.2.2.2.2.2.2
  have z := (states (1 / 8) (by norm_num)).1
  rw [val]
  nlinarith [mul_nonneg squares_gamma_pos.le z]

/-! ## A constant-metric control for condition `(C)`

For the constant metric `Q₀ = [[5, 2], [2, 1]]` on the triangle with `T = 1`, the timed
two-chord objective at contact `(1, z)` is `(5 + 4z + z²)/τ + (1 - z)²/(1 - τ)`. Report
Theorem 2, which identifies it as the exact optimum, is not mechanized here; these are
the objective values. Condition `(C)` with `a = 5`, `b = 1`, `c = 2` reads `τ ≤ 2/3`. -/

/-- At `τ = 1/2` the objective is `12 + 4z + 4z²`, minimal at the corner `z = 0`, and `(C)`
holds. At `τ = 3/4` `(C)` fails, and the contact `(1, 1/4)` beats the corner, `31/3 < 32/3`. -/
theorem constant_metric_control :
    (∀ z : ℝ, (5 + 4 * z + z ^ 2) / (1 / 2) + (1 - z) ^ 2 / (1 - 1 / 2) = 12 + 4 * z + 4 * z ^ 2) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, (12 : ℝ) ≤ 12 + 4 * z + 4 * z ^ 2) ∧
      (1 : ℝ) ^ 2 * 5 * (1 / 2) ^ 2 ≤ 2 ^ 2 * 5 * (1 - 1 / 2) ^ 2 ∧
      ¬ ((1 : ℝ) ^ 2 * 5 * (3 / 4) ^ 2 ≤ 2 ^ 2 * 5 * (1 - 3 / 4) ^ 2) ∧
      (5 + 4 * (1 / 4) + (1 / 4) ^ 2) / (3 / 4) + (1 - 1 / 4) ^ 2 / (1 - 3 / 4) = (31 / 3 : ℝ) ∧
      (5 + 4 * 0 + 0 ^ 2) / (3 / 4) + (1 - 0) ^ 2 / (1 - 3 / 4) = (32 / 3 : ℝ) := by
  refine ⟨fun z => by ring, fun z hz => by nlinarith [hz.1], by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CornerDominance
