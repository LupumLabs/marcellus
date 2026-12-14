import Max.Remeshing.RemeshingMassProjectionTail
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp

/-!
# Physical reach of mass-projection tails

Face carriers convert an incidence radius into a physical radius. A cell that meets
the open ball is constrained even if it extends beyond the ball. Alternatively,
edge carriers with a uniform side ratio bound give a geometric radius without a collar.
-/

namespace Max.RemeshingMassTailGeometry

open Max.RemeshingMassProjectionTail (reach faceAdjacent coCell seedEdges face_reach_of_edge_reach)

set_option autoImplicit false

/-- An upper bound on the physical radius after a given number of face steps. -/
def radialReach (t c₀ slope : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => (1 + slope) * radialReach t c₀ slope n + c₀ * t

private theorem radialReach_nonneg {t c₀ slope : ℝ} (t_nonneg : 0 ≤ t)
    (core_nonneg : 0 ≤ c₀) (slope_nonneg : 0 ≤ slope) (n : ℕ) :
    0 ≤ radialReach t c₀ slope n := by
  induction n with
  | zero => exact t_nonneg
  | succ n ih =>
    rw [radialReach]
    positivity

theorem radialReach_mono {t c₀ slope : ℝ} (t_nonneg : 0 ≤ t) (core_nonneg : 0 ≤ c₀)
    (slope_nonneg : 0 ≤ slope) : Monotone (radialReach t c₀ slope) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [radialReach, add_mul, one_mul]
  have growth_nonneg := mul_nonneg slope_nonneg
    (radialReach_nonneg t_nonneg core_nonneg slope_nonneg n)
  exact (le_add_of_nonneg_right growth_nonneg).trans
    (le_add_of_nonneg_right (mul_nonneg core_nonneg t_nonneg))

/-- A saturated collar adds the same radius at each step. -/
theorem radialReach_zero_slope (t c₀ : ℝ) (n : ℕ) :
    radialReach t c₀ 0 n = t + n * (c₀ * t) := by
  induction n with
  | zero => simp [radialReach]
  | succ n ih => rw [radialReach, ih, Nat.cast_succ]; ring

private theorem radialReach_add_shift (t c₀ : ℝ) {slope : ℝ} (slope_ne : slope ≠ 0) (n : ℕ) :
    radialReach t c₀ slope n + c₀ * t / slope = (t + c₀ * t / slope) * (1 + slope) ^ n := by
  induction n with
  | zero => simp [radialReach]
  | succ n ih =>
    calc
      _ = (1 + slope) * (radialReach t c₀ slope n + c₀ * t / slope) := by
        rw [radialReach]
        field_simp
        ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- For positive radial growth, shifting the radius gives a geometric progression. -/
theorem radialReach_pos_slope (t c₀ : ℝ) {slope : ℝ} (slope_pos : 0 < slope) (n : ℕ) :
    radialReach t c₀ slope n = t * ((1 + c₀ / slope) * (1 + slope) ^ n - c₀ / slope) := by
  calc
    _ = (t + c₀ * t / slope) * (1 + slope) ^ n - c₀ * t / slope :=
      eq_sub_of_add_eq (radialReach_add_shift t c₀ slope_pos.ne' n)
    _ = _ := by ring

section Carriers

variable {X F E : Type*} [MetricSpace X]

/-- The diameter hypothesis at every point of a cell inside the open ball. Boundedness
makes the real-valued diameter an upper bound on pairwise distances in the carrier. -/
def RadialCellBound (carrier : F → Set X) (m : X) (t c₀ slope R : ℝ) : Prop :=
  ∀ ⦃c x⦄, x ∈ carrier c → dist x m < R →
    Bornology.IsBounded (carrier c) ∧ Metric.diam (carrier c) ≤ c₀ * t + slope * dist x m

/-- A diameter bound in terms of the distance from the center to the entire cell implies
the pointwise bound whenever the cell meets the open ball. -/
theorem radialCellBound_of_infDist_le {carrier : F → Set X} {m : X} {t c₀ slope R : ℝ}
    (slope_nonneg : 0 ≤ slope)
    (diameter : ∀ c, (carrier c ∩ Metric.ball m R).Nonempty →
      Bornology.IsBounded (carrier c) ∧
        Metric.diam (carrier c) ≤ c₀ * t + slope * Metric.infDist m (carrier c)) :
    RadialCellBound carrier m t c₀ slope R := by
  intro c x hx inside
  obtain ⟨bounded, bound⟩ := diameter c ⟨x, hx, Metric.mem_ball.mpr inside⟩
  have inf_le : Metric.infDist m (carrier c) ≤ dist x m := by
    rw [dist_comm x m]
    exact Metric.infDist_le_dist_of_mem hx
  exact ⟨bounded, bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left inf_le slope_nonneg))⟩

variable {incident : F → E → Prop} {carrier : F → Set X} {seed : Set F}
  {m : X} {t c₀ slope R : ℝ}

/-- A face chain can use the diameter bound at the shared point in the preceding face.
Only radii before the final step need to lie strictly inside the collar. -/
theorem dist_le_radialReach_of_face_reach
    (t_nonneg : 0 ≤ t) (core_nonneg : 0 ≤ c₀) (slope_nonneg : 0 ≤ slope)
    (seed_inside : ∀ ⦃c x⦄, c ∈ seed → x ∈ carrier c → dist x m ≤ t)
    (shared : ∀ ⦃c d⦄, faceAdjacent incident c d → (carrier c ∩ carrier d).Nonempty)
    (diameter : RadialCellBound carrier m t c₀ slope R) {n : ℕ}
    (within : ∀ j < n, radialReach t c₀ slope j < R)
    {c : F} (reached : c ∈ reach (faceAdjacent incident) seed n)
    {x : X} (hx : x ∈ carrier c) : dist x m ≤ radialReach t c₀ slope n := by
  induction n generalizing c x with
  | zero => exact seed_inside reached hx
  | succ n ih =>
    have previous : ∀ j < n, radialReach t c₀ slope j < R :=
      fun j hj => within j (Nat.lt_succ_of_lt hj)
    rcases reached with already | ⟨d, hd, adjacent⟩
    · exact (ih previous already hx).trans
        (radialReach_mono t_nonneg core_nonneg slope_nonneg (Nat.le_succ n))
    · obtain ⟨y, hy, hy'⟩ := shared adjacent
      have hy_le := ih previous hd hy
      obtain ⟨bounded, bound⟩ := diameter hy' (hy_le.trans_lt (within n (Nat.lt_succ_self n)))
      calc
        dist x m ≤ dist x y + dist y m := dist_triangle x y m
        _ ≤ (c₀ * t + slope * dist y m) + dist y m :=
          add_le_add ((Metric.dist_le_diam_of_mem bounded hx hy').trans bound) le_rfl
        _ = (1 + slope) * dist y m + c₀ * t := by ring
        _ ≤ radialReach t c₀ slope (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hy_le (show 0 ≤ 1 + slope by positivity)) le_rfl

/-- A single point at or beyond the collar suffices to exclude its entire face from
the reached faces, including when the face crosses the collar boundary. -/
theorem face_not_mem_reach_of_observer
    (t_nonneg : 0 ≤ t) (core_nonneg : 0 ≤ c₀) (slope_nonneg : 0 ≤ slope)
    (seed_inside : ∀ ⦃c x⦄, c ∈ seed → x ∈ carrier c → dist x m ≤ t)
    (shared : ∀ ⦃c d⦄, faceAdjacent incident c d → (carrier c ∩ carrier d).Nonempty)
    (diameter : RadialCellBound carrier m t c₀ slope R) {n : ℕ}
    (within : radialReach t c₀ slope n < R) {c : F}
    (observer : ∃ x ∈ carrier c, R ≤ dist x m) : c ∉ reach (faceAdjacent incident) seed n := by
  intro reached
  obtain ⟨x, hx, far⟩ := observer
  have previous (j : ℕ) (hj : j < n) : radialReach t c₀ slope j < R :=
    (radialReach_mono t_nonneg core_nonneg slope_nonneg hj.le).trans_lt within
  exact far.not_gt ((dist_le_radialReach_of_face_reach t_nonneg core_nonneg slope_nonneg
    seed_inside shared diameter previous reached hx).trans_lt within)

/-- Clearing face radius `k + 1` excludes incident observer edges from edge radius `k`. -/
theorem edge_not_mem_reach_of_observer
    (t_nonneg : 0 ≤ t) (core_nonneg : 0 ≤ c₀) (slope_nonneg : 0 ≤ slope)
    (seed_inside : ∀ ⦃c x⦄, c ∈ seed → x ∈ carrier c → dist x m ≤ t)
    (shared : ∀ ⦃c d⦄, faceAdjacent incident c d → (carrier c ∩ carrier d).Nonempty)
    (diameter : RadialCellBound carrier m t c₀ slope R) {k : ℕ}
    (within : radialReach t c₀ slope (k + 1) < R) {i : E}
    (observer : ∃ c, incident c i ∧ ∃ x ∈ carrier c, R ≤ dist x m) :
    i ∉ reach (coCell incident) (seedEdges incident seed) k := by
  intro reached
  obtain ⟨c, contains, far⟩ := observer
  exact face_not_mem_reach_of_observer t_nonneg core_nonneg slope_nonneg seed_inside shared
    diameter within far (face_reach_of_edge_reach incident seed reached contains)

end Carriers

section EdgeCarriers

variable {X F E : Type*} [MetricSpace X]

/-- The carrier assumptions for replacing co-cell steps by physical distances. For
triangles the carriers can be the endpoint sets of the edges. -/
structure CoCellGeometry (incident : F → E → Prop) (edgeCarrier : E → Set X)
    (Λ : ℝ) : Prop where
  bounded : ∀ i, Bornology.IsBounded (edgeCarrier i)
  nonempty : ∀ i, (edgeCarrier i).Nonempty
  shared : ∀ ⦃i j⦄, coCell incident i j → (edgeCarrier i ∩ edgeCarrier j).Nonempty
  diameter_le : ∀ ⦃i j⦄, coCell incident i j →
    Metric.diam (edgeCarrier j) ≤ Λ * Metric.diam (edgeCarrier i)

/-- A geometric radius including the last face incident to an edge at layer `n`. -/
noncomputable def geometricReach (t Λ : ℝ) (n : ℕ) : ℝ := Λ ^ 2 / (Λ - 1) * t * Λ ^ n

variable {incident : F → E → Prop} {edgeCarrier : E → Set X} {faceCarrier : F → Set X}
  {seed : Set E} {m : X} {t Λ R : ℝ}

private theorem geometric_factor_add {Λ : ℝ} (growth_one : 1 < Λ) :
    Λ / (Λ - 1) + Λ = Λ / (Λ - 1) * Λ := by
  field_simp [ne_of_gt (sub_pos.mpr growth_one)]
  ring

/-- Along the co-cell graph, edge diameters grow by at most `Λ` per step. The
shared endpoint also bounds the distance to the source center at every point of
the final edge carrier. -/
theorem edge_diam_and_dist_le_of_edge_reach
    (t_nonneg : 0 ≤ t) (growth_one : 1 < Λ)
    (geometry : CoCellGeometry incident edgeCarrier Λ)
    (source : ∀ i ∈ seed, Metric.diam (edgeCarrier i) ≤ t ∧
      ∀ x ∈ edgeCarrier i, dist x m ≤ t)
    {n : ℕ} {i : E} (reached : i ∈ reach (coCell incident) seed n) :
    Metric.diam (edgeCarrier i) ≤ t * Λ ^ n ∧
      ∀ x ∈ edgeCarrier i, dist x m ≤ Λ / (Λ - 1) * t * Λ ^ n := by
  have growth_pos := zero_lt_one.trans growth_one
  have factor_one : 1 ≤ Λ / (Λ - 1) :=
    (le_div_iff₀ (sub_pos.mpr growth_one)).mpr (by linarith)
  induction n generalizing i with
  | zero =>
    obtain ⟨diameter, inside⟩ := source i reached
    refine ⟨by simpa using diameter, fun x hx => (inside x hx).trans ?_⟩
    simpa only [pow_zero, mul_one, one_mul] using mul_le_mul_of_nonneg_right factor_one t_nonneg
  | succ n ih =>
    rcases reached with already | ⟨j, hj, adjacent⟩
    · obtain ⟨diameter, inside⟩ := ih already
      have powers : Λ ^ n ≤ Λ ^ (n + 1) := pow_le_pow_right₀ growth_one.le (Nat.le_succ n)
      refine ⟨diameter.trans (mul_le_mul_of_nonneg_left powers t_nonneg), fun x hx => ?_⟩
      exact (inside x hx).trans (mul_le_mul_of_nonneg_left powers
        (mul_nonneg (zero_le_one.trans factor_one) t_nonneg))
    · obtain ⟨diameter, inside⟩ := ih hj
      have next_diam : Metric.diam (edgeCarrier i) ≤ t * Λ ^ (n + 1) := calc
        _ ≤ Λ * Metric.diam (edgeCarrier j) := geometry.diameter_le adjacent
        _ ≤ Λ * (t * Λ ^ n) := mul_le_mul_of_nonneg_left diameter growth_pos.le
        _ = _ := by rw [pow_succ]; ring
      obtain ⟨y, hyj, hyi⟩ := geometry.shared adjacent
      refine ⟨next_diam, fun x hx => ?_⟩
      calc
        dist x m ≤ dist x y + dist y m := dist_triangle x y m
        _ ≤ t * Λ ^ (n + 1) + Λ / (Λ - 1) * t * Λ ^ n :=
          add_le_add ((Metric.dist_le_diam_of_mem (geometry.bounded i) hx hyi).trans next_diam)
            (inside y hyj)
        _ = (Λ / (Λ - 1) + Λ) * t * Λ ^ n := by rw [pow_succ]; ring
        _ = Λ / (Λ - 1) * t * Λ ^ (n + 1) := by rw [geometric_factor_add growth_one, pow_succ]; ring

/-- The last incident face extends the edge radius by at most its diameter, giving
the factor `Λ^2 / (Λ - 1)` from the entire edge chain. -/
theorem dist_le_geometricReach_of_incident_face
    (t_nonneg : 0 ≤ t) (growth_one : 1 < Λ)
    (geometry : CoCellGeometry incident edgeCarrier Λ)
    (source : ∀ i ∈ seed, Metric.diam (edgeCarrier i) ≤ t ∧
      ∀ x ∈ edgeCarrier i, dist x m ≤ t)
    {n : ℕ} {i : E} {c : F} (reached : i ∈ reach (coCell incident) seed n)
    (edge_in_face : edgeCarrier i ⊆ faceCarrier c)
    (face_bounded : Bornology.IsBounded (faceCarrier c))
    (face_diameter : Metric.diam (faceCarrier c) ≤ Λ * Metric.diam (edgeCarrier i))
    {x : X} (hx : x ∈ faceCarrier c) : dist x m ≤ geometricReach t Λ n := by
  obtain ⟨diameter, inside⟩ :=
    edge_diam_and_dist_le_of_edge_reach t_nonneg growth_one geometry source reached
  obtain ⟨y, hy⟩ := geometry.nonempty i
  calc
    dist x m ≤ dist x y + dist y m := dist_triangle x y m
    _ ≤ Λ * (t * Λ ^ n) + Λ / (Λ - 1) * t * Λ ^ n := by
      apply add_le_add _ (inside y hy)
      exact (Metric.dist_le_diam_of_mem face_bounded hx (edge_in_face hy)).trans
        (face_diameter.trans (mul_le_mul_of_nonneg_left diameter (zero_le_one.trans growth_one.le)))
    _ = (Λ / (Λ - 1) + Λ) * t * Λ ^ n := by ring
    _ = geometricReach t Λ n := by rw [geometric_factor_add growth_one, geometricReach]; ring

/-- An incident face containing a distant point witnesses edge exclusion. The
geometric radius already includes the incident-face step. -/
theorem edge_not_mem_reach_of_geometric_observer
    (t_nonneg : 0 ≤ t) (growth_one : 1 < Λ)
    (geometry : CoCellGeometry incident edgeCarrier Λ)
    (source : ∀ i ∈ seed, Metric.diam (edgeCarrier i) ≤ t ∧
      ∀ x ∈ edgeCarrier i, dist x m ≤ t)
    (face_geometry : ∀ ⦃c i⦄, incident c i → edgeCarrier i ⊆ faceCarrier c ∧
      Bornology.IsBounded (faceCarrier c) ∧
      Metric.diam (faceCarrier c) ≤ Λ * Metric.diam (edgeCarrier i))
    {n : ℕ} {i : E} (within : geometricReach t Λ n < R)
    (observer : ∃ c, incident c i ∧ ∃ x ∈ faceCarrier c, R ≤ dist x m) :
    i ∉ reach (coCell incident) seed n := by
  intro reached
  obtain ⟨c, contains, x, hx, far⟩ := observer
  obtain ⟨embedded, bounded, diameter⟩ := face_geometry contains
  exact far.not_gt ((dist_le_geometricReach_of_incident_face t_nonneg growth_one geometry source
    reached embedded bounded diameter hx).trans_lt within)

end EdgeCarriers

section ScaleIndices

private theorem exists_nat_lt_le_succ {x : ℝ} (positive : 0 < x) :
    ∃ n : ℕ, (n : ℝ) < x ∧ x ≤ (n : ℝ) + 1 := by
  obtain ⟨n, ceiling⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.ceil_pos.mpr positive).ne')
  refine ⟨n, Nat.lt_ceil.mp (by rw [ceiling]; exact Nat.lt_succ_self n), ?_⟩
  simpa only [ceiling, Nat.cast_succ] using Nat.le_ceil x

private theorem contraction_pow_le {factor x : ℝ} (factor_pos : 0 < factor)
    (factor_le_one : factor ≤ 1) {n : ℕ} (next : x ≤ (n : ℝ) + 1) :
    factor ^ n ≤ factor ^ x / factor := by
  apply (le_div_iff₀ factor_pos).mpr
  rw [← pow_succ, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge factor_pos factor_le_one
    (by simpa only [Nat.cast_succ] using next)

private theorem exists_geometric_index {size cap growth factor : ℝ} (size_pos : 0 < size)
    (size_lt_cap : size < cap) (growth_one : 1 < growth) (factor_pos : 0 < factor)
    (factor_le_one : factor ≤ 1) :
    ∃ n : ℕ, size * growth ^ n < cap ∧
      factor ^ n ≤ (size / cap) ^ (-Real.log factor / Real.log growth) / factor := by
  have cap_pos := size_pos.trans size_lt_cap
  have growth_pos := zero_lt_one.trans growth_one
  have log_growth_pos := Real.log_pos growth_one
  have ratio_one : 1 < cap / size := (one_lt_div size_pos).mpr size_lt_cap
  let layers := Real.log (cap / size) / Real.log growth
  have layers_pos : 0 < layers := div_pos (Real.log_pos ratio_one) log_growth_pos
  obtain ⟨n, inside, next⟩ := exists_nat_lt_le_succ layers_pos
  have growth_pow : growth ^ n < cap / size := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos growth_pos]
    apply (Real.lt_log_iff_exp_lt (div_pos cap_pos size_pos)).mp
    rw [mul_comm]
    exact (lt_div_iff₀ log_growth_pos).mp inside
  have rate : factor ^ layers = (size / cap) ^ (-Real.log factor / Real.log growth) := by
    rw [Real.rpow_def_of_pos factor_pos, Real.rpow_def_of_pos (div_pos size_pos cap_pos)]
    congr 1
    dsimp only [layers]
    rw [Real.log_div cap_pos.ne' size_pos.ne', Real.log_div size_pos.ne' cap_pos.ne']
    ring
  refine ⟨n, ?_, ?_⟩
  · simpa only [mul_comm] using (lt_div_iff₀ size_pos).mp growth_pow
  · simpa only [rate] using contraction_pow_le factor_pos factor_le_one next

/-- The last saturated face layer strictly inside the collar gives an exponential
bound. The source at radius `t` and the rounding each appear explicitly. -/
theorem exists_saturated_scale_index {t c₀ R factor : ℝ} (t_pos : 0 < t)
    (core_pos : 0 < c₀) (source_inside : t < R) (factor_pos : 0 < factor)
    (factor_le_one : factor ≤ 1) :
    ∃ n : ℕ, radialReach t c₀ 0 n < R ∧
      factor ^ n ≤ Real.exp (Real.log factor * ((R - t) / (c₀ * t))) / factor := by
  have step_pos := mul_pos core_pos t_pos
  obtain ⟨n, inside, next⟩ := exists_nat_lt_le_succ (div_pos (sub_pos.mpr source_inside) step_pos)
  refine ⟨n, ?_, ?_⟩
  · rw [radialReach_zero_slope]
    linarith only [(lt_div_iff₀ step_pos).mp inside]
  · simpa only [Real.rpow_def_of_pos factor_pos] using
      contraction_pow_le factor_pos factor_le_one next

/-- Shifting the source and collar radii by `c₀ * t / slope` gives a power law for the
last face layer strictly inside the collar. The single reciprocal factor is the cost
of rounding down to a layer with strict clearance. -/
theorem exists_radial_scale_index {t c₀ slope R factor : ℝ} (t_pos : 0 < t)
    (core_nonneg : 0 ≤ c₀) (slope_pos : 0 < slope) (source_inside : t < R)
    (factor_pos : 0 < factor) (factor_le_one : factor ≤ 1) :
    ∃ n : ℕ, radialReach t c₀ slope n < R ∧
      factor ^ n ≤ ((t + c₀ * t / slope) / (R + c₀ * t / slope)) ^
        (-Real.log factor / Real.log (1 + slope)) / factor := by
  let size := t + c₀ * t / slope
  let cap := R + c₀ * t / slope
  let growth := 1 + slope
  have size_pos : 0 < size := by dsimp [size]; positivity
  have size_lt_cap : size < cap := add_lt_add_of_lt_of_le source_inside le_rfl
  have growth_one : 1 < growth := lt_add_of_pos_right _ slope_pos
  obtain ⟨n, inside, rate⟩ :=
    exists_geometric_index size_pos size_lt_cap growth_one factor_pos factor_le_one
  have shifted : radialReach t c₀ slope n + c₀ * t / slope < R + c₀ * t / slope := by
    rw [radialReach_add_shift t c₀ slope_pos.ne' n]
    exact inside
  exact ⟨n, lt_of_add_lt_add_right shifted, rate⟩

/-- The tail at a positive index `k` uses clearance through edge layer `k - 1`.
If the initial geometric radius is already at least `R`, the zeroth tail gives
the same power bound. -/
theorem exists_geometric_scale_index {t Λ R factor : ℝ} (t_pos : 0 < t)
    (growth_one : 1 < Λ) (R_pos : 0 < R) (factor_pos : 0 < factor)
    (factor_le_one : factor ≤ 1) :
    ∃ k : ℕ, (∀ n : ℕ, k = n + 1 → geometricReach t Λ n < R) ∧
      factor ^ k ≤ (Λ ^ 2 / (Λ - 1) * t / R) ^ (-Real.log factor / Real.log Λ) := by
  let size := Λ ^ 2 / (Λ - 1) * t
  have growth_pos := zero_lt_one.trans growth_one
  have size_pos : 0 < size := mul_pos (div_pos (pow_pos growth_pos _) (sub_pos.mpr growth_one)) t_pos
  by_cases small : size < R
  · obtain ⟨n, inside, rate⟩ :=
      exists_geometric_index size_pos small growth_one factor_pos factor_le_one
    refine ⟨n + 1, ?_, ?_⟩
    · intro j equal
      obtain rfl : n = j := Nat.succ.inj equal
      exact inside
    · rw [pow_succ]
      exact (le_div_iff₀ factor_pos).mp rate
  · refine ⟨0, by simp, ?_⟩
    change factor ^ (0 : ℕ) ≤ (size / R) ^ (-Real.log factor / Real.log Λ)
    rw [pow_zero, ← Real.one_rpow (-Real.log factor / Real.log Λ)]
    exact Real.rpow_le_rpow zero_le_one ((one_le_div R_pos).mpr (le_of_not_gt small))
      (div_nonneg (neg_nonneg.mpr (Real.log_nonpos factor_pos.le factor_le_one))
        (Real.log_pos growth_one).le)

end ScaleIndices

end Max.RemeshingMassTailGeometry

/-- info: 'Max.RemeshingMassTailGeometry.radialCellBound_of_infDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.radialCellBound_of_infDist_le

/-- info: 'Max.RemeshingMassTailGeometry.edge_not_mem_reach_of_observer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.edge_not_mem_reach_of_observer

/-- info: 'Max.RemeshingMassTailGeometry.edge_not_mem_reach_of_geometric_observer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.edge_not_mem_reach_of_geometric_observer

/-- info: 'Max.RemeshingMassTailGeometry.exists_saturated_scale_index' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.exists_saturated_scale_index

/-- info: 'Max.RemeshingMassTailGeometry.exists_radial_scale_index' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.exists_radial_scale_index

/-- info: 'Max.RemeshingMassTailGeometry.exists_geometric_scale_index' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassTailGeometry.exists_geometric_scale_index
