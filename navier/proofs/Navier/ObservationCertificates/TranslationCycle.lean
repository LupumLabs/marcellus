import Navier.ObservationCertificates.TranslationOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases

/-! Simultaneously minimizing translation errors on a finite closed sequence of snapshots.

Each nonzero overlap transports a preferred phase from one vertex to the next.
The product around the cycle decides whether all edge minima can be attained.
For an inconsistent cycle, the sum of excess squared errors admits two-sided
bounds using the principal argument of the oriented overlap product. -/

namespace Navier.ObservationCertificates.TranslationOrbit

open scoped ComplexConjugate

noncomputable section

private theorem overlap_rotate_left (p : Circle) (z w : Amplitudes) :
    overlap (rotate p z) w = (p : ℂ) * overlap z w := by
  simp only [overlap, rotate]
  ring

/-- The oriented overlap is its magnitude times its preferred relative phase. -/
theorem overlap_polar (z w : Amplitudes) :
    (‖overlap z w‖ : ℂ) * (aligningPhase z w : ℂ) = overlap z w :=
  Complex.norm_mul_exp_arg_mul_I _

/-- Excess above the edge minimum is the overlap magnitude times the squared
chord between the phase transported from the source and the target phase. -/
theorem edge_excess (z w : Amplitudes) (p q : Circle) :
    squaredError (rotate p z) (rotate q w) - orbitSquared z w =
      ‖overlap z w‖ * ‖((p * aligningPhase z w : Circle) : ℂ) - q‖ ^ 2 := by
  rw [squaredError_rotate, energy_rotate, overlap_rotate_left, orbitSquared,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Circle.normSq_coe, Circle.normSq_coe]
  have h : (p : ℂ) * overlap z w * conj (q : ℂ) =
      (‖overlap z w‖ : ℂ) * (↑(p * aligningPhase z w : Circle) * conj (q : ℂ)) := by
    calc
      _ = (p : ℂ) * ((‖overlap z w‖ : ℂ) * aligningPhase z w) * conj (q : ℂ) :=
        congrArg (fun u : ℂ => (p : ℂ) * u * conj (q : ℂ)) (overlap_polar z w).symm
      _ = _ := by rw [Circle.coe_mul]; ring
  rw [h, Complex.re_ofReal_mul]
  ring

/-- Nonzero overlaps fix the relative phase uniquely. A zero overlap permits
every pair of endpoint phases. -/
theorem edge_optimal_iff (z w : Amplitudes) (p q : Circle) :
    squaredError (rotate p z) (rotate q w) = orbitSquared z w ↔
      overlap z w = 0 ∨ p * aligningPhase z w = q := by
  rw [← sub_eq_zero, edge_excess, mul_eq_zero]
  simp [sub_eq_zero, ← Circle.coe_inj]

/-- A closed sequence has edges `i → i + 1` for `i < length`.
Only snapshots from `0` through `length` participate. -/
structure SnapshotCycle where
  length : ℕ
  vertex : ℕ → Amplitudes
  closed : vertex length = vertex 0

namespace SnapshotCycle

def edge (C : SnapshotCycle) (i : ℕ) : ℂ := overlap (C.vertex i) (C.vertex (i + 1))

def phase (C : SnapshotCycle) (i : ℕ) : Circle :=
  aligningPhase (C.vertex i) (C.vertex (i + 1))

def overlapProduct (C : SnapshotCycle) : ℂ := ∏ i ∈ Finset.range C.length, C.edge i

/-- The product around the oriented cycle of the unit overlap phases.
At a zero overlap the individual phase convention is one. -/
def holonomy (C : SnapshotCycle) : Circle := ∏ i ∈ Finset.range C.length, C.phase i

/-- The endpoints use the same phase for the repeated initial snapshot, and
every rotated pair realizes its individual orbit minimum. -/
def MinimizesEdges (C : SnapshotCycle) (p : ℕ → Circle) : Prop :=
  p C.length = p 0 ∧ ∀ i < C.length,
    squaredError (rotate (p i) (C.vertex i)) (rotate (p (i + 1)) (C.vertex (i + 1))) =
      orbitSquared (C.vertex i) (C.vertex (i + 1))

private theorem transport_product (p a : ℕ → Circle) (n : ℕ)
    (h : ∀ i < n, p i * a i = p (i + 1)) :
    p 0 * (∏ i ∈ Finset.range n, a i) = p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

private theorem realize_transport (C : SnapshotCycle) (a : ℕ → Circle)
    (hprod : ∏ i ∈ Finset.range C.length, a i = 1)
    (h : ∀ i < C.length, C.edge i = 0 ∨ a i = C.phase i) :
    ∃ p, C.MinimizesEdges p := by
  let p (j : ℕ) := ∏ i ∈ Finset.range j, a i
  refine ⟨p, ?_, ?_⟩
  · simpa [p] using hprod
  · intro i hi
    apply (edge_optimal_iff ..).2
    rcases h i hi with hz | ha
    · exact Or.inl hz
    · exact Or.inr (by simp [p, Finset.prod_range_succ, ha, phase])

/-- Nonzero edges simultaneously attain their individual minima exactly when
their normalized oriented overlaps multiply to one around the cycle. -/
theorem feasible_iff_holonomy (C : SnapshotCycle) (hn : ∀ i < C.length, C.edge i ≠ 0) :
    (∃ p, C.MinimizesEdges p) ↔ C.holonomy = 1 := by
  constructor
  · rintro ⟨p, hp, hedges⟩
    have h := transport_product p C.phase C.length fun i hi =>
      ((edge_optimal_iff ..).1 (hedges i hi)).resolve_left (hn i hi)
    rw [hp] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  · intro h
    exact C.realize_transport C.phase h fun _ _ => Or.inr rfl

/-- Multiplying the edge polar decompositions gives the polar decomposition of
the oriented cycle product. This identity also holds when an overlap is zero. -/
theorem overlapProduct_polar (C : SnapshotCycle) :
    (‖C.overlapProduct‖ : ℂ) * (C.holonomy : ℂ) = C.overlapProduct := by
  change (‖∏ i ∈ Finset.range C.length, C.edge i‖ : ℂ) *
      Circle.coeHom (∏ i ∈ Finset.range C.length, C.phase i) = _
  rw [norm_prod, Complex.ofReal_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => overlap_polar _ _

theorem overlapProduct_ne_zero (C : SnapshotCycle) (hn : ∀ i < C.length, C.edge i ≠ 0) :
    C.overlapProduct ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => hn i (Finset.mem_range.mp hi)

/-- For nonzero overlaps the holonomy is the normalized raw product. -/
theorem holonomy_eq_normalized (C : SnapshotCycle) (hn : ∀ i < C.length, C.edge i ≠ 0) :
    (C.holonomy : ℂ) = C.overlapProduct / (‖C.overlapProduct‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (C.overlapProduct_ne_zero hn)))).2
  rw [mul_comm, C.overlapProduct_polar]

/-- A zero-overlap edge can absorb the whole mismatch of transported phases. Thus all edges of a single such cycle can attain their minima. -/
theorem feasible_of_zero_edge (C : SnapshotCycle) {j : ℕ} (hj : j < C.length)
    (hz : C.edge j = 0) : ∃ p, C.MinimizesEdges p := by
  let a (i : ℕ) := C.phase i * (if i = j then C.holonomy⁻¹ else 1)
  apply C.realize_transport a
  · simp only [a, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_range.mpr hj)]
    exact mul_inv_cancel _
  · intro i _
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hz)
    · exact Or.inr (by simp [a, hij])

/-- The raw overlap product is a nonnegative real exactly when consistent
edgewise optima exist. Its zero case includes every cycle with a zero edge. -/
theorem feasible_iff_overlapProduct (C : SnapshotCycle) :
    (∃ p, C.MinimizesEdges p) ↔ C.overlapProduct = (‖C.overlapProduct‖ : ℂ) := by
  by_cases hn : ∀ i < C.length, C.edge i ≠ 0
  · have hp := C.overlapProduct_ne_zero hn
    have hw : (‖C.overlapProduct‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
    rw [C.feasible_iff_holonomy hn]
    constructor
    · intro h
      simpa [h] using C.overlapProduct_polar.symm
    · intro h
      apply Circle.coe_eq_one.mp
      apply mul_left_cancel₀ hw
      rw [C.overlapProduct_polar, mul_one]
      exact h
  · push Not at hn
    obtain ⟨j, hj, hz⟩ := hn
    have hp : C.overlapProduct = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hj) hz
    simp [hp, C.feasible_of_zero_edge hj hz]

/-- Total excess over the sum of the edgewise orbit minima. -/
def totalExcess (C : SnapshotCycle) (p : ℕ → Circle) : ℝ :=
  ∑ i ∈ Finset.range C.length,
    (squaredError (rotate (p i) (C.vertex i)) (rotate (p (i + 1)) (C.vertex (i + 1))) -
      orbitSquared (C.vertex i) (C.vertex (i + 1)))

/-- The sum of inverse overlap magnitudes, for a cycle with nonzero overlaps. -/
def inverseWeightSum (C : SnapshotCycle) : ℝ :=
  ∑ i ∈ Finset.range C.length, ‖C.edge i‖⁻¹

/-- Edgewise phase left over after the two vertex phases have been chosen. -/
def residual (C : SnapshotCycle) (p : ℕ → Circle) (i : ℕ) : Circle :=
  C.phase i / (p (i + 1) / p i)

theorem totalExcess_eq (C : SnapshotCycle) (p : ℕ → Circle) :
    C.totalExcess p = ∑ i ∈ Finset.range C.length,
      ‖C.edge i‖ * ‖(C.residual p i : ℂ) - 1‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [edge_excess]
  have h : p i * C.phase i = C.residual p i * p (i + 1) := by
    simp [residual, div_div_eq_mul_div, mul_comm]
  have he : ((p i * C.phase i : Circle) : ℂ) - p (i + 1) =
      ((C.residual p i : ℂ) - 1) * p (i + 1) := by
    rw [h, Circle.coe_mul]
    ring
  change ‖C.edge i‖ * ‖((p i * C.phase i : Circle) : ℂ) - p (i + 1)‖ ^ 2 = _
  rw [he, norm_mul, Circle.norm_coe, mul_one]

private theorem step_product (p : ℕ → Circle) (n : ℕ) :
    ∏ i ∈ Finset.range n, (p (i + 1) / p i) = p n / p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The product of residual phases is fixed by the cycle, independently of
the chosen periodic sequence of vertex phases. -/
theorem residual_product (C : SnapshotCycle) (p : ℕ → Circle) (hp : p C.length = p 0) :
    ∏ i ∈ Finset.range C.length, C.residual p i = C.holonomy := by
  simp only [residual]
  rw [Finset.prod_div_distrib, step_product, hp, div_self', div_one]
  rfl

/-- Conversely, prescribing residuals with the required product realizes
them by a periodic sequence of vertex phases. -/
theorem realize_residuals (C : SnapshotCycle) (r : ℕ → Circle)
    (hr : ∏ i ∈ Finset.range C.length, r i = C.holonomy) :
    ∃ p : ℕ → Circle, p C.length = p 0 ∧ ∀ i, C.residual p i = r i := by
  let p (j : ℕ) := ∏ i ∈ Finset.range j, (C.phase i / r i)
  refine ⟨p, ?_, ?_⟩
  · simp only [p, Finset.range_zero, Finset.prod_empty]
    rw [Finset.prod_div_distrib, hr]
    exact div_self' _
  · intro i
    simp only [p, residual, Finset.prod_range_succ, mul_div_cancel_left, div_div_cancel]

private theorem product_chord_le_sum (r : ℕ → Circle) (n : ℕ) :
    ‖((∏ i ∈ Finset.range n, r i : Circle) : ℂ) - 1‖ ≤
      ∑ i ∈ Finset.range n, ‖(r i : ℂ) - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a : Circle := ∏ i ∈ Finset.range n, r i
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Circle.coe_mul]
    calc
      ‖(a : ℂ) * r n - 1‖ = ‖((a : ℂ) - 1) * r n + ((r n : ℂ) - 1)‖ := by congr 1; ring
      _ ≤ ‖((a : ℂ) - 1) * r n‖ + ‖(r n : ℂ) - 1‖ := norm_add_le _ _
      _ = ‖(a : ℂ) - 1‖ + ‖(r n : ℂ) - 1‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      _ ≤ _ := add_le_add ih le_rfl

/-- A chordal obstruction for every periodic phase assignment on one cycle. -/
theorem chordal_lower_bound (C : SnapshotCycle)
    (hn : ∀ i < C.length, C.edge i ≠ 0) (p : ℕ → Circle) (hp : p C.length = p 0) :
    ‖(C.holonomy : ℂ) - 1‖ ^ 2 / C.inverseWeightSum ≤ C.totalExcess p := by
  let d (i : ℕ) := ‖(C.residual p i : ℂ) - 1‖
  have hc := product_chord_le_sum (C.residual p) C.length
  rw [C.residual_product p hp] at hc
  have hw : ∀ i ∈ Finset.range C.length, 0 < ‖C.edge i‖⁻¹ :=
    fun i hi => inv_pos.mpr (norm_pos_iff.mpr (hn i (Finset.mem_range.mp hi)))
  have hs : 0 ≤ C.inverseWeightSum := Finset.sum_nonneg fun i hi => (hw i hi).le
  calc
    _ ≤ (∑ i ∈ Finset.range C.length, d i) ^ 2 / C.inverseWeightSum :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) hs
    _ ≤ _ := by
      simpa only [inverseWeightSum, d, totalExcess_eq, div_inv_eq_mul, mul_comm] using
        (Finset.sq_sum_div_le_sum_sq_div (Finset.range C.length) d hw)

private theorem arg_overlapProduct (C : SnapshotCycle) (hn : ∀ i < C.length, C.edge i ≠ 0) :
    C.overlapProduct.arg = (C.holonomy : ℂ).arg := by
  exact (congrArg Complex.arg C.overlapProduct_polar).symm.trans
    (Complex.arg_real_mul _ (norm_pos_iff.mpr (C.overlapProduct_ne_zero hn)))

private theorem angle_chord (u : Circle) :
    2 / Real.pi * |(u : ℂ).arg| ≤ ‖(u : ℂ) - 1‖ := by
  let t := (u : ℂ).arg
  have hc : ‖(u : ℂ) - 1‖ = 2 * |Real.sin (t / 2)| := by
    calc
      _ = ‖((Circle.exp t : Circle) : ℂ) - 1‖ :=
        congrArg (fun a : Circle => ‖(a : ℂ) - 1‖) (Circle.exp_arg u).symm
      _ = _ := by rw [Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
                       Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hπ : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have h := Real.mul_abs_le_abs_sin hπ
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [hc]
  change 2 / Real.pi * |t| ≤ _
  linarith

/-- The principal angle of the raw oriented overlap product bounds the excess
from below after weighting by the reciprocal overlap magnitudes. -/
theorem angle_lower_bound (C : SnapshotCycle)
    (hn : ∀ i < C.length, C.edge i ≠ 0) (p : ℕ → Circle) (hp : p C.length = p 0) :
    (4 / Real.pi ^ 2) * C.overlapProduct.arg ^ 2 / C.inverseWeightSum ≤ C.totalExcess p := by
  apply le_trans _ (C.chordal_lower_bound hn p hp)
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))
  rw [C.arg_overlapProduct hn]
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _))
    (angle_chord C.holonomy) 2
  simpa only [mul_pow, div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

private theorem exp_sum (d : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, Circle.exp (d i) = Circle.exp (∑ i ∈ Finset.range n, d i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, Circle.exp_add]

private theorem exp_chord_sq (x : ℝ) : ‖((Circle.exp x : Circle) : ℂ) - 1‖ ^ 2 ≤ x ^ 2 := by
  have h : ‖((Circle.exp x : Circle) : ℂ) - 1‖ ≤ |x| := by
    rw [Circle.coe_exp, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Distributing the principal angle inversely to each edge's weight gives an
explicitly attainable upper bound for the excess on a single cycle. -/
theorem exists_angle_upper_bound (C : SnapshotCycle) (hL : 0 < C.length)
    (hn : ∀ i < C.length, C.edge i ≠ 0) :
    ∃ p : ℕ → Circle, p C.length = p 0 ∧
      C.totalExcess p ≤ C.overlapProduct.arg ^ 2 / C.inverseWeightSum := by
  let t := C.overlapProduct.arg
  let S := C.inverseWeightSum
  let d (i : ℕ) := (t / S) * ‖C.edge i‖⁻¹
  have hS : 0 < S := by
    apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr hL.ne')
    exact fun i hi => inv_pos.mpr (norm_pos_iff.mpr (hn i (Finset.mem_range.mp hi)))
  have sum_d : ∑ i ∈ Finset.range C.length, d i = t := by
    simp only [d, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hS.ne'
  have hprod : ∏ i ∈ Finset.range C.length, Circle.exp (d i) = C.holonomy := by
    rw [exp_sum, sum_d, show t = (C.holonomy : ℂ).arg from C.arg_overlapProduct hn, Circle.exp_arg]
  obtain ⟨p, hp, hr⟩ := C.realize_residuals (fun i => Circle.exp (d i)) hprod
  refine ⟨p, hp, ?_⟩
  rw [C.totalExcess_eq]
  calc
    _ ≤ ∑ i ∈ Finset.range C.length, ‖C.edge i‖ * d i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hr]
      exact mul_le_mul_of_nonneg_left (exp_chord_sq _) (norm_nonneg _)
    _ = ∑ i ∈ Finset.range C.length, (t / S) ^ 2 * ‖C.edge i‖⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hw := norm_ne_zero_iff.mpr (hn i (Finset.mem_range.mp hi))
      dsimp only [d]
      rw [mul_pow]
      field_simp
    _ = (t / S) ^ 2 * S := (Finset.mul_sum ..).symm
    _ = _ := by change (t / S) ^ 2 * S = t ^ 2 / S; field_simp

/-- The continuous finite sum attains its minimum over periodic phase assignments. -/
theorem exists_minimizer (C : SnapshotCycle) :
    ∃ p : ℕ → Circle, p C.length = p 0 ∧
      ∀ q : ℕ → Circle, q C.length = q 0 → C.totalExcess p ≤ C.totalExcess q := by
  let P : Set (ℕ → Circle) := {p | p C.length = p 0}
  have hP : IsCompact P :=
    (isClosed_eq (continuous_apply (A := fun _ : ℕ => Circle) C.length) (continuous_apply 0)).isCompact
  have hc : Continuous C.totalExcess := by
    have cr (i : ℕ) : Continuous fun p : ℕ → Circle => (C.residual p i : ℂ) := by
      have cu : Continuous fun p : ℕ → Circle => C.residual p i :=
        (continuous_const (y := C.phase i)).div' ((continuous_apply (i + 1)).div' (continuous_apply i))
      exact continuous_subtype_val.comp cu
    rw [funext (C.totalExcess_eq)]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((cr i).sub continuous_const).norm.pow 2)
  obtain ⟨p, hp, hmin⟩ := hP.exists_isMinOn (show P.Nonempty from ⟨fun _ => 1, rfl⟩) hc.continuousOn
  exact ⟨p, hp, fun q hq => hmin hq⟩

/-- On a nonempty cycle with nonzero overlaps, the actual minimum total excess
lies between the two principal-angle estimates. -/
theorem minimum_totalExcess_bounds (C : SnapshotCycle) (hL : 0 < C.length)
    (hn : ∀ i < C.length, C.edge i ≠ 0) :
    ∃ p : ℕ → Circle, p C.length = p 0 ∧
      (∀ q : ℕ → Circle, q C.length = q 0 → C.totalExcess p ≤ C.totalExcess q) ∧
      (4 / Real.pi ^ 2) * C.overlapProduct.arg ^ 2 / C.inverseWeightSum ≤ C.totalExcess p ∧
      C.totalExcess p ≤ C.overlapProduct.arg ^ 2 / C.inverseWeightSum := by
  obtain ⟨p, hp, hmin⟩ := C.exists_minimizer
  obtain ⟨q, hq, hu⟩ := C.exists_angle_upper_bound hL hn
  exact ⟨p, hp, hmin, C.angle_lower_bound hn p hp, (hmin q hq).trans hu⟩

/-- The triangle follows the indicated three snapshots in order, then closes
at the first snapshot. -/
def triangle (x y z : Amplitudes) : SnapshotCycle where
  length := 3
  vertex
    | 1 => y
    | 2 => z
    | _ => x
  closed := rfl

theorem triangle_overlapProduct (x y z : Amplitudes) :
    (triangle x y z).overlapProduct = overlap x y * overlap y z * overlap z x := by
  simp [overlapProduct, Finset.prod_range_succ, triangle, edge]

/-- All three overlaps are nonzero, but the oriented product has nonzero
imaginary part, obstructing simultaneous alignment. -/
theorem frustrated_triangle :
    let C := triangle (1, 0) (1, 1) (1, Complex.I)
    C.overlapProduct = 1 - Complex.I ∧ ¬ ∃ p, C.MinimizesEdges p := by
  dsimp only
  have hp : (triangle (1, 0) (1, 1) (1, Complex.I)).overlapProduct = 1 - Complex.I := by
    simp [triangle_overlapProduct, overlap, sub_eq_add_neg]
  refine ⟨hp, ?_⟩
  rw [feasible_iff_overlapProduct, hp]
  intro h
  have := congrArg Complex.im h
  norm_num at this

private def minusI : Circle :=
  ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Vertex phases for the positive control, in order `1, -i, -1`, then `1`. -/
def controlPhase : ℕ → Circle
  | 1 => minusI
  | 2 => -1
  | _ => 1

theorem controlPhase_values :
    ((controlPhase 0 : ℂ), (controlPhase 1 : ℂ), (controlPhase 2 : ℂ)) =
      ((1 : ℂ), -Complex.I, (-1 : ℂ)) := rfl

/-- The second triangle has oriented product three and the displayed phases
attain every squared edge minimum. -/
theorem compatible_triangle :
    let C := triangle (1, 0) (Complex.I, Complex.I) (-1, -2)
    C.overlapProduct = 3 ∧ C.MinimizesEdges controlPhase := by
  dsimp only
  have h₀ : overlap (1, 0) (Complex.I, Complex.I) = -Complex.I := by simp [overlap]
  have h₁ : overlap (Complex.I, Complex.I) (-1, -2) = -3 * Complex.I := by
    apply Complex.ext <;> norm_num [overlap, Complex.mul_re, Complex.mul_im]
  have h₂ : overlap (-1, -2) (1, 0) = -1 := by simp [overlap]
  constructor
  · rw [triangle_overlapProduct, h₀, h₁, h₂]
    linear_combination (-3 : ℂ) * Complex.I_sq
  · refine ⟨rfl, ?_⟩
    intro i hi
    change i < 3 at hi
    interval_cases i <;>
      norm_num [triangle, controlPhase, minusI, squaredError, rotate, orbitSquared,
        energy, h₀, h₁, h₂, Complex.normSq_add, Complex.normSq_sub, Complex.norm_mul]

end SnapshotCycle

end

end Navier.ObservationCertificates.TranslationOrbit
