import Navier.Semantics.MovingComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Physical derivatives of bicubic graphs on affine-radius slabs.

Coefficients are real interpretations of the checker's local power basis.
Arithmetic correspondence and the weak PDE across a finite partition are separate.
-/

namespace Navier.Semantics.MovingReconstruction

noncomputable section

abbrev Coefficients := Fin 4 → Fin 4 → ℝ

def graph (c : Coefficients) (z eta : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * z ^ i.val * eta ^ j.val

def timeSlope (c : Coefficients) (z eta : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * i.val * z ^ (i.val - 1) * eta ^ j.val

def spaceSlope (c : Coefficients) (z eta : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * z ^ i.val * j.val * eta ^ (j.val - 1)

def curvature (c : Coefficients) (z eta : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * z ^ i.val * j.val * (j.val - 1 : ℕ) * eta ^ (j.val - 2)

theorem graph_path_derivative (c : Coefficients) {z eta : ℝ → ℝ} {t zdot edot : ℝ}
    (hz : HasDerivAt z zdot t) (he : HasDerivAt eta edot t) :
    HasDerivAt (fun u => graph c (z u) (eta u))
      (timeSlope c (z t) (eta t) * zdot + spaceSlope c (z t) (eta t) * edot) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 4) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 4) _ =>
      ((hz.pow i.val).const_mul (c i j)).mul (he.pow j.val)
  apply h.congr_deriv
  simp only [timeSlope, spaceSlope, Pi.pow_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem graph_space_derivative (c : Coefficients) (z eta : ℝ) :
    HasDerivAt (graph c z) (spaceSlope c z eta) eta := by
  simpa using graph_path_derivative c (hasDerivAt_const eta z) (hasDerivAt_id eta)

theorem spaceSlope_derivative (c : Coefficients) (z eta : ℝ) :
    HasDerivAt (spaceSlope c z) (curvature c z eta) eta := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 4) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 4) _ =>
      ((hasDerivAt_id eta).pow (j.val - 1)).const_mul (c i j * z ^ i.val * j.val)
  apply h.congr_deriv
  simp only [curvature, Nat.sub_sub, id_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Slab where
  startTime : ℝ
  duration : ℝ
  duration_pos : 0 < duration
  initialRadius : ℝ
  endRadius : ℝ
  outerRadius : ℝ
  initial_pos : 0 < initialRadius
  end_pos : 0 < endRadius
  initial_lt_outer : initialRadius < outerRadius
  end_lt_outer : endRadius < outerRadius

structure Patch where
  left : ℝ
  width : ℝ
  left_nonneg : 0 ≤ left
  width_pos : 0 < width
  right_le_one : left + width ≤ 1

namespace Slab

def localTime (s : Slab) (t : ℝ) : ℝ := (t - s.startTime) / s.duration

def radius (s : Slab) (z : ℝ) : ℝ := s.initialRadius + z * (s.endRadius - s.initialRadius)

def zero (s : Slab) (z : ℝ) : ℝ := s.radius z ^ 3 / 3

def length (s : Slab) (z : ℝ) : ℝ := s.outerRadius ^ 3 / 3 - s.zero z

def zeroRate (s : Slab) (z : ℝ) : ℝ := s.radius z ^ 2 * (s.endRadius - s.initialRadius)

theorem localTime_derivative (s : Slab) (t : ℝ) :
    HasDerivAt s.localTime (1 / s.duration) t := by
  exact ((hasDerivAt_id t).sub_const s.startTime).div_const s.duration

theorem zero_derivative (s : Slab) (z : ℝ) :
    HasDerivAt s.zero (s.zeroRate z) z :=
  MovingComparison.affine_radius_zero_derivative s.initialRadius
    (s.endRadius - s.initialRadius) z

theorem radius_bounds (s : Slab) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < s.radius z ∧ s.radius z < s.outerRadius := by
  have h0 := s.initial_pos
  have h1 := s.end_pos
  have ho0 := s.initial_lt_outer
  have ho1 := s.end_lt_outer
  unfold radius
  rcases le_total s.initialRadius s.endRadius with h | h
  · have ha := mul_nonneg hz.1 (sub_nonneg.mpr h)
    have hb := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith
  · have ha := mul_nonneg hz.1 (sub_nonneg.mpr h)
    have hb := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith

theorem length_pos (s : Slab) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < s.length z := by
  obtain ⟨hr, ho⟩ := s.radius_bounds hz
  have hc : s.radius z ^ 3 < s.outerRadius ^ 3 := by gcongr
  unfold length zero
  linarith

end Slab

def coordinate (s : Slab) (p : Patch) (t x : ℝ) : ℝ :=
  ((x - s.zero (s.localTime t)) / s.length (s.localTime t) - p.left) / p.width

def value (s : Slab) (p : Patch) (c : Coefficients) (t x : ℝ) : ℝ :=
  graph c (s.localTime t) (coordinate s p t x)

theorem coordinate_space_derivative (s : Slab) (p : Patch) (t x : ℝ) :
    HasDerivAt (coordinate s p t) (1 / (s.length (s.localTime t) * p.width)) x := by
  have h := ((((hasDerivAt_id x).sub_const (s.zero (s.localTime t))).div_const
    (s.length (s.localTime t))).sub_const p.left).div_const p.width
  convert! h using 1
  ring

theorem coordinate_time_derivative (s : Slab) (p : Patch) (t x : ℝ)
    (hl : s.length (s.localTime t) ≠ 0) :
    HasDerivAt (fun u => coordinate s p u x)
      (-s.zeroRate (s.localTime t) / s.duration *
        (1 - (x - s.zero (s.localTime t)) / s.length (s.localTime t)) /
          (s.length (s.localTime t) * p.width)) t := by
  have hb := (s.zero_derivative (s.localTime t)).comp t (s.localTime_derivative t)
  have h := (((hb.const_sub x).div
    (hb.const_sub (s.outerRadius ^ 3 / 3)) hl).sub_const p.left).div_const p.width
  apply h.congr_deriv
  change (-(s.zeroRate (s.localTime t) * (1 / s.duration)) * s.length (s.localTime t) -
    (x - s.zero (s.localTime t)) * -(s.zeroRate (s.localTime t) * (1 / s.duration))) /
    s.length (s.localTime t) ^ 2 / p.width = _
  field_simp
  ring

theorem value_space_derivative (s : Slab) (p : Patch) (c : Coefficients) (t x : ℝ) :
    HasDerivAt (value s p c t)
      (spaceSlope c (s.localTime t) (coordinate s p t x) /
        (s.length (s.localTime t) * p.width)) x := by
  convert! (graph_space_derivative c (s.localTime t) (coordinate s p t x)).comp x
    (coordinate_space_derivative s p t x) using 1
  ring

theorem value_second_space_derivative (s : Slab) (p : Patch) (c : Coefficients) (t x : ℝ) :
    HasDerivAt (deriv (value s p c t))
      (curvature c (s.localTime t) (coordinate s p t x) /
        (s.length (s.localTime t) * p.width) ^ 2) x := by
  have heq : deriv (value s p c t) = fun y =>
      spaceSlope c (s.localTime t) (coordinate s p t y) /
        (s.length (s.localTime t) * p.width) :=
    funext fun y => (value_space_derivative s p c t y).deriv
  rw [heq]
  have h := ((spaceSlope_derivative c (s.localTime t) (coordinate s p t x)).comp x
    (coordinate_space_derivative s p t x)).div_const (s.length (s.localTime t) * p.width)
  apply h.congr_deriv
  ring

theorem value_time_derivative (s : Slab) (p : Patch) (c : Coefficients) (t x : ℝ)
    (hl : s.length (s.localTime t) ≠ 0) :
    HasDerivAt (fun u => value s p c u x)
      (timeSlope c (s.localTime t) (coordinate s p t x) / s.duration -
        s.zeroRate (s.localTime t) / s.duration *
          (1 - (x - s.zero (s.localTime t)) / s.length (s.localTime t)) /
          (s.length (s.localTime t) * p.width) *
            spaceSlope c (s.localTime t) (coordinate s p t x)) t := by
  have h := graph_path_derivative c (s.localTime_derivative t)
    (coordinate_time_derivative s p t x hl)
  apply h.congr_deriv
  ring

def position (s : Slab) (p : Patch) (t eta : ℝ) : ℝ :=
  s.zero (s.localTime t) + s.length (s.localTime t) * (p.left + p.width * eta)

theorem position_bounds (s : Slab) (p : Patch) (t eta : ℝ)
    (ht : s.localTime t ∈ Set.Icc (0 : ℝ) 1) (he : eta ∈ Set.Icc (0 : ℝ) 1) :
    position s p t eta ∈ Set.Icc (s.zero (s.localTime t)) (s.outerRadius ^ 3 / 3) := by
  have hl := s.length_pos ht
  have h0 : 0 ≤ p.left + p.width * eta :=
    add_nonneg p.left_nonneg (mul_nonneg p.width_pos.le he.1)
  have h1 : p.left + p.width * eta ≤ 1 := by
    nlinarith [p.right_le_one, mul_nonneg p.width_pos.le (sub_nonneg.mpr he.2)]
  have lower := mul_nonneg hl.le h0
  have upper := mul_nonneg hl.le (sub_nonneg.mpr h1)
  unfold position Slab.length
  dsimp [Slab.length] at lower upper
  constructor <;> nlinarith

theorem position_outer_form (s : Slab) (p : Patch) (t eta : ℝ) :
    position s p t eta = s.outerRadius ^ 3 / 3 -
      s.length (s.localTime t) * (1 - (p.left + p.width * eta)) := by
  unfold position Slab.length
  ring

theorem coordinate_position (s : Slab) (p : Patch) (t eta : ℝ)
    (hl : s.length (s.localTime t) ≠ 0) :
    coordinate s p t (position s p t eta) = eta := by
  unfold coordinate position
  have hw := ne_of_gt p.width_pos
  field_simp
  ring

theorem value_position (s : Slab) (p : Patch) (c : Coefficients) (t eta : ℝ)
    (hl : s.length (s.localTime t) ≠ 0) :
    value s p c t (position s p t eta) = graph c (s.localTime t) eta := by
  unfold value
  rw [coordinate_position s p t eta hl]

theorem bulk_identity (s : Slab) (p : Patch) (c : Coefficients) (t x coefficient : ℝ)
    (ht : s.localTime t ∈ Set.Icc (0 : ℝ) 1) :
    MovingComparison.clearedBulk (s.length (s.localTime t)) p.width s.duration
      (s.zeroRate (s.localTime t))
      ((x - s.zero (s.localTime t)) / s.length (s.localTime t)) coefficient
      (timeSlope c (s.localTime t) (coordinate s p t x))
      (spaceSlope c (s.localTime t) (coordinate s p t x))
      (curvature c (s.localTime t) (coordinate s p t x)) =
    s.duration * (s.length (s.localTime t) * p.width) ^ 2 *
      (deriv (fun u => value s p c u x) t - coefficient * deriv (deriv (value s p c t)) x) := by
  have hl := ne_of_gt (s.length_pos ht)
  rw [(value_time_derivative s p c t x hl).deriv,
    (value_second_space_derivative s p c t x).deriv]
  rw [MovingComparison.cleared_bulk_eq _ _ _ _ _ _ _ _ _ hl
    (ne_of_gt p.width_pos) (ne_of_gt s.duration_pos)]
  unfold MovingComparison.bulkResidual
  ring

theorem zero_physical_derivative (s : Slab) (t : ℝ) :
    HasDerivAt (fun u => s.zero (s.localTime u))
      (s.radius (s.localTime t) ^ 2 * (s.endRadius - s.initialRadius) / s.duration) t := by
  convert! (s.zero_derivative (s.localTime t)).comp t (s.localTime_derivative t) using 1
  simp only [Slab.zeroRate]
  ring

theorem coordinate_zero (s : Slab) (p : Patch) (t : ℝ) (hp : p.left = 0) :
    coordinate s p t (s.zero (s.localTime t)) = 0 := by
  simp [coordinate, hp]

theorem graph_zero (s : Slab) (p : Patch) (c : Coefficients)
    (hp : p.left = 0) (hc : ∀ z, graph c z 0 = 0) (t : ℝ) :
    value s p c t (s.zero (s.localTime t)) = 0 := by
  simp [value, coordinate_zero s p t hp, hc]

theorem kinetic_identity (s : Slab) (p : Patch) (c : Coefficients)
    (t epsilon kappa floor : ℝ) (ht : s.localTime t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p.left = 0)
    (hs : floor * (s.length (s.localTime t) * p.width) ≤ spaceSlope c (s.localTime t) 0) :
    MovingComparison.clearedKinetic (s.length (s.localTime t)) p.width s.duration
      (s.endRadius - s.initialRadius) epsilon kappa (spaceSlope c (s.localTime t) 0) floor =
    (s.duration * s.length (s.localTime t) * p.width / s.radius (s.localTime t) ^ 2) *
      (deriv (fun u => s.zero (s.localTime u)) t +
        epsilon * kappa * s.radius (s.localTime t) ^ 2 *
          max (deriv (value s p c t) (s.zero (s.localTime t)) - floor) 0) := by
  rw [(zero_physical_derivative s t).deriv,
    (value_space_derivative s p c t (s.zero (s.localTime t))).deriv,
    coordinate_zero s p t hp]
  exact MovingComparison.cleared_kinetic_eq _ _ _ _ _ _ _ _ _ (s.length_pos ht)
    p.width_pos (ne_of_gt s.duration_pos) (ne_of_gt (s.radius_bounds ht).1) hs

end
end Navier.Semantics.MovingReconstruction

/-- info: 'Navier.Semantics.MovingReconstruction.graph_path_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.graph_path_derivative

/-- info: 'Navier.Semantics.MovingReconstruction.value_time_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.value_time_derivative

/-- info: 'Navier.Semantics.MovingReconstruction.value_second_space_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.value_second_space_derivative

/-- info: 'Navier.Semantics.MovingReconstruction.bulk_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.bulk_identity

/-- info: 'Navier.Semantics.MovingReconstruction.kinetic_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.kinetic_identity

/-- info: 'Navier.Semantics.MovingReconstruction.position_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.position_bounds
