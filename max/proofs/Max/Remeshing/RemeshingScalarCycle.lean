import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Scalar Whitney residuals on a cycle of triangles about one interior vertex.
The origin is the common vertex. The final sector may carry the split detail mean,
so tangential matching is imposed only between successive source-free sectors. -/

namespace Max.RemeshingScalarCycle

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Finset

set_option autoImplicit false

noncomputable section

def det (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Cyclic moments on the oriented edges `0 → u`, `u → v`, and `v → 0`. -/
def sectorMoments (a : ℝ) (u v z : Point) : Fin 3 → ℝ :=
  ![a / 6 * (2 * det z v - det z u), -(a / 6) * (det z u + det z v),
    a / 6 * (2 * det z u - det z v)]

/-- Each polynomial row is the Whitney integral of a constant residual:
area times the material and the indicated barycentric-gradient difference, divided by three. -/
theorem sectorMoments_whitney (a : ℝ) (u v z : Point) (ccw : 0 < det u v) :
    let gu : Point := (v.2 / det u v, -v.1 / det u v)
    let gv : Point := (-u.2 / det u v, u.1 / det u v)
    let go := -(gu + gv)
    sectorMoments a u v z = fun e =>
      (det u v / 2) / 3 * a * dot z (![gu - go, gv - gu, go - gv] e) := by
  dsimp only
  funext e
  fin_cases e <;>
    simp [sectorMoments, dot, Matrix.cons_val_two] <;>
    field_simp [ne_of_gt ccw] <;> simp [det] <;> ring

/-- The zero outer moment fixes the direction, and either radial moment fixes its length. -/
theorem sectorMoments_inverse {a l r : ℝ} {u v z : Point}
    (mat : 0 < a) (ccw : 0 < det u v)
    (rows : sectorMoments a u v z = ![l, 0, r]) :
    r = -l ∧ z = (2 * l / (a * det u v)) • (u + v) := by
  have h₀ := congrFun rows 0
  have h₁ := congrFun rows 1
  have h₂ := congrFun rows 2
  change a / 6 * (2 * det z v - det z u) = l at h₀
  change -(a / 6) * (det z u + det z v) = 0 at h₁
  change a / 6 * (2 * det z u - det z v) = r at h₂
  have hv : a * det z v = 2 * l := by linear_combination 2 * h₀ - 2 * h₁
  have hu : a * det z u = -(2 * l) := by linear_combination -2 * h₀ - 4 * h₁
  refine ⟨by linear_combination -h₀ - h₁ - h₂, ?_⟩
  apply Prod.ext
  · change z.1 = 2 * l / (a * det u v) * (u.1 + v.1)
    field_simp [mat.ne', ccw.ne']
    simp only [det] at hu hv ⊢
    linear_combination u.1 * hv - v.1 * hu
  · change z.2 = 2 * l / (a * det u v) * (u.2 + v.2)
    field_simp [mat.ne', ccw.ne']
    simp only [det] at hu hv ⊢
    linear_combination u.2 * hv - v.2 * hu

private theorem dot_self_pos {z : Point} (hn : z ≠ 0) : 0 < dot z z := by
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun h => hn (Prod.ext hx h)
    simpa [dot, hx, ← sq] using sq_pos_of_ne_zero hy
  · dsimp [dot]
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg z.2]

private theorem first_ne_zero {u v : Point} (ccw : 0 < det u v) : u ≠ 0 := by
  rintro rfl
  simp [det] at ccw

private theorem second_ne_zero {u v : Point} (ccw : 0 < det u v) : v ≠ 0 := by
  rintro rfl
  simp [det] at ccw

private theorem median_ne_zero {u v : Point} (ccw : 0 < det u v) : u + v ≠ 0 := by
  intro h
  have h' := eq_neg_of_add_eq_zero_left h
  rw [h'] at ccw
  simp [det, mul_comm] at ccw

/-- The apex angle of the two rays, written with the Cartesian inner product. -/
def sectorAngle (u v : Point) : ℝ :=
  Real.arccos (dot u v / Real.sqrt (dot u u * dot v v))

theorem sectorAngle_nonobtuse {u v : Point} (ccw : 0 < det u v) :
    sectorAngle u v ≤ Real.pi / 2 ↔ 0 ≤ dot u v := by
  have hp := Real.sqrt_pos.2 (mul_pos (dot_self_pos (first_ne_zero ccw))
    (dot_self_pos (second_ne_zero ccw)))
  rw [sectorAngle, Real.arccos_le_pi_div_two, le_div_iff₀ hp, zero_mul]

/-- In a source-free two-moment sector, a nonobtuse apex makes both cyclic
moment times cyclic tangential trace products strictly positive. The second radial
edge is oriented toward the apex. -/
theorem nonobtuse_radial_products {a l r : ℝ} {u v z : Point} (mat : 0 < a)
    (ccw : 0 < det u v) (rows : sectorMoments a u v z = ![l, 0, r])
    (active : l ≠ 0) (nonobtuse : 0 ≤ dot u v) :
    0 < l * dot z u ∧ 0 < r * (-dot z v) := by
  obtain ⟨rfl, rfl⟩ := sectorMoments_inverse mat ccw rows
  have pos : 0 < l * (2 * l / (a * det u v)) := by
    rw [← mul_div_assoc]
    exact div_pos (by nlinarith [sq_pos_of_ne_zero active]) (mul_pos mat ccw)
  have hu := dot_self_pos (first_ne_zero ccw)
  have hv := dot_self_pos (second_ne_zero ccw)
  have left : 0 < dot (u + v) u := by dsimp [dot] at *; nlinarith
  have right : 0 < dot (u + v) v := by dsimp [dot] at *; nlinarith
  constructor
  · calc
      0 < (l * (2 * l / (a * det u v))) * dot (u + v) u := mul_pos pos left
      _ = l * dot ((2 * l / (a * det u v)) • (u + v)) u := by dsimp [dot]; ring
  · calc
      0 < (l * (2 * l / (a * det u v))) * dot (u + v) v := mul_pos pos right
      _ = -l * (-dot ((2 * l / (a * det u v)) • (u + v)) v) := by dsimp [dot]; ring

/-- Matching cyclic moments and opposite cyclic traces exclude two strictly
positive local products at a shared edge. The conclusion does not depend on
which endpoint each incident triangle uses as its degree-two apex. -/
theorem shared_products_incompatible {q₁ q₂ t₁ t₂ : ℝ}
    (moment : q₁ = q₂) (tangent : t₁ = -t₂) (left : 0 < q₁ * t₁) (right : 0 < q₂ * t₂) :
    False := by
  rw [moment, tangent, mul_neg] at left
  linarith

/-- Two touching source-free, degree-two faces cannot both have a nonobtuse active
apex. Each side selects either radial edge independently, so the two apexes
may be different endpoints of the physical seam. -/
theorem nonobtuse_neighbors_impossible
    {a₁ l₁ r₁ a₂ l₂ r₂ : ℝ} {u₁ v₁ z₁ u₂ v₂ z₂ : Point}
    (ccw₁ : 0 < det u₁ v₁) (ccw₂ : 0 < det u₂ v₂)
    (mat₁ : 0 < a₁) (mat₂ : 0 < a₂)
    (row₁ : sectorMoments a₁ u₁ v₁ z₁ = ![l₁, 0, r₁])
    (row₂ : sectorMoments a₂ u₂ v₂ z₂ = ![l₂, 0, r₂]) (on₁ : l₁ ≠ 0) (on₂ : l₂ ≠ 0)
    (e₁ e₂ : Fin 2) (moment : ![l₁, r₁] e₁ = ![l₂, r₂] e₂)
    (tangent : ![dot z₁ u₁, -dot z₁ v₁] e₁ = -(![dot z₂ u₂, -dot z₂ v₂] e₂)) :
    ¬ (0 ≤ dot u₁ v₁ ∧ 0 ≤ dot u₂ v₂) := by
  rintro ⟨h₁, h₂⟩
  have port {a l r : ℝ} {u v z : Point} (ccw : 0 < det u v) (mat : 0 < a)
      (row : sectorMoments a u v z = ![l, 0, r]) (on' : l ≠ 0) (h : 0 ≤ dot u v) (e : Fin 2) :
      0 < ![l, r] e * ![dot z u, -dot z v] e := by
    obtain ⟨outgoing, incoming⟩ := nonobtuse_radial_products mat ccw row on' h
    fin_cases e
    · exact outgoing
    · exact incoming
  exact shared_products_incompatible moment tangent
    (port ccw₁ mat₁ row₁ on₁ h₁ e₁) (port ccw₂ mat₂ row₂ on₂ h₂ e₂)


/-- The same two sector rows give both material-weighted normal traces.
The determinants use radially outward rays at both endpoints. -/
theorem sectorMoments_normals {a l r : ℝ} {u v z : Point}
    (rows : sectorMoments a u v z = ![l, 0, r]) :
    a * det z u = -(2 * l) ∧ a * det z v = -(2 * r) := by
  have h₀ := congrFun rows 0
  have h₁ := congrFun rows 1
  have h₂ := congrFun rows 2
  change a / 6 * (2 * det z v - det z u) = l at h₀
  change -(a / 6) * (det z u + det z v) = 0 at h₁
  change a / 6 * (2 * det z u - det z v) = r at h₂
  exact ⟨by linear_combination -2 * h₀ - 4 * h₁, by linear_combination -2 * h₂ - 4 * h₁⟩

private theorem eq_of_tangent_normal {x y v : Point} (ray : v ≠ 0)
    (tangent : dot x v = dot y v) (normal : det x v = det y v) : x = y := by
  have hn := (dot_self_pos ray).ne'
  have hx : (x.1 - y.1) * dot v v = 0 := by
    simp only [dot, det] at *
    linear_combination v.1 * tangent + v.2 * normal
  have hy : (x.2 - y.2) * dot v v = 0 := by
    simp only [dot, det] at *
    linear_combination v.2 * tangent - v.1 * normal
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hn))

/-- The common spoke moments include the seam returning to sector zero. Zero outer
moments allow pruned branches with zero residual, as well as free boundary edges.
The final sector is the only possible source of a broken mean. -/
structure Cycle (n : ℕ) where
  ray : ℕ → Point
  material : ℕ → ℝ
  residual : ℕ → Point
  moment : ℕ → ℝ
  ray_closed : ray n = ray 0
  moment_closed : moment n = moment 0
  active : moment 0 ≠ 0
  ccw : ∀ i < n, 0 < det (ray i) (ray (i + 1))
  material_pos : ∀ i < n, 0 < material i
  rows : ∀ i < n, sectorMoments (material i) (ray i) (ray (i + 1)) (residual i) =
    ![moment i, 0, moment (i + 1)]
  tangent : ∀ i, i + 2 < n →
    dot (residual i) (ray (i + 1)) = dot (residual (i + 1)) (ray (i + 1))

namespace Cycle

variable {n : ℕ} (f : Cycle n)

/-- The alternating amplitude is a consequence of assembled cyclic moments. -/
theorem moment_succ {i : ℕ} (hi : i < n) : f.moment (i + 1) = -f.moment i :=
  (sectorMoments_inverse (f.material_pos i hi) (f.ccw i hi) (f.rows i hi)).1

private theorem moment_pow {i : ℕ} (hi : i ≤ n) : f.moment i = (-1 : ℝ) ^ i * f.moment 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [f.moment_succ (by omega : i < n), ih (by omega), pow_succ]
    ring

include f in
theorem even : Even n := by
  rcases Nat.even_or_odd n with hn | hn
  · exact hn
  · have h := f.moment_pow (le_refl n)
    rw [f.moment_closed, hn.neg_one_pow, neg_one_mul] at h
    exact (f.active (by linarith)).elim

private theorem moment_ne_zero {i : ℕ} (hi : i ≤ n) : f.moment i ≠ 0 := by
  rw [f.moment_pow hi]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) f.active

private def coefficient (i : ℕ) : ℝ :=
  2 * f.moment i / (f.material i * det (f.ray i) (f.ray (i + 1)))

private theorem residual_eq {i : ℕ} (hi : i < n) :
    f.residual i = f.coefficient i • (f.ray i + f.ray (i + 1)) :=
  (sectorMoments_inverse (f.material_pos i hi) (f.ccw i hi) (f.rows i hi)).2

private theorem positive_factor {i : ℕ} (hi : i < n) : 0 < f.moment i * f.coefficient i := by
  have sq := sq_pos_of_ne_zero (f.moment_ne_zero (by omega : i ≤ n))
  have denom := mul_pos (f.material_pos i hi) (f.ccw i hi)
  unfold coefficient
  rw [← mul_div_assoc]
  exact div_pos (by nlinarith) denom

private def entryFlow (i : ℕ) : ℝ := f.moment i * dot (f.residual i) (f.ray i)
private def exitFlow (i : ℕ) : ℝ := f.moment (i + 1) * dot (f.residual i) (f.ray (i + 1))

/-- Local energy is the decrease of the signed spoke product along each source-free run. -/
private theorem flow_decreases {i : ℕ} (hi : i < n) : f.exitFlow i < f.entryFlow i := by
  have energy := mul_pos (f.positive_factor hi) (dot_self_pos (median_ne_zero (f.ccw i hi)))
  have balance : f.entryFlow i - f.exitFlow i = f.moment i * f.coefficient i *
      dot (f.ray i + f.ray (i + 1)) (f.ray i + f.ray (i + 1)) := by
    rw [entryFlow, exitFlow, f.moment_succ hi, f.residual_eq hi]
    dsimp [dot]
    ring
  linarith

private theorem flow_matches {i : ℕ} (hi : i + 2 < n) :
    f.exitFlow i = f.entryFlow (i + 1) := by
  unfold exitFlow entryFlow
  rw [f.tangent i hi]

private theorem flow_le {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n) :
    f.entryFlow j ≤ f.entryFlow i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [← f.flow_matches (by omega : j + 2 < n)]
    exact (f.flow_decreases (by omega : j < n)).le.trans (ih (by omega))

private theorem crossing {i : ℕ} (hi : i < n) (angle : 0 ≤ dot (f.ray i) (f.ray (i + 1))) :
    0 < f.entryFlow i ∧ f.exitFlow i < 0 := by
  obtain ⟨h₀, h₁⟩ := nonobtuse_radial_products (f.material_pos i hi) (f.ccw i hi) (f.rows i hi)
    (f.moment_ne_zero (by omega : i ≤ n)) angle
  exact ⟨h₀, by simpa only [mul_neg, neg_pos, exitFlow] using h₁⟩

/-- On a source-free run with zero outer residual moments, at most one sector has
a nonobtuse active apex. -/
theorem nonobtuse_card_le_one :
    ((range (n - 1)).filter fun i => 0 ≤ dot (f.ray i) (f.ray (i + 1))).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, ai⟩ := mem_filter.mp hi
  obtain ⟨hj, aj⟩ := mem_filter.mp hj
  rw [mem_range] at hi hj
  have incompatible {k m : ℕ} (hkm : k < m) (hm : m < n - 1)
      (ak : 0 ≤ dot (f.ray k) (f.ray (k + 1))) (am : 0 ≤ dot (f.ray m) (f.ray (m + 1))) :
      False := by
    have hk := (f.crossing (by omega : k < n) ak).2
    have hm' := (f.crossing (by omega : m < n) am).1
    rw [f.flow_matches (by omega : k + 2 < n)] at hk
    have bound := f.flow_le (show k + 1 ≤ m by omega) (by omega : m + 1 < n)
    linarith
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (incompatible lt hj ai aj).elim
  · exact eq
  · exact (incompatible gt hi aj ai).elim

/-- With zero outer residual moments, shared spoke matching, and at most one source
sector, an active single-turn cycle has at most four sectors. -/
theorem length_le_four
    (singleTurn : ∑ i ∈ range n, sectorAngle (f.ray i) (f.ray (i + 1)) ≤ 2 * Real.pi) :
    n ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨k, parity⟩ := f.even
  have large : 6 ≤ n := by omega
  let good (i : ℕ) := 0 ≤ dot (f.ray i) (f.ray (i + 1))
  let bad := (range (n - 1)).filter fun i => ¬ good i
  have partition := (range (n - 1)).card_filter_add_card_filter_not good
  rw [card_range] at partition
  have crowded : 4 ≤ bad.card := by
    have hgood := f.nonobtuse_card_le_one
    change ((range (n - 1)).filter good).card ≤ 1 at hgood
    change ((range (n - 1)).filter good).card + bad.card = n - 1 at partition
    omega
  have subset : bad ⊆ range n := fun i hi =>
    mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega)
  have obtuse (i : ℕ) (hi : i ∈ bad) : Real.pi / 2 < sectorAngle (f.ray i) (f.ray (i + 1)) :=
    lt_of_not_ge fun hangle => (mem_filter.mp hi).2 ((sectorAngle_nonobtuse
      (f.ccw i (mem_range.mp (subset hi)))).mp hangle)
  have strict := sum_lt_sum_of_nonempty (s := bad) (card_pos.mp (by omega)) obtuse
  simp only [sum_const, nsmul_eq_mul] at strict
  have allAngles : ∑ i ∈ bad, sectorAngle (f.ray i) (f.ray (i + 1)) ≤
      ∑ i ∈ range n, sectorAngle (f.ray i) (f.ray (i + 1)) :=
    sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Real.arccos_nonneg _)
  have four : (4 : ℝ) ≤ bad.card := by exact_mod_cast crowded
  nlinarith [mul_nonneg (sub_nonneg.mpr four) Real.pi_pos.le]

/-- Shared tangential and material-weighted normal traces force equality of both
components whenever adjacent source-free sectors have the same material. -/
theorem equal_residuals_of_equal_material {i : ℕ} (hi : i + 2 < n)
    (weight : f.material i = f.material (i + 1)) : f.residual i = f.residual (i + 1) := by
  have left := (sectorMoments_normals (f.rows i (by omega))).2
  have right := (sectorMoments_normals (f.rows (i + 1) (by omega))).1
  rw [weight] at left
  exact eq_of_tangent_normal (second_ne_zero (f.ccw i (by omega))) (f.tangent i hi)
    (mul_left_cancel₀ (f.material_pos (i + 1) (by omega)).ne' (left.trans right.symm))

/-- With zero outer residual moments and at most one source sector, equal material
on the source-free run rules out an active cycle. This uses the shared spoke
equations, positive sector determinants, and closure of the rays. -/
theorem equal_source_free_material_impossible (hn : 2 ≤ n)
    (weight : ∀ i, i + 1 < n → f.material i = f.material 0) : False := by
  let w := f.residual 0
  have same (i : ℕ) (hi : i + 1 < n) : f.residual i = w := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (f.equal_residuals_of_equal_material (by omega : i + 2 < n)
        ((weight i (by omega)).trans (weight (i + 1) hi).symm)).symm.trans (ih (by omega))
  have hn₀ : 0 < f.material 0 := f.material_pos 0 (by omega)
  have initial := (sectorMoments_normals (f.rows 0 (by omega))).1
  have wpos : 0 < dot w w := by
    apply dot_self_pos
    intro hz
    change f.residual 0 = 0 at hz
    rw [hz] at initial
    simp [det] at initial
    exact f.active (by linarith)
  have normal (j : ℕ) (hj : j ≤ n) : f.material 0 * det w (f.ray j) = -(2 * f.moment j) := by
    by_cases hlast : j = n
    · simpa [hlast, f.ray_closed, f.moment_closed, w] using initial
    by_cases hi : j + 1 < n
    · simpa only [weight j hi, same j hi] using (sectorMoments_normals (f.rows j (by omega))).1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hprev : i + 1 < n := by omega
      simpa only [weight i hprev, same i hprev] using
        (sectorMoments_normals (f.rows i (by omega))).2
  let potential (x : Point) := dot w x * det w x
  have rises (i : ℕ) (hi : i < n) : potential (f.ray i) < potential (f.ray (i + 1)) := by
    let x := f.ray i
    let y := f.ray (i + 1)
    have h₀ := normal i (by omega)
    have h₁ := normal (i + 1) (by omega)
    rw [f.moment_succ hi] at h₁
    have opp : det w y = -det w x := by
      apply mul_left_cancel₀ hn₀.ne'
      rw [mul_neg]
      change f.material 0 * det w (f.ray (i + 1)) = -(f.material 0 * det w (f.ray i))
      linarith
    have area : dot w w * det x y = dot w x * det w y - dot w y * det w x := by
      dsimp [dot, det]
      ring
    have jump : potential y - potential x = dot w w * det x y := by
      rw [area]
      dsimp only [potential]
      rw [opp]
      ring
    have pos := mul_pos wpos (f.ccw i hi)
    exact sub_pos.mp (jump.trans_gt pos)
  have increase (j : ℕ) (hj : 0 < j) (stop : j ≤ n) :
      potential (f.ray 0) < potential (f.ray j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj' : j = 0
      · subst j
        exact rises 0 (by omega)
      · exact (ih (by omega) (by omega)).trans (rises j (by omega))
  have impossible := increase n (by omega) le_rfl
  rw [f.ray_closed] at impossible
  exact impossible.false

end Cycle

namespace Rectangle

/-- The source is the final sector between `(r,-1)` and `(r,1)`; its split
midpoint is `(r,0)`. The other three sectors are listed counterclockwise. -/
def ray (r : ℝ) : Fin 4 → Point := ![(r, 1), (-1, 1), (-1, -1), (r, -1)]

def next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

def contrast (r : ℝ) : ℝ := (r + 1) / (r - 3)
def scale (r : ℝ) : ℝ := 1 / (3 * (r ^ 2 + 1))
def nearValue (r : ℝ) : ℝ := scale r * (r ^ 2 - r + 2)
def farValue (r : ℝ) : ℝ := scale r * (3 - r)

def material (r : ℝ) : Fin 4 → ℝ := ![1, contrast r, 1, 1]
def value (r : ℝ) : Fin 4 → ℝ := ![nearValue r, farValue r, farValue r, nearValue r]

/-- The median projection has nodal potential zero at the apex. -/
def field (r : ℝ) : Fin 4 → Point := ![(scale r * (r - 1), 2 * scale r),
  (-farValue r, 0), (scale r * (r - 1), -2 * scale r), (nearValue r / r, 0)]

def sourceMean (r : ℝ) : Fin 4 → Point := ![0, 0, 0, (2 / (3 * r), 0)]

def moment (r : ℝ) : Fin 4 → ℝ :=
  let t := (r + 1) * scale r / 2
  ![t, -t, t, -t]

/-- Each cell has positive orientation and material, both radial traces agree
with one nodal potential, and all three native residual moments are certified.
The opposite spokes carry the strictly negative far potential at distance two. -/
theorem certificate {r : ℝ} (hr : 3 < r) :
    1 < contrast r ∧ farValue r < 0 ∧ ∀ i : Fin 4,
      0 < det (ray r i) (ray r (next i)) ∧ 0 < material r i ∧
      dot (field r i) (ray r i) = value r i ∧
      dot (field r i) (ray r (next i)) = value r (next i) ∧
      sectorMoments (material r i) (ray r i) (ray r (next i)) (field r i - sourceMean r i) =
        ![moment r i, 0, moment r (next i)] := by
  have hden := sub_pos.mpr hr
  have hn : 0 < r := by linarith
  have hsq : 0 < r ^ 2 + 1 := by positivity
  have cpos : 1 < contrast r := (lt_div_iff₀ hden).mpr (by linarith)
  refine ⟨cpos, mul_neg_of_pos_of_neg (by dsimp [scale]; positivity) (by linarith), ?_⟩
  intro i
  have geometry : 0 < det (ray r i) (ray r (next i)) ∧ 0 < material r i := by
    fin_cases i <;> constructor <;>
      norm_num [ray, next, material, det, Matrix.cons_val, Matrix.cons_val_two,
        Matrix.cons_val_three] <;> linarith
  refine ⟨geometry.1, geometry.2, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [field, ray, value, nearValue, farValue, dot, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
      field_simp [hn.ne']
    all_goals ring
  · fin_cases i <;> norm_num [field, ray, value, next, nearValue, farValue, dot, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
      field_simp [hn.ne']
    all_goals ring
  · funext e
    fin_cases i <;> fin_cases e <;>
      norm_num [field, ray, value, next, material, sectorMoments, sourceMean, moment, det, contrast,
        nearValue, farValue, scale, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      field_simp [hn.ne', hden.ne', hsq.ne'] <;> ring

/-- Every prescribed contrast strictly above one occurs in this family. -/
theorem contrast_range {K : ℝ} (hK : 1 < K) : ∃ r, 3 < r ∧ contrast r = K := by
  have h := sub_pos.mpr hK
  refine ⟨3 + 4 / (K - 1), by linarith [div_pos (by norm_num : (0:ℝ) < 4) h], ?_⟩
  unfold contrast
  rw [add_sub_cancel_left]
  field_simp [h.ne']
  ring

/-- Squared sine of the source-child apex angle. It tends to zero as `r` tends
to infinity, the same limit in which the contrast tends to one. -/
theorem source_child_sine_squared {r : ℝ} (hr : 3 < r) :
    det (r, -1) (r, 0) ^ 2 /
      (dot (r, -1) (r, -1) * dot (r, 0) (r, 0)) = 1 / (r ^ 2 + 1) := by
  have hn : r ≠ 0 := by linarith
  have hs : r ^ 2 + 1 ≠ 0 := by positivity
  simp [dot, det, ← sq]
  field_simp [hn, hs]

end Rectangle

end
end Max.RemeshingScalarCycle

/-- info: 'Max.RemeshingScalarCycle.Cycle.length_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCycle.Cycle.length_le_four

/-- info: 'Max.RemeshingScalarCycle.Cycle.equal_source_free_material_impossible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCycle.Cycle.equal_source_free_material_impossible

/-- info: 'Max.RemeshingScalarCycle.Rectangle.certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarCycle.Rectangle.certificate
