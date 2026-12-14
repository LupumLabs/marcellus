import Max.Remeshing.MovingPlanarDiskRegistration
import Mathlib.Data.Fin.VecNotation

/-! Oriented half-plane descriptions of the closed faces of a planar mesh. -/

namespace Max.MovingPlanar

open Set Filter Topology

set_option autoImplicit false

theorem orientation_cycle (a b c : Point ℝ) : orientation a b c = orientation b c a := by
  unfold orientation
  ring

theorem orientation_reverse (a b c : Point ℝ) : orientation b a c = - orientation a b c := by
  unfold orientation
  ring

theorem continuous_orientation (a b : Point ℝ) : Continuous (orientation a b) := by
  unfold orientation
  fun_prop

private theorem orientation_combination (a b x y : Point ℝ) {u v : ℝ} (sum : u + v = 1) :
    orientation a b (u • x + v • y) = u * orientation a b x + v * orientation a b y := by
  have hv : v = 1 - u := by linarith
  subst v
  dsimp [orientation]
  ring

private theorem convex_orientation_nonneg (a b : Point ℝ) :
    Convex ℝ {x | 0 ≤ orientation a b x} := by
  intro x hx y hy u v hu hv sum
  change 0 ≤ orientation a b (u • x + v • y)
  rw [orientation_combination a b x y sum]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

private theorem convex_orientation_zero (a b : Point ℝ) :
    Convex ℝ {x | orientation a b x = 0} := by
  intro x hx y hy u v _ _ sum
  change orientation a b (u • x + v • y) = 0
  rw [orientation_combination a b x y sum]
  change orientation a b x = 0 at hx
  change orientation a b y = 0 at hy
  simp [hx, hy]

theorem orientation_eq_zero_on_edge_hull {a b q : Point ℝ}
    (h : q ∈ convexHull ℝ ({a, b} : Set (Point ℝ))) : orientation a b q = 0 := by
  apply convexHull_min _ (convex_orientation_zero a b) h
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp

private theorem orientation_nonneg_on_triangle {a b c q : Point ℝ} (area : 0 ≤ orientation a b c)
    (h : q ∈ convexHull ℝ ({a, b, c} : Set (Point ℝ))) : 0 ≤ orientation a b q := by
  apply convexHull_min _ (convex_orientation_nonneg a b) h
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp_all

theorem triangle_hull_cycle (a b c : Point ℝ) :
    convexHull ℝ ({b, c, a} : Set (Point ℝ)) = convexHull ℝ {a, b, c} := by
  congr 1
  ext x
  simp [or_comm, or_left_comm]

theorem triangle_hull_reverse (a b c : Point ℝ) :
    convexHull ℝ ({b, a, c} : Set (Point ℝ)) = convexHull ℝ {a, b, c} := by
  congr 1
  ext x
  simp [or_left_comm]

private theorem barycentric_sum (a b c q : Point ℝ) :
    orientation b c q + orientation c a q + orientation a b q = orientation a b c := by
  unfold orientation
  ring

private theorem barycentric_point (a b c q : Point ℝ) (area : orientation a b c ≠ 0) :
    (orientation b c q / orientation a b c) • a +
        (orientation c a q / orientation a b c) • b +
        (orientation a b q / orientation a b c) • c = q := by
  apply Prod.ext <;> dsimp <;> field_simp [area] <;> unfold orientation <;> ring

theorem mem_triangle_hull_iff {a b c q : Point ℝ} (area : 0 < orientation a b c) :
    q ∈ convexHull ℝ ({a, b, c} : Set (Point ℝ)) ↔
      0 ≤ orientation a b q ∧ 0 ≤ orientation b c q ∧ 0 ≤ orientation c a q := by
  constructor
  · intro h
    have hbc := orientation_nonneg_on_triangle
      (by rw [← orientation_cycle a b c]; exact area.le : 0 ≤ orientation b c a)
      (triangle_hull_cycle a b c ▸ h)
    have hca := orientation_nonneg_on_triangle
      (by rw [← orientation_cycle b c a, ← orientation_cycle a b c]
          exact area.le : 0 ≤ orientation c a b)
      ((triangle_hull_cycle b c a).trans (triangle_hull_cycle a b c) ▸ h)
    exact ⟨orientation_nonneg_on_triangle area.le h, hbc, hca⟩
  · rintro ⟨hab, hbc, hca⟩
    let d := orientation a b c
    let u := orientation b c q / d
    let v := orientation c a q / d
    let w := orientation a b q / d
    apply mem_convexHull_of_exists_fintype ![u, v, w] ![a, b, c]
    · intro i
      fin_cases i
      · exact div_nonneg hbc area.le
      · exact div_nonneg hca area.le
      · exact div_nonneg hab area.le
    · rw [Fin.sum_univ_three]
      change u + v + w = 1
      dsimp [u, v, w, d]
      rw [← add_div, ← add_div, barycentric_sum, div_self area.ne']
    · intro i
      fin_cases i <;> simp
    · simpa [Fin.sum_univ_three, u, v, w, add_assoc] using barycentric_point a b c q area.ne'

theorem open_edge_of_orientations {a b c q : Point ℝ} (area : 0 < orientation a b c)
    (onEdge : orientation a b q = 0)
    (hbc : 0 < orientation b c q) (hca : 0 < orientation c a q) :
    ∃ t ∈ Ioo (0 : ℝ) 1, q = segmentPoint a b t := by
  let d := orientation a b c
  let t := orientation c a q / d
  have sum := barycentric_sum a b c q
  rw [onEdge, add_zero] at sum
  have ht : 0 < t := div_pos hca area
  have ht' : t < 1 := (div_lt_one area).mpr (by linarith)
  have ha : orientation b c q / d = 1 - t := by
    dsimp [t, d]
    rw [eq_sub_iff_add_eq, ← add_div, sum, div_self area.ne']
  have qeq := barycentric_point a b c q area.ne'
  rw [onEdge, zero_div, zero_smul, add_zero] at qeq
  change (orientation b c q / d) • a + t • b = q at qeq
  rw [ha] at qeq
  refine ⟨t, ⟨ht, ht'⟩, qeq.symm.trans ?_⟩
  apply Prod.ext <;> dsimp [segmentPoint] <;> ring

theorem open_edge_of_zero_orientation {a b c q : Point ℝ} (area : 0 < orientation a b c)
    (member : q ∈ convexHull ℝ ({a, b, c} : Set (Point ℝ))) (onEdge : orientation a b q = 0)
    (neA : q ≠ a) (neB : q ≠ b) :
    ∃ t ∈ Ioo (0 : ℝ) 1, q = segmentPoint a b t := by
  obtain ⟨_, bc, ca⟩ := (mem_triangle_hull_iff area).mp member
  have sum := barycentric_sum a b c q
  rw [onEdge, add_zero] at sum
  have blend := barycentric_point a b c q area.ne'
  rw [onEdge, zero_div, zero_smul, add_zero] at blend
  have bcPos : 0 < orientation b c q := bc.lt_of_ne' fun zero => by
    rw [zero, zero_add] at sum
    rw [zero, zero_div, zero_smul, zero_add, sum, div_self area.ne', one_smul] at blend
    exact neB blend.symm
  have caPos : 0 < orientation c a q := ca.lt_of_ne' fun zero => by
    rw [zero, add_zero] at sum
    rw [zero, zero_div, zero_smul, add_zero, sum, div_self area.ne', one_smul] at blend
    exact neA blend.symm
  exact open_edge_of_orientations area onEdge bcPos caPos

theorem strict_orientations_mem_interior {a b c q : Point ℝ} (area : 0 < orientation a b c)
    (hab : 0 < orientation a b q) (hbc : 0 < orientation b c q) (hca : 0 < orientation c a q) :
    q ∈ interior (convexHull ℝ ({a, b, c} : Set (Point ℝ))) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_lt continuous_const (continuous_orientation a b)).mem_nhds hab,
    (isOpen_lt continuous_const (continuous_orientation b c)).mem_nhds hbc,
    (isOpen_lt continuous_const (continuous_orientation c a)).mem_nhds hca]
    with x hx hy hz
  exact (mem_triangle_hull_iff area).mpr ⟨hx.le, hy.le, hz.le⟩

theorem triangle_hull_eventually_edge {a b c : Point ℝ} (area : orientation a b c ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ q in 𝓝 (segmentPoint a b t),
      q ∈ convexHull ℝ ({a, b, c} : Set (Point ℝ)) ↔
        0 ≤ orientation a b c * orientation a b q := by
  have positive {a b c : Point ℝ} (h : 0 < orientation a b c) {s : ℝ}
      (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∀ᶠ q in 𝓝 (segmentPoint a b s),
        q ∈ convexHull ℝ ({a, b, c} : Set (Point ℝ)) ↔ 0 ≤ orientation a b q := by
    have bc : 0 < orientation b c (segmentPoint a b s) := by
      rw [orientation_segmentPoint, orientation_first, mul_zero, add_zero,
        ← orientation_cycle a b c]
      exact mul_pos (sub_pos.mpr hs.2) h
    have ca : 0 < orientation c a (segmentPoint a b s) := by
      rw [orientation_segmentPoint, orientation_second, mul_zero, zero_add,
        ← orientation_cycle b c a, ← orientation_cycle a b c]
      exact mul_pos hs.1 h
    have hb := (isOpen_lt continuous_const (continuous_orientation b c)).mem_nhds bc
    have hc := (isOpen_lt continuous_const (continuous_orientation c a)).mem_nhds ca
    filter_upwards [hb, hc] with q hq hr
    exact (mem_triangle_hull_iff h).trans ⟨And.left, fun hp => ⟨hp, hq.le, hr.le⟩⟩
  rcases area.lt_or_gt with h | h
  · have hrev : 0 < orientation b a c := by rw [orientation_reverse]; linarith
    have hpoint : segmentPoint b a (1 - t) = segmentPoint a b t := by
      apply Prod.ext <;> dsimp [segmentPoint] <;> ring
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have ev := positive hrev ht'
    rw [hpoint] at ev
    filter_upwards [ev] with q hq
    rw [triangle_hull_reverse, orientation_reverse] at hq
    rw [show orientation a b c * orientation a b q =
      -orientation a b c * -orientation a b q by ring, mul_nonneg_iff_of_pos_left (neg_pos.mpr h)]
    exact hq
  · filter_upwards [positive h ht] with q hq
    rwa [mul_nonneg_iff_of_pos_left h]

namespace PlanarMesh

variable {V F : Type*}

theorem triangle_eq_hull (m : PlanarMesh V F) (f : F) :
    m.triangle f = convexHull ℝ
      ({m.reference (m.face f).1, m.reference (m.face f).2.1, m.reference (m.face f).2.2} :
        Set (Point ℝ)) := by
  rw [triangle, vertices, image_insert_eq, image_insert_eq, image_singleton]

end PlanarMesh
end Max.MovingPlanar
