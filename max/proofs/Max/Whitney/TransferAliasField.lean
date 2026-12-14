import Max.Whitney.TransferAliasEstimate
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Curl graph norm for the ratio-two tensor witness

An edge component is constant along its direction and continuous P1 in both
transverse directions. The x axis has two end planes. The y and z axes have
periodic neighbours. Coefficients are field values, so derivatives are
oriented differences divided by the field width. All quantities use the
unit-length coordinates of the alias witness.
-/

namespace Max.TransferAlias

open scoped BigOperators

noncomputable section

set_option autoImplicit false

abbrev XInterval (n : ℕ) := Fin (2 * (n + 2))
abbrev XPlane (n : ℕ) := Fin (2 * (n + 2) + 1)

private def xOrder (n : ℕ) : Vertex n ≃ XInterval n :=
  (Equiv.prodComm _ _).trans <| (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The x block uses the original indexing of the alias functional. Transverse
components retain both actual end traces. -/
structure TensorEdgeField (n : ℕ) where
  x : LongitudinalIndex n → ℝ
  y : XPlane n → Transverse n
  z : XPlane n → Transverse n

def TensorEdgeField.xAt {n : ℕ} (u : TensorEdgeField n) (x : XInterval n) : Transverse n :=
  fun y z => u.x ((xOrder n).symm x, y, z)

private def diffX {n : ℕ} (u : XPlane n → ℝ) (x : XInterval n) : ℝ :=
  (u x.succ - u x.castSucc) / width n

/-- Coordinate face values of curl. Each is nodal in its normal direction
and constant on the two tangential intervals. -/
def curlX {n : ℕ} (u : TensorEdgeField n) (x : XPlane n) : Transverse n :=
  fun y z => diffY (u.z x) y z - diffZ (u.y x) y z

def curlY {n : ℕ} (u : TensorEdgeField n) (x : XInterval n) : Transverse n :=
  fun y z => diffZ (u.xAt x) y z - diffX (fun k => u.z k y z) x

def curlZ {n : ℕ} (u : TensorEdgeField n) (x : XInterval n) : Transverse n :=
  fun y z => diffX (fun k => u.y k y z) x - diffY (u.xAt x) y z

private theorem p1_norm_lower (h a b : ℝ) (hh : 0 ≤ h) :
    h / 6 * (a ^ 2 + b ^ 2) ≤ p1Inner h a b a b := by
  rw [p1Inner_formula]
  nlinarith only [mul_nonneg hh (sq_nonneg (a + b))]

private theorem p1_norm_nonneg (h a b : ℝ) (hh : 0 ≤ h) : 0 ≤ p1Inner h a b a b :=
  (mul_nonneg (div_nonneg hh (by norm_num)) (add_nonneg (sq_nonneg a) (sq_nonneg b))).trans
    (p1_norm_lower h a b hh)

/-- Exact bilinear squared norm on a cell. Simpson's rule in the first
coordinate integrates the quadratic square. Use the P1 integral in the
second coordinate. -/
private def p1TensorSq (h a b c d : ℝ) : ℝ :=
  h / 6 * (p1Inner h a c a c + p1Inner h b d b d) +
    2 * h / 3 * p1Inner h ((a + b) / 2) ((c + d) / 2) ((a + b) / 2) ((c + d) / 2)

private theorem p1TensorSq_formula (h a b c d : ℝ) :
    p1TensorSq h a b c d = h / 3 *
      (p1Inner h a c a c + p1Inner h a c b d + p1Inner h b d b d) := by
  unfold p1TensorSq p1Inner
  ring

private theorem p1TensorSq_nonneg (h a b c d : ℝ) (hh : 0 ≤ h) :
    0 ≤ p1TensorSq h a b c d := by
  unfold p1TensorSq
  apply add_nonneg
  · exact mul_nonneg (by positivity) (add_nonneg (p1_norm_nonneg h a c hh) (p1_norm_nonneg h b d hh))
  · exact mul_nonneg (by positivity) (p1_norm_nonneg h _ _ hh)

/-- L² of a transverse edge component. Its own periodic coordinate indexes intervals.
The second periodic coordinate and x are nodal. -/
private def transverseEdgeSq {n : ℕ} (u : XPlane n → Transverse n) : ℝ :=
  ∑ x : XInterval n, ∑ i : Vertex n, ∑ j : Vertex n, width n *
    p1TensorSq (width n) (u x.castSucc i j) (u x.succ i j)
      (u x.castSucc i (next j)) (u x.succ i (next j))

private theorem transverse_edge_sq_nonneg {n : ℕ} (u : XPlane n → Transverse n) :
    0 ≤ transverseEdgeSq u := by
  unfold transverseEdgeSq
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (width_pos n).le (p1TensorSq_nonneg _ _ _ _ _ (width_pos n).le)

private def curlXSq {n : ℕ} (u : TensorEdgeField n) : ℝ :=
  ∑ x : XInterval n, ∑ y : Vertex n, ∑ z : Vertex n, width n ^ 2 *
    p1Inner (width n) (curlX u x.castSucc y z) (curlX u x.succ y z)
      (curlX u x.castSucc y z) (curlX u x.succ y z)

/-- L² of a transverse curl component. The final argument is its normal
nodal coordinate. The other arguments index intervals. -/
private def transverseCurlSq {n : ℕ} (c : XInterval n → Transverse n) : ℝ :=
  ∑ x : XInterval n, ∑ i : Vertex n, ∑ j : Vertex n, width n ^ 2 *
    p1Inner (width n) (c x i j) (c x i (next j)) (c x i j) (c x i (next j))

private theorem curl_x_sq_nonneg {n : ℕ} (u : TensorEdgeField n) : 0 ≤ curlXSq u := by
  unfold curlXSq
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_
  exact mul_nonneg (sq_nonneg _) (p1_norm_nonneg _ _ _ (width_pos n).le)

def edgeL2Sq {n : ℕ} (u : TensorEdgeField n) : ℝ :=
  longitudinalL2Sq u.x + transverseEdgeSq u.y + transverseEdgeSq (fun x z y => u.z x y z)

def edgeCurlSq {n : ℕ} (u : TensorEdgeField n) : ℝ :=
  curlXSq u + transverseCurlSq (fun x z y => curlY u x y z) + transverseCurlSq (curlZ u)

/-- Squared curl graph norm, with curl reference length one metre. -/
def edgeGraphSq {n : ℕ} (u : TensorEdgeField n) : ℝ := edgeL2Sq u + edgeCurlSq u

/-- The original difference of path and volume current loads on this field. -/
def edgeErrorWork {n : ℕ} (u : TensorEdgeField n) : ℝ := errorWork u.x

def MatchingEndTraces {n : ℕ} (u : TensorEdgeField n) : Prop :=
  u.y (Fin.last (2 * (n + 2))) = u.y 0 ∧ u.z (Fin.last (2 * (n + 2))) = u.z 0

/-- Use the actual oriented vertex differences of the Q1 nodal potential.
Dividing the edge integrals by the common width gives field values. -/
def nodalGradient {n : ℕ} (p : CylinderVertex n → ℝ) : TensorEdgeField n where
  x v := (p ((xOrder n v.1).succ, v.2) - p ((xOrder n v.1).castSucc, v.2)) / width n
  y x y z := (p (x, next y, z) - p (x, y, z)) / width n
  z x y z := (p (x, y, next z) - p (x, y, z)) / width n

theorem curlX_gradient {n : ℕ} (p : CylinderVertex n → ℝ) (x : XPlane n) (y z : Vertex n) :
    curlX (nodalGradient p) x y z = 0 := by
  simp only [curlX, diffY, diffZ, nodalGradient]
  ring

theorem curlY_gradient {n : ℕ} (p : CylinderVertex n → ℝ) (x : XInterval n) (y z : Vertex n) :
    curlY (nodalGradient p) x y z = 0 := by
  simp only [curlY, diffX, diffZ, TensorEdgeField.xAt, nodalGradient, Equiv.apply_symm_apply]
  ring

theorem curlZ_gradient {n : ℕ} (p : CylinderVertex n → ℝ) (x : XInterval n) (y z : Vertex n) :
    curlZ (nodalGradient p) x y z = 0 := by
  simp only [curlZ, diffX, diffY, TensorEdgeField.xAt, nodalGradient, Equiv.apply_symm_apply]
  ring

theorem edge_curl_sq_gradient {n : ℕ} (p : CylinderVertex n → ℝ) :
    edgeCurlSq (nodalGradient p) = 0 := by
  simp [edgeCurlSq, curlXSq, transverseCurlSq, curlX_gradient, curlY_gradient, curlZ_gradient, p1Inner]

def freeTraceField (n : ℕ) : TensorEdgeField n := nodalGradient boundaryPotential

private theorem layer_x_shape (n : ℕ) (x y z : Vertex n) :
    (freeTraceField n).x (x, y, z) =
      if x = (xOrder n).symm 0 then -alternating y / width n else 0 := by
  by_cases same : x = (xOrder n).symm 0
  · subst x
    simp [freeTraceField, nodalGradient, boundaryPotential]
  · have hx : xOrder n x ≠ 0 := fun atZero => same ((xOrder n).injective (atZero.trans
      ((xOrder n).apply_symm_apply 0).symm))
    simp [freeTraceField, nodalGradient, boundaryPotential, same, hx]

private def layerYLevel {n : ℕ} (y : Vertex n) : ℝ :=
  (alternating (next y) - alternating y) / width n

private theorem layer_y_shape (n : ℕ) (x : XPlane n) (y z : Vertex n) :
    (freeTraceField n).y x y z = if x.val = 0 then layerYLevel y else 0 := by
  by_cases zero : x = 0 <;> simp [freeTraceField, nodalGradient, boundaryPotential, zero, layerYLevel]

private theorem layer_z_zero (n : ℕ) (x : XPlane n) (y z : Vertex n) :
    (freeTraceField n).z x y z = 0 := by
  simp [freeTraceField, nodalGradient, boundaryPotential]

theorem free_trace_field_work (n : ℕ) : edgeErrorWork (freeTraceField n) = -1 := by
  rw [edgeErrorWork, longitudinal_average_preserves_error, ← boundary_probe_work n]
  congr 1
  funext y z
  unfold longitudinalAverage
  simp_rw [layer_x_shape]
  rw [Finset.sum_eq_single ((xOrder n).symm 0)]
  · simp [integratedBoundaryGradient]
  · intro x _ hx
    simp [hx]
  · simp

private theorem p1Tensor_left_constant (h a : ℝ) : p1TensorSq h a 0 a 0 = h ^ 2 * a ^ 2 / 3 := by
  rw [p1TensorSq_formula]
  unfold p1Inner
  ring

private theorem layer_y_cell_energy (n : ℕ) (y : Vertex n) :
    width n * p1TensorSq (width n) (layerYLevel y) 0 (layerYLevel y) 0 = 4 * width n / 3 := by
  rw [p1Tensor_left_constant, layerYLevel, alternating_next]
  have hh : width n ≠ 0 := (width_pos n).ne'
  rcases y with ⟨y, b⟩
  cases b <;> norm_num [alternating] <;> field_simp <;> ring

private theorem layer_y_norm (n : ℕ) : transverseEdgeSq (freeTraceField n).y = 4 / (3 * width n) := by
  unfold transverseEdgeSq
  simp_rw [layer_y_shape]
  rw [Finset.sum_eq_single (0 : XInterval n)]
  · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Nat.add_one_ne_zero, ↓reduceIte,
      layer_y_cell_energy]
    have hx : width n ≠ 0 := (width_pos n).ne'
    have hc := width_mul_intervals n
    calc
      _ = (4 * width n / 3) * ((2 * (n + 2) : ℕ) : ℝ) ^ 2 := by
        simp [Finset.sum_const, pow_two]
        ring
      _ = 4 * (width n * (2 * (n + 2) : ℕ)) ^ 2 / (3 * width n) := by field_simp
      _ = 4 / (3 * width n) := by rw [hc]; norm_num
  · intro x _ hx
    have hv : x.val ≠ 0 := fun zero => hx (Fin.ext zero)
    simp [hv, p1TensorSq, p1Inner]
  · simp

private theorem layer_x_cell_pairing (n : ℕ) :
    pairing (n := n) (fun y _ => -alternating y / width n) (mass (width n) (fun y _ => -alternating y / width n)) =
      ((2 * (n + 2) : ℕ) : ℝ) ^ 2 / 3 := by
  let h := width n
  have hh : h ≠ 0 := (width_pos n).ne'
  have mapped (y z : Vertex n) : mass h (fun y _ => -alternating y / h) y z = -h * alternating y / 3 := by
    simp only [mass, mass1_stencil, alternating_next, alternating_prev]
    field_simp
    ring
  have pointwise (y : Vertex n) : -alternating y / h * (-h * alternating y / 3) = 1 / 3 := by
    rcases y with ⟨y, b⟩
    cases b <;> norm_num [alternating] <;> field_simp
  change (∑ y : Vertex n, ∑ z : Vertex n, -alternating y / h *
    mass h (fun a _ => -alternating a / h) y z) = _
  simp only [mapped, pointwise]
  simp [Finset.sum_const, pow_two]
  ring

private theorem layer_x_norm (n : ℕ) : longitudinalL2Sq (freeTraceField n).x = 1 / (3 * width n) := by
  rw [longitudinal_l2_slices]
  simp_rw [layer_x_shape]
  rw [Finset.sum_eq_single ((xOrder n).symm 0)]
  · simp only [↓reduceIte, layer_x_cell_pairing]
    have hh : width n ≠ 0 := (width_pos n).ne'
    calc
      _ = (width n * (2 * (n + 2) : ℕ)) ^ 2 / (3 * width n) := by field_simp
      _ = _ := by rw [width_mul_intervals]; norm_num
  · intro x _ hx
    simp [hx, pairing]
  · simp

theorem free_trace_field_graph_sq (n : ℕ) : edgeGraphSq (freeTraceField n) = endLayerNormSq n := by
  rw [edgeGraphSq, edgeL2Sq, layer_x_norm, layer_y_norm, layer_norm_sq]
  unfold freeTraceField at *
  rw [edge_curl_sq_gradient]
  have zero : (nodalGradient (n := n) boundaryPotential).z = fun _ _ _ => 0 := by
    funext x y z
    exact layer_z_zero n x y z
  rw [zero]
  simp [transverseEdgeSq, p1TensorSq, p1Inner]
  ring

/-- The actual curl-free edge field has nonzero load error and violates
every uniform squared first-order graph-norm estimate on free end traces. -/
theorem no_uniform_first_order_free_trace_field (C : ℝ) :
    ∃ n, C * width n ^ 2 * edgeGraphSq (freeTraceField n) < edgeErrorWork (freeTraceField n) ^ 2 := by
  obtain ⟨n, h⟩ := no_uniform_first_order_free_trace C
  refine ⟨n, ?_⟩
  rw [free_trace_field_graph_sq, free_trace_field_work]
  have positive : 0 < endLayerNormSq n := by
    rw [layer_norm_sq]
    exact div_pos (by norm_num) (mul_pos (by norm_num) (width_pos n))
  rw [lowerBoundSq, boundary_probe_work] at h
  exact (lt_div_iff₀ positive).mp h

/-! ## Matching trace estimate on the same tensor field -/

private def meanX {n : ℕ} (f : XInterval n → ℝ) : ℝ := ∑ x, width n * f x

private theorem meanX_sub {n : ℕ} (f g : XInterval n → ℝ) :
    meanX (fun x => f x - g x) = meanX f - meanX g := by
  simp [meanX, mul_sub, Finset.sum_sub_distrib]

private theorem meanX_div {n : ℕ} (f : XInterval n → ℝ) (d : ℝ) :
    meanX (fun x => f x / d) = meanX f / d := by
  simp only [meanX, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

private theorem meanX_order {n : ℕ} (u : TensorEdgeField n) (y z : Vertex n) :
    longitudinalAverage u.x y z = meanX (fun x => u.xAt x y z) := by
  exact (Equiv.sum_comp (xOrder n).symm (fun x => width n * u.x (x, y, z))).symm

private theorem meanX_diffX_zero {n : ℕ} (t : XPlane n → ℝ)
    (matching : t (Fin.last (2 * (n + 2))) = t 0) : meanX (diffX t) = 0 := by
  have term (x : XInterval n) : width n * diffX t x = t x.succ - t x.castSucc := by
    unfold diffX
    have hh : width n ≠ 0 := (width_pos n).ne'
    field_simp
  simp only [meanX, term, longitudinal_trace_jump, matching, sub_self]

private theorem averaged_diffY {n : ℕ} (u : TensorEdgeField n) (matching : MatchingEndTraces u)
    (y z : Vertex n) :
    diffY (longitudinalAverage u.x) y z = -meanX (fun x => curlZ u x y z) := by
  have trace : u.y (Fin.last (2 * (n + 2))) y z = u.y 0 y z := congrFun (congrFun matching.1 y) z
  have diff : diffY (longitudinalAverage u.x) y z = meanX (fun x => diffY (u.xAt x) y z) := by
    simp only [diffY, meanX_order, meanX_div, meanX_sub]
  simp only [diff, curlZ, meanX_sub, meanX_diffX_zero (n := n) (fun k => u.y k y z) trace, zero_sub, neg_neg]

private theorem averaged_diffZ {n : ℕ} (u : TensorEdgeField n) (matching : MatchingEndTraces u)
    (y z : Vertex n) :
    diffZ (longitudinalAverage u.x) y z = meanX (fun x => curlY u x y z) := by
  have trace : u.z (Fin.last (2 * (n + 2))) y z = u.z 0 y z := congrFun (congrFun matching.2 y) z
  have diff : diffZ (longitudinalAverage u.x) y z = meanX (fun x => diffZ (u.xAt x) y z) := by
    simp only [diffZ, meanX_order, meanX_div, meanX_sub]
  simp only [diff, curlY, meanX_sub, meanX_diffX_zero (n := n) (fun k => u.z k y z) trace, sub_zero]

private theorem meanX_sq_le {n : ℕ} (f : XInterval n → ℝ) :
    meanX f ^ 2 ≤ meanX (fun x => f x ^ 2) := by
  have positive : (0 : ℝ) < ((2 * (n + 2) : ℕ) : ℝ) := by positivity
  have width_eq : width n = 1 / ((2 * (n + 2) : ℕ) : ℝ) :=
    (eq_div_iff positive.ne').2 (width_mul_intervals n)
  have expand (g : XInterval n → ℝ) : meanX g = (∑ x, g x) / ((2 * (n + 2) : ℕ) : ℝ) := by
    rw [meanX, ← Finset.mul_sum, width_eq, one_div, div_eq_mul_inv, mul_comm]
  rw [expand, expand]
  exact longitudinal_average_contraction (by omega) f

/-- The local mass lower bound and longitudinal averaging control the sum
of squares of the mean face values with the actual curl-component mass. -/
private theorem transverse_mean_energy {n : ℕ} (c : XInterval n → Transverse n) :
    width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n, meanX (fun x => c x y z) ^ 2) ≤
      6 * transverseCurlSq c := by
  calc
    _ ≤ width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n, meanX (fun x => (c x y z) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => meanX_sq_le _
    _ = ∑ x : XInterval n, ∑ y : Vertex n, ∑ z : Vertex n, width n ^ 3 * (c x y z) ^ 2 := by
      simp only [meanX, Finset.mul_sum]
      simp_rw [show ∀ (x : XInterval n) (y z : Vertex n),
        width n ^ 2 * (width n * c x y z ^ 2) = width n ^ 3 * c x y z ^ 2 by intros; ring]
      calc
        _ = ∑ y : Vertex n, ∑ x : XInterval n, ∑ z : Vertex n, width n ^ 3 * c x y z ^ 2 := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      simp only [transverseCurlSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
      have hp := p1_norm_lower (width n) (c x y z) (c x y (next z)) (width_pos n).le
      have h6 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 6 * width n ^ 2 by positivity)
      have tail := mul_nonneg (pow_nonneg (width_pos n).le 3) (sq_nonneg (c x y (next z)))
      nlinarith only [h6, tail]

private theorem edge_l2_sq_nonneg {n : ℕ} (u : TensorEdgeField n) : 0 ≤ edgeL2Sq u :=
  add_nonneg (add_nonneg (longitudinal_l2_nonneg u.x) (transverse_edge_sq_nonneg u.y))
    (transverse_edge_sq_nonneg (fun x z y => u.z x y z))

private theorem averaged_transverse_derivatives_bound {n : ℕ} (u : TensorEdgeField n)
    (matching : MatchingEndTraces u) :
    width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n,
      ((diffY (longitudinalAverage u.x) y z) ^ 2 + (diffZ (longitudinalAverage u.x) y z) ^ 2)) ≤
      6 * edgeGraphSq u := by
  have dy : width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n,
      (diffY (longitudinalAverage u.x) y z) ^ 2) ≤ 6 * transverseCurlSq (curlZ u) := by
    simp_rw [averaged_diffY u matching, neg_sq]
    exact transverse_mean_energy (curlZ u)
  have dz : width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n,
      (diffZ (longitudinalAverage u.x) y z) ^ 2) ≤
      6 * transverseCurlSq (fun x z y => curlY u x y z) := by
    simp_rw [averaged_diffZ u matching]
    rw [Finset.sum_comm]
    exact transverse_mean_energy (fun x z y => curlY u x y z)
  simp only [Finset.sum_add_distrib, mul_add]
  refine (add_le_add dy dz).trans ?_
  unfold edgeGraphSq edgeCurlSq
  linarith only [edge_l2_sq_nonneg u, curl_x_sq_nonneg u]

theorem free_trace_field_not_matching (n : ℕ) : ¬ MatchingEndTraces (freeTraceField n) := by
  intro matching
  let k : Vertex n := (0, false)
  have bad := congrFun (congrFun matching.1 k) k
  have hh : width n ≠ 0 := (width_pos n).ne'
  norm_num [layer_y_shape, layerYLevel, k, next, alternating, hh] at bad
  exact (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hh) bad.symm

/-- First-order bound for the alias load on arbitrary tensor edge fields
whose tangential end traces match. The same field defines the work and mass. -/
theorem matching_trace_graph_bound {n : ℕ} (u : TensorEdgeField n)
    (matching : MatchingEndTraces u) :
    edgeErrorWork u ^ 2 ≤ 24 * width n ^ 2 * edgeGraphSq u := by
  rw [edgeErrorWork, longitudinal_average_preserves_error]
  refine (periodic_alias_bound (longitudinalAverage u.x)).trans ?_
  calc
    _ = (4 * width n ^ 2) * (width n ^ 2 * (∑ y : Vertex n, ∑ z : Vertex n,
      ((diffY (longitudinalAverage u.x) y z) ^ 2 + (diffZ (longitudinalAverage u.x) y z) ^ 2))) := by ring
    _ ≤ (4 * width n ^ 2) * (6 * edgeGraphSq u) :=
      mul_le_mul_of_nonneg_left (averaged_transverse_derivatives_bound u matching) (by positivity)
    _ = _ := by ring

theorem four_interval_field_regression :
    edgeErrorWork (freeTraceField 0) = -1 ∧ edgeCurlSq (freeTraceField 0) = 0 ∧
      edgeGraphSq (freeTraceField 0) = 20 / 3 := by
  rw [free_trace_field_work, free_trace_field_graph_sq, layer_norm_sq]
  unfold freeTraceField
  rw [edge_curl_sq_gradient]
  norm_num [width]

end

end Max.TransferAlias

/-- info: 'Max.TransferAlias.no_uniform_first_order_free_trace_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.no_uniform_first_order_free_trace_field

/-- info: 'Max.TransferAlias.matching_trace_graph_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.matching_trace_graph_bound

/-- info: 'Max.TransferAlias.four_interval_field_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.four_interval_field_regression
