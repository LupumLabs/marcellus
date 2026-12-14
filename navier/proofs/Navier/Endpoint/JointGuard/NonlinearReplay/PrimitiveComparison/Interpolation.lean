import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Transfer
import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.RegisteredBudget

/-! A curvature budget for the linear interpolant on a physical cell. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set

private theorem chord_error_upper {f df ddf : ℝ → ℝ}
    {left right a b curvature : ℝ} (ordered : left ≤ right)
    (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b) (balance : a + b = 1)
    (continuous : ContinuousOn f (Icc left right))
    (first : ∀ x ∈ Ioo left right, HasDerivAt f (df x) x)
    (second : ∀ x ∈ Ioo left right, HasDerivAt df (ddf x) x)
    (bound : ∀ x ∈ Ioo left right, ddf x ≤ curvature) :
    let x := a * left + b * right
    a * f left + b * f right - f x ≤ curvature / 2 * (x - left) * (right - x) := by
  let q (x : ℝ) : ℝ := curvature / 2 * x ^ 2
  have qDeriv (x : ℝ) : HasDerivAt q (curvature * x) x := by
    refine (((hasDerivAt_id x).pow 2).const_mul (curvature / 2)).congr_deriv ?_
    change curvature / 2 * (2 * x ^ 1 * 1) = curvature * x
    ring
  have qContinuity : Continuous q := by unfold q; fun_prop
  have cvx : ConvexOn ℝ (Icc left right) (fun x => q x - f x) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => curvature * x - df x)
      (f'' := fun x => curvature - ddf x) (convex_Icc _ _) (qContinuity.continuousOn.sub continuous)
    · rw [interior_Icc]
      intro x within
      exact ((qDeriv x).sub (first x within)).hasDerivWithinAt
    · simp only [interior_Icc]
      intro x within
      have linear : HasDerivAt (fun t => curvature * t) curvature x := by
        simpa using (hasDerivAt_id x).const_mul curvature
      exact (linear.sub (second x within)).hasDerivWithinAt
    · simpa only [interior_Icc] using fun x within => sub_nonneg.mpr (bound x within)
  have chord := cvx.2 (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) aNonneg bNonneg balance
  dsimp only [smul_eq_mul] at chord
  have aEq : a = 1 - b := by linarith only [balance]
  have quadratic :
      a * q left + b * q right - q (a * left + b * right) =
        curvature / 2 * (a * left + b * right - left) * (right - (a * left + b * right)) := by
    rw [aEq]
    unfold q
    ring
  linarith only [chord, quadratic]

/-- Bound both signs of the interpolation error by the product of the two distances. -/
theorem abs_chord_error_le {f df ddf : ℝ → ℝ}
    {left right a b curvature : ℝ} (ordered : left ≤ right)
    (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b) (balance : a + b = 1)
    (continuous : ContinuousOn f (Icc left right))
    (first : ∀ x ∈ Ioo left right, HasDerivAt f (df x) x)
    (second : ∀ x ∈ Ioo left right, HasDerivAt df (ddf x) x)
    (bound : ∀ x ∈ Ioo left right, |ddf x| ≤ curvature) :
    let x := a * left + b * right
    |a * f left + b * f right - f x| ≤ curvature / 2 * (x - left) * (right - x) := by
  apply abs_le.mpr
  have upper := chord_error_upper ordered aNonneg bNonneg balance continuous first second
    (fun x within => (abs_le.mp (bound x within)).2)
  have lower := chord_error_upper ordered aNonneg bNonneg balance continuous.neg
    (fun x within => (first x within).neg) (fun x within => (second x within).neg)
    (fun x within => neg_le.mp (abs_le.mp (bound x within)).1)
  dsimp only at upper lower ⊢
  exact ⟨by linarith only [lower], upper⟩

open Navier.Endpoint.JointGuard.NonlinearReplay
open Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

private theorem interpolation_error {n : ℕ} (partition : FacePartition n) (v : Fin n → ℝ)
    {f df ddf : ℝ → ℝ} (continuous : ContinuousOn f (Icc 0 1))
    (first : ∀ x ∈ Ioo 0 1, HasDerivAt f (df x) x)
    (second : ∀ x ∈ Ioo 0 1, HasDerivAt df (ddf x) x)
    (curvature : ∀ x ∈ Ioo 0 1, |ddf x| ≤ 13 / 10) {error : ℝ}
    (nodal : ∀ j, |spatialPrimitive partition v (partition.face j) - f (partition.face j)| ≤ error)
    (i : Fin n) {x : ℝ} (within : x ∈ Icc (partition.left i) (partition.right i)) :
    |spatialPrimitive partition v x - f x| ≤
      error + (13 / 20) * ((x - partition.left i) * (partition.right i - x)) := by
  let left := partition.left i
  let right := partition.right i
  have ordered : left < right := partition.left_lt_right i
  have width := sub_pos.mpr ordered
  let θ := (x - left) / (right - left)
  have phase : θ ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr within.1) width.le,
      (div_le_one width).mpr (sub_le_sub_right within.2 _)⟩
  have affine : (1 - θ) * left + θ * right = x := by
    dsimp only [θ]
    field_simp [width.ne']
    ring
  have start : 0 ≤ left := partition.left_nonneg i
  have finish : right ≤ 1 := partition.right_le_one i
  have inside (y : ℝ) (hy : y ∈ Ioo left right) : y ∈ Ioo 0 1 :=
    ⟨start.trans_lt hy.1, hy.2.trans_le finish⟩
  have defect := abs_chord_error_le (f := f) (a := 1 - θ) (b := θ) ordered.le
    (sub_nonneg.mpr phase.2) phase.1 (by ring)
    (continuous.mono (Icc_subset_Icc start finish)) (fun y hy => first y (inside y hy))
    (fun y hy => second y (inside y hy)) (fun y hy => curvature y (inside y hy))
  dsimp only at defect
  rw [affine] at defect
  have numerical : |spatialPrimitive partition v x - blend θ (f left) (f right)| ≤ error := by
    rw [spatialPrimitive_interpolates partition v i within]
    exact (interpolated_error phase).trans (max_le (nodal i.castSucc) (nodal i.succ))
  calc
    _ ≤ |spatialPrimitive partition v x - blend θ (f left) (f right)| +
        |blend θ (f left) (f right) - f x| := abs_sub_le _ _ _
    _ ≤ error + (13 / 20) * ((x - left) * (right - x)) := by
      apply add_le_add numerical
      simpa only [blend, show ((13 : ℝ) / 10) / 2 = 13 / 20 by norm_num, mul_assoc] using defect

/-- A registered switch charges the reference's curvature on the actual old cell. -/
theorem smooth_registered_switch (n : ℕ) (shifted : Bool) (v : Fin (n + 1) → ℝ)
    {f df ddf : ℝ → ℝ} (continuous : ContinuousOn f (Icc 0 1))
    (first : ∀ x ∈ Ioo 0 1, HasDerivAt f (df x) x)
    (second : ∀ x ∈ Ioo 0 1, HasDerivAt df (ddf x) x)
    (curvature : ∀ x ∈ Ioo 0 1, |ddf x| ≤ 13 / 10) {error : ℝ}
    (nodal : ∀ j, |primitive (registeredVolumeMesh n shifted) v j -
      f ((registeredPartition (n+1) (Nat.succ_pos n) shifted).face j)| ≤ error)
    (i : Fin (n + 1)) (interior : 0 < i.val) :
    let positive := Nat.succ_pos n
    let x := (registeredPartition (n + 1) positive (!shifted)).left i
    let remapped := (registeredOverlap (n + 1) positive shifted).remap v
    |primitive (registeredVolumeMesh n (!shifted)) remapped i.castSucc - f x| ≤
      error + 13 / (60 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  let p (s : Bool) := registeredPartition (n + 1) (Nat.succ_pos n) s
  obtain ⟨j, lo, hi, product⟩ := RegisteredBudget.switch_face_geometry (Nat.succ_pos n) shifted i interior
  have nodalAt k : |spatialPrimitive (p shifted) v ((p shifted).face k) - f ((p shifted).face k)| ≤ error := by
    exact (spatialPrimitive_at_face (registeredVolumeMesh n shifted) (p shifted)
      (registered_width n shifted) v k).symm ▸ nodal k
  have remapAt : primitive (registeredVolumeMesh n (!shifted))
      ((registeredOverlap (n + 1) (Nat.succ_pos n) shifted).remap v) i.castSucc =
      spatialPrimitive (p shifted) v ((p (!shifted)).left i) := by
    rw [← registeredPartition_overlap_eq]
    exact remap_prefix (p shifted) (registeredVolumeMesh n (!shifted)) (p (!shifted))
      (registered_width n (!shifted)) v i.castSucc
  dsimp only
  rw [remapAt]
  refine (interpolation_error _ v continuous first second curvature nodalAt j ⟨lo, hi⟩).trans ?_
  calc
    _ ≤ error + (13 / 20) * (1 / (3 * (((n + 1 : ℕ) : ℝ)^2))) :=
      add_le_add (le_refl error) (mul_le_mul_of_nonneg_left product (by norm_num : (0 : ℝ) ≤ 13 / 20))
    _ = _ := by ring

private theorem width_upper {n : ℕ} (shifted : Bool) (i : Fin (n + 1)) :
    let p := registeredPartition (n + 1) (Nat.succ_pos n) shifted
    p.right i - p.left i ≤ 4 / (3 * (((n + 1 : ℕ) : ℝ))) := by
  have units : registeredFace (n + 1) shifted (i.val + 1) ≤
      registeredFace (n + 1) shifted i.val + 4 := by
    have l := (registeredFace_bounds (n + 1) shifted i.val).1
    have r := (registeredFace_bounds (n + 1) shifted (i.val + 1)).2
    omega
  have scaled : (registeredFace (n + 1) shifted (i.val + 1) : ℝ) ≤
      (registeredFace (n + 1) shifted i.val : ℝ) + 4 := by exact_mod_cast units
  have difference : (registeredFace (n + 1) shifted (i.val + 1) : ℝ) -
      (registeredFace (n + 1) shifted i.val : ℝ) ≤ 4 := by linarith only [scaled]
  simp only [registeredPartition, FacePartition.right, FacePartition.left, Fin.val_succ, Fin.val_castSucc,
    ← sub_div]
  exact div_le_div_of_nonneg_right difference (by positivity)

/-- Reconstruction adds a single chord charge on the queried cell. -/
theorem smooth_registered_query (n : ℕ) (shifted : Bool) (v : Fin (n + 1) → ℝ)
    {f df ddf : ℝ → ℝ} (continuous : ContinuousOn f (Icc 0 1))
    (first : ∀ x ∈ Ioo 0 1, HasDerivAt f (df x) x)
    (second : ∀ x ∈ Ioo 0 1, HasDerivAt df (ddf x) x)
    (curvature : ∀ x ∈ Ioo 0 1, |ddf x| ≤ 13 / 10) {error : ℝ}
    (nodal : ∀ j, |primitive (registeredVolumeMesh n shifted) v j -
      f ((registeredPartition (n+1) (Nat.succ_pos n) shifted).face j)| ≤ error)
    {x : ℝ} (within : x ∈ Icc 0 1) :
    |spatialPrimitive (registeredPartition (n + 1) (Nat.succ_pos n) shifted) v x - f x| ≤
      error + 13 / (45 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  let p := registeredPartition (n + 1) (Nat.succ_pos n) shifted
  obtain ⟨i, cell⟩ := exists_cell p within
  have nodalAt j : |spatialPrimitive p v (p.face j) - f (p.face j)| ≤ error := by
    exact (spatialPrimitive_at_face (registeredVolumeMesh n shifted) p
      (registered_width n shifted) v j).symm ▸ nodal j
  refine (interpolation_error p v continuous first second curvature nodalAt i cell).trans ?_
  let h := (4 : ℝ) / (3 * (((n + 1 : ℕ) : ℝ)))
  have width : p.right i - p.left i ≤ h := width_upper shifted i
  have ordered : 0 ≤ p.right i - p.left i := sub_nonneg.mpr (p.left_lt_right i).le
  have square : (p.right i - p.left i)^2 ≤ h^2 := by gcongr
  have product : (x - p.left i) * (p.right i - x) ≤ h^2 / 4 := by
    nlinarith only [square, sq_nonneg (2*x - p.left i - p.right i)]
  calc
    _ ≤ error + (13 / 20) * (h^2 / 4) := add_le_add (le_refl error)
      (mul_le_mul_of_nonneg_left product (by norm_num : (0 : ℝ) ≤ 13 / 20))
    _ = _ := by dsimp only [h]; ring

end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
