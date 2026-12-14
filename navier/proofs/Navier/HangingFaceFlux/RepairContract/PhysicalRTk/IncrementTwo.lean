import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.SixTests
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.TopMode

/-! Increment-two detection at every order. For `k + 2 ≤ t`, a padded field of `V_k` with zero
`pairMatrix k t` work against every continuous test of `T_t = ker continuityMatrix t` on the six
rectangles lies in `nativeKernel five k` (`increment_detects`); with `six_native_work_zero` this
characterizes `nativeKernel five k` (`increment_kernel`). The proof reads the work through
`six_green_identity` as the native row sum and kills the rows in order: cell bubbles give the
divergence rows, then the lifts across the six interior faces and on the nine exterior segments
give the face and exterior rows, by injectivity of the bubble-weighted moment form `bw`. No vertex
lift is used. On `C0` the bubble and the west lift live on `R00`, where the lower-half restriction
is diagonal. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Finset Matrix

/-- The fifteen interior-face and exterior row families of the five cells. -/
inductive Face
  | v01 | v02 | v13 | v24 | h12 | h34 | w0 | e3 | e4 | s0 | s1 | s3 | n0 | n2 | n4
  deriving DecidableEq

/-- The native row of degree `m` of a face family. -/
def Face.row : Face → ℕ → Row
  | .v01, m => .vtrace 0 1 (some 0) 0 m
  | .v02, m => .vtrace 0 2 (some 1) 0 m
  | .v13, m => .vtrace 1 3 none 0 m
  | .v24, m => .vtrace 2 4 none 0 m
  | .h12, m => .htrace 1 2 1 m
  | .h34, m => .htrace 3 4 1 m
  | .w0, m => .normal 0 .west m
  | .e3, m => .normal 3 .east m
  | .e4, m => .normal 4 .east m
  | .s0, m => .normal 0 .south m
  | .s1, m => .normal 1 .south m
  | .s3, m => .normal 3 .south m
  | .n0, m => .normal 0 .north m
  | .n2, m => .normal 2 .north m
  | .n4, m => .normal 4 .north m

/-- The face families in the order of `nativeRows five k`. -/
def faceList : List Face :=
  [.v01, .v02, .v13, .v24, .h12, .h34, .w0, .e3, .e4, .s0, .s1, .s3, .n0, .n2, .n4]

/-- The detecting test of a face family: the lift across the matching face of the six rectangles,
or the one-sided lift on the matching exterior segment (`R00` for the west side of `C0`, `R01` for
its north side). -/
def Face.test (t : ℕ) : Face → Fin (t - 1) → Fin (scalarSize 6 t) → ℚ
  | .v01 => vfaceLift t ⟨0, by decide⟩ ⟨2, by decide⟩
  | .v02 => vfaceLift t ⟨1, by decide⟩ ⟨3, by decide⟩
  | .v13 => vfaceLift t ⟨2, by decide⟩ ⟨4, by decide⟩
  | .v24 => vfaceLift t ⟨3, by decide⟩ ⟨5, by decide⟩
  | .h12 => hfaceLift t ⟨2, by decide⟩ ⟨3, by decide⟩
  | .h34 => hfaceLift t ⟨4, by decide⟩ ⟨5, by decide⟩
  | .w0 => edgeLift t ⟨0, by decide⟩ .west
  | .e3 => edgeLift t ⟨4, by decide⟩ .east
  | .e4 => edgeLift t ⟨5, by decide⟩ .east
  | .s0 => edgeLift t ⟨0, by decide⟩ .south
  | .s1 => edgeLift t ⟨2, by decide⟩ .south
  | .s3 => edgeLift t ⟨4, by decide⟩ .south
  | .n0 => edgeLift t ⟨1, by decide⟩ .north
  | .n2 => edgeLift t ⟨3, by decide⟩ .north
  | .n4 => edgeLift t ⟨5, by decide⟩ .north

/-- The factor of `bw m i` in the row test of the detecting test: the side length, signed on
exterior segments, with the factor `1/(2·2^m)` of the lower half of `C0` on its west side. -/
def Face.weight : Face → ℕ → ℚ
  | .w0, m => -(1 / (2 * 2 ^ m))
  | .s0, _ => -1
  | .n0, _ => 1
  | .s1, _ => -(1 / 2)
  | .s3, _ => -(1 / 2)
  | _, _ => 1 / 2

theorem Face.weight_ne (F : Face) (m : ℕ) : F.weight m ≠ 0 := by
  cases F <;> simp [Face.weight]

theorem Face.test_mem (t : ℕ) :
    ∀ (F : Face) (i : Fin (t - 1)), F.test t i ∈ LinearMap.ker (continuityMatrix t).mulVecLin
  | .v01, i => vfaceLift_mem t _ _ i (by decide)
  | .v02, i => vfaceLift_mem t _ _ i (by decide)
  | .v13, i => vfaceLift_mem t _ _ i (by decide)
  | .v24, i => vfaceLift_mem t _ _ i (by decide)
  | .h12, i => hfaceLift_mem t _ _ i (by decide)
  | .h34, i => hfaceLift_mem t _ _ i (by decide)
  | .w0, i => edgeLift_mem t _ _ i (by decide)
  | .e3, i => edgeLift_mem t _ _ i (by decide)
  | .e4, i => edgeLift_mem t _ _ i (by decide)
  | .s0, i => edgeLift_mem t _ _ i (by decide)
  | .s1, i => edgeLift_mem t _ _ i (by decide)
  | .s3, i => edgeLift_mem t _ _ i (by decide)
  | .n0, i => edgeLift_mem t _ _ i (by decide)
  | .n2, i => edgeLift_mem t _ _ i (by decide)
  | .n4, i => edgeLift_mem t _ _ i (by decide)

theorem nativeRows_eq (k : ℕ) :
    nativeRows five k = divRows 5 k ++ faceList.flatMap fun F => (List.range (k + 1)).map F.row := by
  simp [nativeRows, vtraceRows, htraceRows, normalRows, five, faceList]
  rfl

/-! ### The native row sum of a moment table -/

section Work

variable (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)

/-- The native row sum with the row tests of `μ`; by `six_green_identity` it is the work of a
continuous six-rectangle test `v` for `μ = sixMoments t v`. -/
def nativeWork (μ : Moments) : ℚ :=
  ((nativeRows five k).map fun row => rowValue five k row ξ * μ.rowTest row).sum

/-- The divergence rows of the native row sum. -/
def divPart (μ : Moments) : ℚ :=
  ∑ r ∈ range 5, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
    rowValue five k (.div r a b) ξ * μ.rowTest (.div r a b)

/-- The face and exterior rows of the native row sum. -/
def facePart (μ : Moments) : ℚ :=
  (faceList.map fun F => ∑ m ∈ range (k + 1), rowValue five k (F.row m) ξ * μ.rowTest (F.row m)).sum

theorem nativeWork_split (μ : Moments) : nativeWork k ξ μ = divPart k ξ μ + facePart k ξ μ := by
  rw [nativeWork, nativeRows_eq, List.map_append, List.sum_append, list_sum_flatMap]
  congr 1
  · simp only [divRows, list_sum_flatMap, List.map_map, Function.comp_def, list_sum_range]
    rfl
  · simp only [facePart, List.map_map, Function.comp_def, list_sum_range]

theorem divPart_zero (hdiv : ∀ r < 5, ∀ a < k + 1, ∀ b < k + 1, rowValue five k (.div r a b) ξ = 0)
    (μ : Moments) : divPart k ξ μ = 0 :=
  sum_eq_zero fun r hr => sum_eq_zero fun a ha => sum_eq_zero fun b hb => by
    rw [hdiv r (mem_range.mp hr) a (mem_range.mp ha) b (mem_range.mp hb), zero_mul]

theorem tie0_diag (x : ℕ) (f : ℕ → ℚ) :
    ∑ m ∈ range (x + 1), tieCoeff (some 0) x m * f m = f x / 2 ^ x := by
  rw [sum_eq_single x]
  · simp [tieCoeff, div_eq_mul_inv, mul_comm]
  · intro m hm hmx
    have hlt : m < x := by rw [mem_range] at hm; omega
    simp [tieCoeff, zero_pow (show x - m ≠ 0 by omega), show m ≤ x by omega]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- A test with zero trace moments on every rectangle has zero face and exterior part. -/
theorem facePart_traceFree (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)
    (htr : ∀ ρ < 6, ∀ σ m, traceMoment t v ρ σ m = 0) : facePart k ξ (sixMoments t v) = 0 := by
  simp [facePart, faceList, Face.row, Moments.rowTest, sixMoments, westMoment_eq, eastMoment_eq,
    southMoment_eq, northMoment_eq, htr]

theorem Face.work (t : ℕ) (hdiv : ∀ r < 5, ∀ a < k + 1, ∀ b < k + 1,
    rowValue five k (.div r a b) ξ = 0) (F : Face) (i : Fin (t - 1)) :
    nativeWork k ξ (sixMoments t (F.test t i)) =
      ∑ m ∈ range (k + 1), rowValue five k (F.row m) ξ * (F.weight m * bw m i) := by
  rw [nativeWork_split, divPart_zero k ξ hdiv, zero_add]
  cases F
  all_goals simp [facePart, faceList, Face.row, Face.test, Face.weight, Moments.rowTest, sixMoments,
    westMoment_eq, eastMoment_eq, southMoment_eq, northMoment_eq, edgeLift_traceMoment,
    vfaceLift_traceMoment, hfaceLift_traceMoment, tie0_diag, Mesh.hx, Mesh.hy, five]
  all_goals exact sum_congr rfl fun m _ => by ring

theorem bubble0_work (t : ℕ) (i j : Fin (t - 1)) :
    nativeWork k ξ (sixMoments t (bubbleTest t ⟨0, by decide⟩ i j)) =
      -(1 / 2) * ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        rowValue five k (.div 0 a b) ξ / 2 ^ b * (bw a i * bw b j) := by
  rw [nativeWork_split, facePart_traceFree k ξ t _
    fun ρ hρ σ m => bubbleTest_traceMoment t _ i j ρ σ m hρ, add_zero, divPart, sum_range_five]
  simp [Moments.rowTest, sixMoments, bubbleTest_cellMoment, tie0_diag, Mesh.hx, Mesh.hy, five,
    mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem bubble_fine_work (t r0 : ℕ) (h1 : 1 ≤ r0) (h4 : r0 ≤ 4) (i j : Fin (t - 1)) :
    nativeWork k ξ (sixMoments t (bubbleTest t ⟨r0 + 1, by omega⟩ i j)) =
      -(five.hx r0 * five.hy r0) * ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        rowValue five k (.div r0 a b) ξ * (bw a i * bw b j) := by
  rw [nativeWork_split, facePart_traceFree k ξ t _
    fun ρ hρ σ m => bubbleTest_traceMoment t _ i j ρ σ m hρ, add_zero, divPart, sum_range_five]
  interval_cases r0
  all_goals simp [Moments.rowTest, sixMoments, bubbleTest_cellMoment, Mesh.hx, Mesh.hy, five, mul_sum]
  all_goals exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end Work

/-- Every native row value zero, with the padding, puts the field in `nativeKernel five k`. -/
theorem mem_nativeKernel_of_rows (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k)
    (hdiv : ∀ r < 5, ∀ a < k + 1, ∀ b < k + 1, rowValue five k (.div r a b) ξ = 0)
    (hface : ∀ F : Face, ∀ m < k + 1, rowValue five k (F.row m) ξ = 0) :
    ξ ∈ nativeKernel five k := by
  show ξ ∈ LinearMap.ker (padded five k (nativeRows five k)).mulVecLin
  rw [ker_padded, mem_ker_listMatrix_iff]
  intro row hrow
  show rowValue five k row ξ = 0
  rcases List.mem_append.mp hrow with hp | hn
  · exact rowValue_eq_zero_of_mem five k _ ξ hξ row hp
  · rw [nativeRows_eq] at hn
    rcases List.mem_append.mp hn with hd | hf
    · simp only [divRows, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := hd
      exact hdiv r hr a ha b hb
    · obtain ⟨F, _, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      exact hface F m (List.mem_range.mp hm')

/-- Detection at every order and every test degree `t ≥ k + 2`: zero work against `T_t` puts a
padded field of `V_k` in `nativeKernel five k`. -/
theorem increment_detects (k t : ℕ) (ht : k + 2 ≤ t) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k)
    (hw : ∀ v ∈ LinearMap.ker (continuityMatrix t).mulVecLin, v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = 0) :
    ξ ∈ nativeKernel five k := by
  have hW : ∀ v ∈ LinearMap.ker (continuityMatrix t).mulVecLin, nativeWork k ξ (sixMoments t v) = 0 :=
    fun v hv => (six_green_identity k t ξ hξ v hv).symm.trans (hw v hv)
  have hdiv : ∀ r < 5, ∀ a < k + 1, ∀ b < k + 1, rowValue five k (.div r a b) ξ = 0 := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h2 := bw2_injective (k + 1) (fun a b => rowValue five k (.div 0 a b) ξ / 2 ^ b)
        fun i' hi' j' hj' => by
          have h := hW _ (bubbleTest_mem t ⟨0, by decide⟩ ⟨i', by omega⟩ ⟨j', by omega⟩)
          rw [bubble0_work] at h
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      intro a ha b hb
      have := h2 a ha b hb
      simp only [div_eq_zero_iff, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
        or_false] at this
      exact this
    · have h2 := bw2_injective (k + 1) (fun a b => rowValue five k (.div r a b) ξ)
        fun i' hi' j' hj' => by
          have h := hW _ (bubbleTest_mem t ⟨r + 1, by omega⟩ ⟨i', by omega⟩ ⟨j', by omega⟩)
          rw [bubble_fine_work k ξ t r hr0 (by omega)] at h
          refine (mul_eq_zero.mp h).resolve_left ?_
          exact neg_ne_zero.mpr (mul_ne_zero (five_hx_ne r hr) (five_hy_ne r hr))
      exact h2
  have hface : ∀ F : Face, ∀ m < k + 1, rowValue five k (F.row m) ξ = 0 := by
    intro F
    have hy := bw_injective (k + 1) (fun m => rowValue five k (F.row m) ξ * F.weight m)
      fun i hi => by
        have h := hW _ (Face.test_mem t F ⟨i, by omega⟩)
        rw [Face.work k ξ t hdiv] at h
        rw [← h]
        exact sum_congr rfl fun m _ => by ring
    intro m hm
    exact (mul_eq_zero.mp (hy m hm)).resolve_right (Face.weight_ne F m)
  exact mem_nativeKernel_of_rows k ξ hξ hdiv hface

/-- Increment two detects at every order: zero work against `T_{k+2}` puts a padded field of `V_k`
in `nativeKernel five k`. -/
theorem increment_two_detects (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k)
    (hw : ∀ v ∈ LinearMap.ker (continuityMatrix (k + 2)).mulVecLin,
      v ⬝ᵥ (pairMatrix k (k + 2) *ᵥ ξ) = 0) :
    ξ ∈ nativeKernel five k :=
  increment_detects k (k + 2) le_rfl ξ hξ hw

/-- For `t ≥ k + 2`, `nativeKernel five k` is exactly the set of fields of `rtSpace five k` with
zero `pairMatrix k t` work against `ker continuityMatrix t`. -/
theorem increment_kernel (k t : ℕ) (ht : k + 2 ≤ t) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ξ ∈ nativeKernel five k ↔ ξ ∈ rtSpace five k ∧
      ∀ v ∈ LinearMap.ker (continuityMatrix t).mulVecLin, v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = 0 :=
  ⟨fun h => ⟨padded_le_rtSpace five k _ h, fun v hv => six_native_work_zero k t ξ h v hv⟩,
    fun h => increment_detects k t ht ξ h.1 h.2⟩

/-- The characterization at `t = k + 2`. -/
theorem increment_two_kernel (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ξ ∈ nativeKernel five k ↔ ξ ∈ rtSpace five k ∧
      ∀ v ∈ LinearMap.ker (continuityMatrix (k + 2)).mulVecLin,
        v ⬝ᵥ (pairMatrix k (k + 2) *ᵥ ξ) = 0 :=
  increment_kernel k (k + 2) le_rfl ξ

/-! ### Controls -/

/-- Control, every `k`: at test degree `k + 1` detection fails. The top mode `topModeField k` has
zero work against every test of degree `k + 1` (`topModeField_pair_zero`) and lies outside
`nativeKernel five k` (`topModeField_not_native`). -/
theorem increment_one_not_detects (k : ℕ) : ∃ ξ ∈ rtSpace five k,
    (∀ v ∈ LinearMap.ker (continuityMatrix (k + 1)).mulVecLin,
      v ⬝ᵥ (pairMatrix k (k + 1) *ᵥ ξ) = 0) ∧ ξ ∉ nativeKernel five k :=
  ⟨topModeField k, topModeField_mem_rtSpace k,
    fun v _ => by rw [topModeField_pair_zero, dotProduct_zero], topModeField_not_native k⟩

/-- Continuity rows of the six rectangles without the seam `R00 | R01`. -/
def seamFreeRows (t : ℕ) : List ScalarRow :=
  six.vfaces.flatMap (fun f => (List.range (t + 1)).map fun m => ScalarRow.vcont f.1 f.2.1 m) ++
    [(2, 3), (4, 5)].flatMap (fun f => (List.range (t + 1)).map fun m => ScalarRow.hcont f.1 f.2 m)

/-- The entry of a scalar row at a flat scalar index. -/
def scalarEnt (t : ℕ) (row : ScalarRow) (j : ℕ) : ℚ :=
  match decodeScalar t j with
  | (ρ, e, d) => row.entry ρ e d

/-- Its kernel: broken scalars continuous across every interior face except the seam. -/
def seamFreeMatrix (t : ℕ) : Matrix (Fin (seamFreeRows t).length) (Fin (scalarSize 6 t)) ℚ :=
  listMatrix (scalarEnt t) (seamFreeRows t) (scalarSize 6 t)

theorem ker_continuity_le_seamFree (t : ℕ) :
    LinearMap.ker (continuityMatrix t).mulVecLin ≤ LinearMap.ker (seamFreeMatrix t).mulVecLin := by
  intro v hv
  rw [seamFreeMatrix, mem_ker_listMatrix_iff]
  intro row hrow
  have hrow' : row ∈ continuityRows t := by
    rcases List.mem_append.mp hrow with h | h
    · exact List.mem_append_left _ h
    · obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp [six], hm⟩)
  rw [← cont_zero t v hv row hrow']
  exact sum_scalar 6 t row.entry v

/-- Control: without the seam rows the test space is larger, so detection still holds. -/
theorem increment_detects_seamFree (k t : ℕ) (ht : k + 2 ≤ t)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) (hξ : ξ ∈ rtSpace five k)
    (hw : ∀ v ∈ LinearMap.ker (seamFreeMatrix t).mulVecLin, v ⬝ᵥ (pairMatrix k t *ᵥ ξ) = 0) :
    ξ ∈ nativeKernel five k :=
  increment_detects k t ht ξ hξ fun v hv => hw v (ker_continuity_le_seamFree t hv)

/-- The field `rot ψ` of `ψ = x(1-x)y(1-y)` on `C0`, zero on the fine cells, as a padded field of
`V_1`. -/
def seamControlField : Fin (fieldSize five.rects.length 1) → ℚ :=
  toVec _ [(3, 1), (4, -2), (6, -1), (7, 2), (10, -1), (11, 1), (13, 2), (14, -2)]

/-- The test `1 - X` on `R01`, zero elsewhere: continuous across every interior face except the
seam. -/
def seamControlTest : Fin (scalarSize 6 3) → ℚ := toVec _ [(16, 1), (20, -1)]

set_option maxRecDepth 100000 in
theorem seamControlField_mem : seamControlField ∈ nativeKernel five 1 := by
  show seamControlField ∈ LinearMap.ker (padded five 1 (nativeRows five 1)).mulVecLin
  rw [ker_padded]
  exact toVec_mem_ker _ _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem seamControlTest_mem : seamControlTest ∈ LinearMap.ker (seamFreeMatrix 3).mulVecLin :=
  toVec_mem_ker _ _ _ _ (by decide +kernel)

theorem seamControlTest_not_cont : seamControlTest ∉ LinearMap.ker (continuityMatrix 3).mulVecLin := by
  intro h
  have := cont_hcont 3 seamControlTest h 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by simp [six]) 0 (by norm_num)
  revert this
  decide +kernel

set_option maxRecDepth 100000 in
/-- Instance `k = 1`, `t = 3`: the work of the seam control is `1/24`. -/
theorem seamControl_work : seamControlTest ⬝ᵥ (pairMatrix 1 3 *ᵥ seamControlField) = 1 / 24 := by
  rw [seamControlTest, toVec_dotProduct]
  simp only [seamControlField, mulVec_toVec]
  decide +kernel

/-- Control at `k = 1`, `t = 3`: without the seam rows the characterization fails. A field of
`nativeKernel five 1` does nonzero work against a test continuous across every interior face
except the seam. -/
theorem seam_needed : ∃ ξ ∈ nativeKernel five 1, ∃ v ∈ LinearMap.ker (seamFreeMatrix 3).mulVecLin,
    v ∉ LinearMap.ker (continuityMatrix 3).mulVecLin ∧ v ⬝ᵥ (pairMatrix 1 3 *ᵥ ξ) ≠ 0 :=
  ⟨seamControlField, seamControlField_mem, seamControlTest, seamControlTest_mem,
    seamControlTest_not_cont, by rw [seamControl_work]; norm_num⟩

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
