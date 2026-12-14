import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Step

/-! The cumulative mass of geometric overlap remaps. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set DirectionalBenchmark.Replay

noncomputable section

private def clipped {n : ℕ} (A : FacePartition n) (i : Fin n) (x : ℝ) :=
  min (A.right i) (max (A.left i) x)

private theorem clipped_below {n : ℕ} (A : FacePartition n) (i : Fin n) {x : ℝ} (h : x ≤ A.left i) :
    clipped A i x = A.left i := by
  rw [clipped,max_eq_left h,min_eq_right (A.left_lt_right i).le]

private theorem clipped_above {n : ℕ} (A : FacePartition n) (i : Fin n) {x : ℝ} (h : A.right i ≤ x) :
    clipped A i x = A.right i := by
  rw [clipped,max_eq_right ((A.left_lt_right i).le.trans h),min_eq_left h]

private theorem clipped_inside {n : ℕ} (A : FacePartition n) (i : Fin n) {x : ℝ}
    (h : x ∈ Icc (A.left i) (A.right i)) : clipped A i x = x := by
  rw [clipped,max_eq_right h.1,min_eq_right h.2]

/-- Primitive of a physical piecewise-constant density at an arbitrary coordinate. -/
def spatialPrimitive {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ) (x : ℝ) :=
  ∑ i, (clipped A i x - A.left i)*v i

theorem spatialPrimitive_zero {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ) :
    spatialPrimitive A v 0 = 0 := by
  simp [spatialPrimitive,fun i => clipped_below A i (A.left_nonneg i)]

theorem spatialPrimitive_on_cell {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (A.left i) (A.right i)) :
    spatialPrimitive A v x = spatialPrimitive A v (A.left i)+(x-A.left i)*v i := by
  apply eq_add_of_sub_eq'
  unfold spatialPrimitive
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [clipped_inside A i hx,clipped_below A i le_rfl]; ring
  · intro k _ ne
    rcases lt_or_gt_of_ne ne with h | h
    · have before := A.right_le_left h
      rw [clipped_above A k (before.trans hx.1),clipped_above A k before,sub_self]
    · have after := A.right_le_left h
      rw [clipped_below A k (hx.2.trans after),clipped_below A k ((A.left_lt_right i).le.trans after),
        sub_self]
  · simp

theorem spatialPrimitive_interpolates {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ) (i : Fin n)
    {x : ℝ} (hx : x ∈ Icc (A.left i) (A.right i)) :
    spatialPrimitive A v x = blend ((x-A.left i)/(A.right i-A.left i))
      (spatialPrimitive A v (A.left i)) (spatialPrimitive A v (A.right i)) := by
  rw [spatialPrimitive_on_cell A v i hx,
    spatialPrimitive_on_cell A v i ⟨(A.left_lt_right i).le,le_rfl⟩]
  unfold blend
  field_simp [(sub_pos.mpr (A.left_lt_right i)).ne']
  ring

theorem spatialPrimitive_at_face (mesh : VolumeMesh) (A : FacePartition (mesh.interiorFaces+1))
    (width : ∀ i, mesh.volume i = A.right i - A.left i) (v : mesh.Cell → ℝ) (j : mesh.Face) :
    spatialPrimitive A v (A.face j) = primitive mesh v j := by
  induction j using Fin.induction with
  | zero => rw [A.first,spatialPrimitive_zero]; simp [primitive]
  | succ i ih =>
    rw [primitive_succ,width,← ih]
    exact spatialPrimitive_on_cell A v i ⟨(A.left_lt_right i).le,le_rfl⟩

private theorem intersection_increment {n m : ℕ} (A : FacePartition n) (B : FacePartition m)
    (i : Fin n) (j : Fin m) :
    clipped A i (B.right j)-clipped A i (B.left j) = A.length B i j := by
  have ha := (A.left_lt_right i).le
  have hb := (B.left_lt_right j).le
  simp only [clipped,FacePartition.length,min_def,max_def]
  split_ifs <;> linarith

theorem remap_cell_mass {n m : ℕ} (A : FacePartition n) (B : FacePartition m)
    (v : Fin n → ℝ) (j : Fin m) :
    spatialPrimitive A v (B.right j) - spatialPrimitive A v (B.left j) =
      (B.right j-B.left j)*(A.overlap B).remap v j := by
  unfold spatialPrimitive Overlap.remap
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul,sub_sub_sub_cancel_right,intersection_increment]
  change A.length B i j*v i = (B.right j-B.left j)*(A.length B i j/(B.right j-B.left j)*v i)
  field_simp [(sub_pos.mpr (B.left_lt_right j)).ne']

/-- Each prefix after exact physical overlap is the old primitive at the new face. -/
theorem remap_prefix {n : ℕ} (A : FacePartition n) (mesh : VolumeMesh)
    (B : FacePartition (mesh.interiorFaces+1)) (width : ∀ i, mesh.volume i = B.right i - B.left i)
    (v : Fin n → ℝ) (j : mesh.Face) :
    primitive mesh ((A.overlap B).remap v) j = spatialPrimitive A v (B.face j) := by
  induction j using Fin.induction with
  | zero => rw [B.first,spatialPrimitive_zero]; simp [primitive]
  | succ i ih =>
    rw [primitive_succ,ih,width]
    change spatialPrimitive A v (B.left i)+_ = spatialPrimitive A v (B.right i)
    linarith only [remap_cell_mass A B v i]

theorem exists_cell {n : ℕ} (A : FacePartition (n+1)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i, x ∈ Icc (A.left i) (A.right i) := by
  by_contra no
  have outside (i : Fin (n+1)) : x ∉ Icc (A.left i) (A.right i) := fun h => no ⟨i,h⟩
  have below (j : Fin (n+2)) : A.face j ≤ x := by
    induction j using Fin.induction with
    | zero => simpa only [A.first] using hx.1
    | succ i ih => exact (lt_of_not_ge fun h => outside i ⟨ih,h⟩).le
  apply outside (Fin.last n)
  refine ⟨below _,?_⟩
  change x ≤ A.face (Fin.last (n+1))
  rw [A.last]
  exact hx.2

theorem remap_primitive_nonexpansive (old new : VolumeMesh)
    (A : FacePartition (old.interiorFaces+1)) (B : FacePartition (new.interiorFaces+1))
    (oldWidth : ∀ i, old.volume i = A.right i-A.left i)
    (newWidth : ∀ i, new.volume i = B.right i-B.left i)
    (v w : old.Cell → ℝ) {E : ℝ} (bound : ∀ i, |primitive old v i-primitive old w i| ≤ E)
    (j : new.Face) :
    |primitive new ((A.overlap B).remap v) j-primitive new ((A.overlap B).remap w) j| ≤ E := by
  rw [remap_prefix A new B newWidth,remap_prefix A new B newWidth]
  have pos : B.face j ∈ Icc 0 1 := ⟨B.first ▸ B.increasing.monotone (Fin.zero_le j),
    B.last ▸ B.increasing.monotone (Fin.le_last j)⟩
  obtain ⟨i,hin⟩ := exists_cell A pos
  rw [spatialPrimitive_interpolates A v i hin,spatialPrimitive_interpolates A w i hin]
  have width := sub_pos.mpr (A.left_lt_right i)
  have wt : (B.face j-A.left i)/(A.right i-A.left i) ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hin.1) width.le,(div_le_one width).mpr (sub_le_sub_right hin.2 _)⟩
  refine (interpolated_error wt).trans (max_le ?_ ?_)
  · simpa only [FacePartition.left,spatialPrimitive_at_face old A oldWidth] using bound i.castSucc
  · simpa only [FacePartition.right,spatialPrimitive_at_face old A oldWidth] using bound i.succ

theorem registered_width (n : ℕ) (shifted : Bool) (i : Fin (n + 1)) :
    let p := registeredPartition (n + 1) (Nat.succ_pos n) shifted
    (registeredVolumeMesh n shifted).volume i = p.right i - p.left i := by
  let p := registeredPartition (n + 1) (Nat.succ_pos n) shifted
  change (registeredOverlap (n + 1) (Nat.succ_pos n) shifted).oldMass i = p.right i - p.left i
  rw [registeredPartition_right, registeredPartition_left]
  exact registered_oldMass_width ..

abbrev scheduledPartition (blocks : ℕ+) (shifted : Bool) :
    FacePartition ((scheduledVolumeMesh blocks shifted).interiorFaces + 1) :=
  registeredPartition _ (Nat.succ_pos _) shifted

@[simp] theorem scheduledPartition_face (blocks : ℕ+) (shifted : Bool)
    (i : (scheduledVolumeMesh blocks shifted).Face) :
    (scheduledPartition blocks shifted).face i = scheduledFacePosition blocks shifted i := by
  unfold scheduledPartition registeredPartition scheduledFacePosition
  simp only [scheduledVolumeMesh_count, Nat.cast_mul, Nat.cast_ofNat]

theorem registered_primitive_last (n : ℕ) (shifted : Bool) (v : Fin (n + 1) → ℝ) :
    spatialPrimitive (registeredPartition (n + 1) (Nat.succ_pos n) shifted) v 1 =
      primitive (registeredVolumeMesh n shifted) v (Fin.last (n + 1)) := by
  let partition := registeredPartition (n + 1) (Nat.succ_pos n) shifted
  rw [← partition.last]
  exact spatialPrimitive_at_face (registeredVolumeMesh n shifted) partition
    (registered_width n shifted) v _

theorem registered_remap_last (n : ℕ) (shifted : Bool) (v : Fin (n + 1) → ℝ) :
    primitive (registeredVolumeMesh n (!shifted))
        ((registeredOverlap (n + 1) (Nat.succ_pos n) shifted).remap v) (Fin.last (n + 1)) =
      primitive (registeredVolumeMesh n shifted) v (Fin.last (n + 1)) := by
  exact (registeredSwitch n shifted).overlap.remap_conservative v

theorem registered_remap_primitive_nonexpansive (n : ℕ) (shifted : Bool) (v w : Fin (n+1) → ℝ)
    {E : ℝ} (bound : ∀ i, |primitive (registeredVolumeMesh n shifted) v i -
      primitive (registeredVolumeMesh n shifted) w i| ≤ E) (j : (registeredVolumeMesh n (!shifted)).Face) :
    let R := DirectionalBenchmark.Replay.registeredOverlap (n+1) (Nat.succ_pos n) shifted
    |primitive (registeredVolumeMesh n (!shifted)) (R.remap v) j -
      primitive (registeredVolumeMesh n (!shifted)) (R.remap w) j| ≤ E := by
  let A (s : Bool) := registeredPartition (n+1) (Nat.succ_pos n) s
  dsimp only
  rw [← registeredPartition_overlap_eq (n+1) (Nat.succ_pos n) shifted]
  exact remap_primitive_nonexpansive
    (registeredVolumeMesh n shifted) (registeredVolumeMesh n (!shifted)) (A shifted) (A (!shifted))
    (registered_width n shifted) (registered_width n (!shifted)) v w bound j

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
