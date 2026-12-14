import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Transfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Weak observations of the spatial primitive error on the registered mesh. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set MeasureTheory DirectionalBenchmark DirectionalBenchmark.Replay

noncomputable section

private theorem continuous_spatialPrimitive {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ) :
    Continuous (spatialPrimitive A v) := by
  change Continuous (fun x => ∑ i, (min (A.right i) (max (A.left i) x) - A.left i) * v i)
  fun_prop

private theorem spatialPrimitive_hasDerivWithinAt_cell {n : ℕ}
    (A : FacePartition n) (v : Fin n → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (A.left i) (A.right i)) :
    HasDerivWithinAt (spatialPrimitive A v) (v i) (Icc (A.left i) (A.right i)) x := by
  have affine : HasDerivAt
      (fun y => spatialPrimitive A v (A.left i) + (y - A.left i) * v i) (v i) x := by
    simpa only [id_eq, one_mul] using
      ((((hasDerivAt_id x).sub_const (A.left i)).mul_const (v i)).const_add
        (spatialPrimitive A v (A.left i)))
  exact affine.hasDerivWithinAt.congr_of_mem (fun _ hy => spatialPrimitive_on_cell A v i hy) hx

private theorem sum_cell_integral {n : ℕ} (A : FacePartition n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    (∑ i : Fin n, ∫ x in A.left i..A.right i, f x) = ∫ x in (0 : ℝ)..1, f x := by
  let face (k : ℕ) : ℝ := A.face ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  have face_fin (j : Fin (n + 1)) : face j = A.face j := by
    unfold face
    congr 1
    exact Fin.ext (min_eq_left (Nat.lt_succ_iff.mp j.isLt))
  have left (i : Fin n) : face i = A.left i := face_fin i.castSucc
  have right (i : Fin n) : face (i.val + 1) = A.right i := face_fin i.succ
  have first : face 0 = 0 := (face_fin 0).trans A.first
  have last : face n = 1 := (face_fin (Fin.last n)).trans A.last
  have int (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (face k) (face (k + 1)) := by
    change IntervalIntegrable f volume (face (⟨k, hk⟩ : Fin n)) (face ((⟨k, hk⟩ : Fin n).val + 1))
    rw [left, right]
    exact (hf.mono (Icc_subset_Icc (A.left_nonneg _) (A.right_le_one _))).intervalIntegrable_of_Icc
      (A.left_lt_right _).le
  calc
    _ = ∑ i : Fin n, ∫ x in face i..face (i.val + 1), f x := by
      exact Finset.sum_congr rfl (fun i _ => by rw [left, right])
    _ = ∫ x in (face 0)..(face n), f x := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ x in face k..face (k + 1), f x)]
      exact intervalIntegral.sum_integral_adjacent_intervals int
    _ = _ := by rw [first, last]

/-- Cellwise integration by parts leaves only the two endpoint terms. -/
theorem integrated_cell_pairing_eq {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ)
    {density cumulative w dw : ℝ → ℝ}
    (hdensity : ContinuousOn density (Icc 0 1))
    (hcumulative : ∀ x ∈ Icc 0 1, HasDerivWithinAt cumulative (density x) (Icc 0 1) x)
    (hw : ∀ x, HasDerivAt w (dw x) x) (hdw : ContinuousOn dw (Icc 0 1)) :
    (∑ i : Fin n, (∫ x in A.left i..A.right i, w x) * v i) - (∫ x in (0 : ℝ)..1, w x * density x) =
      w 1 * (spatialPrimitive A v 1 - cumulative 1) -
        w 0 * (spatialPrimitive A v 0 - cumulative 0) -
        (∫ x in (0 : ℝ)..1, dw x * (spatialPrimitive A v x - cumulative x)) := by
  let error (x : ℝ) := spatialPrimitive A v x - cumulative x
  have herror : ContinuousOn error (Icc 0 1) :=
    (continuous_spatialPrimitive A v).continuousOn.sub
      (fun x hx => (hcumulative x hx).continuousWithinAt)
  have hwcont : Continuous w := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have hweighted : ContinuousOn (fun x => w x * density x) (Icc 0 1) :=
    hwcont.continuousOn.mul hdensity
  have cell (i : Fin n) :
      (∫ x in A.left i..A.right i, w x) * v i - (∫ x in A.left i..A.right i, w x * density x) =
        (w (A.right i) * error (A.right i) - w (A.left i) * error (A.left i)) -
          (∫ x in A.left i..A.right i, dw x * error x) := by
    have hle := (A.left_lt_right i).le
    have subset : Icc (A.left i) (A.right i) ⊆ Icc 0 1 :=
      Icc_subset_Icc (A.left_nonneg i) (A.right_le_one i)
    have derivative (x : ℝ) (hx : x ∈ Icc (A.left i) (A.right i)) :
        HasDerivWithinAt error (v i - density x) (Icc (A.left i) (A.right i)) x :=
      (spatialPrimitive_hasDerivWithinAt_cell A v i hx).sub ((hcumulative x (subset hx)).mono subset)
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := w) (u' := dw) (v := error) (v' := fun x => v i - density x)
      (a := A.left i) (b := A.right i)
      (fun x _ => (hw x).hasDerivWithinAt)
      (by simpa only [uIcc_of_le hle] using derivative)
      ((hdw.mono subset).intervalIntegrable_of_Icc hle)
      (((continuousOn_const.sub hdensity).mono subset).intervalIntegrable_of_Icc hle)
    simp_rw [mul_sub] at parts
    rw [intervalIntegral.integral_sub (f := fun x => w x * v i) (g := fun x => w x * density x)
      ((hwcont.mul continuous_const).intervalIntegrable ..)
      ((hweighted.mono subset).intervalIntegrable_of_Icc hle),
      intervalIntegral.integral_mul_const] at parts
    exact parts
  let edge (j : Fin (n + 1)) := w (A.face j) * error (A.face j)
  have telescope :
      (∑ i : Fin n, (w (A.right i) * error (A.right i) - w (A.left i) * error (A.left i))) =
        w 1 * error 1 - w 0 * error 0 := by
    change (∑ i : Fin n, (edge i.succ - edge i.castSucc)) = _
    calc
      _ = edge (Fin.last n) - edge 0 := by
        rw [Finset.sum_sub_distrib]
        linarith only [Fin.sum_univ_succ edge, Fin.sum_univ_castSucc edge]
      _ = _ := by simp only [edge, A.first, A.last]
  calc
    _ = ∑ i : Fin n, ((∫ x in A.left i..A.right i, w x) * v i -
        (∫ x in A.left i..A.right i, w x * density x)) := by
      rw [Finset.sum_sub_distrib, sum_cell_integral A hweighted]
    _ = ∑ i : Fin n, ((w (A.right i) * error (A.right i) - w (A.left i) * error (A.left i)) -
        (∫ x in A.left i..A.right i, dw x * error x)) :=
      Finset.sum_congr rfl (fun i _ => cell i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, telescope,
        sum_cell_integral A (f := fun x => dw x * error x) (hdw.mul herror)]

/-- Equal endpoint masses turn the primitive error into a bound by the integrated absolute slope. -/
theorem abs_integrated_cell_pairing_le {n : ℕ} (A : FacePartition n) (v : Fin n → ℝ)
    {density cumulative w dw : ℝ → ℝ} {E : ℝ}
    (hdensity : ContinuousOn density (Icc 0 1))
    (hcumulative : ∀ x ∈ Icc 0 1, HasDerivWithinAt cumulative (density x) (Icc 0 1) x)
    (hw : ∀ x, HasDerivAt w (dw x) x) (hdw : ContinuousOn dw (Icc 0 1))
    (hzero : cumulative 0 = 0) (hmass : spatialPrimitive A v 1 = cumulative 1)
    (bound : ∀ x ∈ Icc 0 1, |spatialPrimitive A v x - cumulative x| ≤ E) :
    |(∑ i : Fin n, (∫ x in A.left i..A.right i, w x) * v i) - (∫ x in (0 : ℝ)..1, w x * density x)| ≤
      (∫ x in (0 : ℝ)..1, |dw x|) * E := by
  rw [integrated_cell_pairing_eq A v hdensity hcumulative hw hdw, hmass, sub_self,
    spatialPrimitive_zero, hzero, sub_self, mul_zero, mul_zero, sub_self, zero_sub, abs_neg]
  let error (x : ℝ) := spatialPrimitive A v x - cumulative x
  have herror : ContinuousOn error (Icc 0 1) :=
    (continuous_spatialPrimitive A v).continuousOn.sub
      (fun x hx => (hcumulative x hx).continuousWithinAt)
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, |dw x * error x| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, |dw x| * E := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hdw.mul herror).abs.intervalIntegrable_of_Icc zero_le_one)
        ((hdw.abs.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
      intro x hx
      change |dw x * error x| ≤ |dw x| * E
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound x hx) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_mul_const E (fun x => |dw x|)

private theorem gap_weight_derivative (x : ℝ) :
    HasDerivAt (fun x => -chi x / 16) (3 / 8 - 3 / 4 * x) x := by
  have square := ((hasDerivAt_id x).pow 2).const_mul 6
  have linear := (hasDerivAt_id x).const_mul 6
  convert (((square.sub linear).add_const 1).neg.div_const 16) using 1 <;>
    first | rfl | (norm_num [id_eq]; ring)

private theorem integral_abs_gap_derivative :
    (∫ x in (0 : ℝ)..1, |3 / 8 - 3 / 4 * x|) = 3 / 16 := by
  let d (x : ℝ) := (3 : ℝ) / 8 - 3 / 4 * x
  have hd : Continuous d := by unfold d; fun_prop
  have left : (∫ x in (0 : ℝ)..(1 / 2), |d x|) = ∫ x in (0 : ℝ)..(1 / 2), d x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonneg (by unfold d; linarith only [hx.2])
  have right : (∫ x in (1 / 2 : ℝ)..1, |d x|) = ∫ x in (1 / 2 : ℝ)..1, -d x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonpos (by unfold d; linarith only [hx.1])
  have integrate (a b : ℝ) :
      (∫ x in a..b, d x) = (3 / 8) * (b - a) - (3 / 4) * ((b ^ 2 - a ^ 2) / 2) := by
    unfold d
    rw [intervalIntegral.integral_sub (g := fun x : ℝ => 3 / 4 * x)
      (continuous_const.intervalIntegrable ..)
      ((continuous_const.mul continuous_id).intervalIntegrable ..), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  change (∫ x in (0 : ℝ)..1, |d x|) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hd.abs.intervalIntegrable ..) (hd.abs.intervalIntegrable ..), left, right,
    intervalIntegral.integral_neg, integrate, integrate]
  norm_num

/-- The registered leading guard and guard difference use the same physical density and cumulative
mass error. The comparison integrals use the registered test weights and offsets. -/
theorem registered_weak_observations {n : ℕ} {shifted : Bool}
    (v : (registeredVolumeMesh n shifted).Cell → ℝ) {density cumulative : ℝ → ℝ} {E : ℝ}
    (hdensity : ContinuousOn density (Icc 0 1))
    (hcumulative : ∀ x ∈ Icc 0 1, HasDerivWithinAt cumulative (density x) (Icc 0 1) x)
    (hzero : cumulative 0 = 0)
    (hmass : spatialPrimitive (registeredPartition (n + 1) (Nat.succ_pos n) shifted) v 1 = cumulative 1)
    (bound : ∀ x ∈ Icc 0 1,
      |spatialPrimitive (registeredPartition (n + 1) (Nat.succ_pos n) shifted) v x - cumulative x| ≤ E) :
    |registeredLeadingGuard n shifted v -
      ((∫ x in (0 : ℝ)..1, (1 + x) * density x) - 37 / 24)| ≤ E ∧
    |registeredGuardDifference n shifted v -
      (((∫ x in (0 : ℝ)..1, (1 + x) * density x) - 37 / 24) -
        ((∫ x in (0 : ℝ)..1, (1 + x + chi x / 16) * density x) - (37 / 24 + 1 / 100)))| ≤
      (3 / 16) * E := by
  let A := registeredPartition (n + 1) (Nat.succ_pos n) shifted
  have leadingWeight (x : ℝ) : HasDerivAt (fun x => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have leading := abs_integrated_cell_pairing_le A v hdensity hcumulative leadingWeight
    continuousOn_const hzero hmass bound
  have gapSlope : ContinuousOn (fun x : ℝ => 3 / 8 - 3 / 4 * x) (Icc 0 1) := by fun_prop
  have gap := abs_integrated_cell_pairing_le A v hdensity hcumulative gap_weight_derivative
    gapSlope hzero hmass bound
  have leadingObserved :
      registeredLeadingGuard n shifted v =
        (∑ i : Fin (n + 1), (∫ x in A.left i..A.right i, 1 + x) * v i) - 37 / 24 := by
    simp only [registeredLeadingGuard, cellGuardReading, A, registeredPartition_left, registeredPartition_right]
  have gapObserved :
      registeredGuardDifference n shifted v =
        1 / 100 + ∑ i : Fin (n + 1), (∫ x in A.left i..A.right i, -chi x / 16) * v i := by
    rw [registeredGuardDifference_eq]
    congr 1
    unfold observeDensity
    apply Finset.sum_congr rfl
    intro i _
    rw [registeredGapDensity, registeredGapWeight_is_cell_integral]
    dsimp only [A]
    rw [registeredPartition_left, registeredPartition_right]
    field_simp [((registeredVolumeMesh n shifted).volume_pos i).ne']
  have gapPhysical :
      ((∫ x in (0 : ℝ)..1, (1 + x) * density x) - 37 / 24) -
        ((∫ x in (0 : ℝ)..1, (1 + x + chi x / 16) * density x) - (37 / 24 + 1 / 100)) =
        1 / 100 + ∫ x in (0 : ℝ)..1, (-chi x / 16) * density x := by
    have split (x : ℝ) : (1 + x + chi x / 16) * density x =
        (1 + x) * density x - (-chi x / 16) * density x := by ring
    have leadCont : Continuous (fun x : ℝ => 1 + x) := by fun_prop
    have gapCont : Continuous (fun x => -chi x / 16) := by unfold chi; fun_prop
    simp_rw [split]
    rw [intervalIntegral.integral_sub
      (f := fun x => (1 + x) * density x) (g := fun x => (-chi x / 16) * density x)
      ((leadCont.continuousOn.mul hdensity).intervalIntegrable_of_Icc zero_le_one)
      ((gapCont.continuousOn.mul hdensity).intervalIntegrable_of_Icc zero_le_one)]
    ring
  constructor
  · rw [leadingObserved, sub_sub_sub_cancel_right]
    simpa using leading
  · rw [gapObserved, gapPhysical, add_sub_add_left_eq_sub]
    simpa only [integral_abs_gap_derivative] using gap

end

end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
