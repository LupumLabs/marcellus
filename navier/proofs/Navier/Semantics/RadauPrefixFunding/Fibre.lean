import Navier.Semantics.RadauPrefixFunding
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! First-cut funding on the quadratic shape fibre. The first charge and
the full work below are evaluated on the three Radau batches, with the first
fine endpoint supplying the second fine start. The observation class may have
gaps or omit one of its extreme shapes. -/

noncomputable section

namespace Navier.Semantics.RadauPrefixFunding.Fibre

open Set

set_option autoImplicit false

/-- The last term has zero full and half transfer. -/
def profile (a b t θ : ℝ) : ℝ := a + b * θ + t * (6 * θ ^ 2 - 6 * θ + 1)

private def stageOne (s z k₁ k₂ : ℝ) : ℝ := z + s * (5 * k₁ - k₂) / 12
private def stageEnd (s z k₁ k₂ : ℝ) : ℝ := z + s * (3 * k₁ + k₂) / 4

private def batchDebit (s z k₁ k₂ : ℝ) : ℝ :=
  s * (3 * (stageOne s z k₁ k₂ + k₁) ^ 2 + (stageEnd s z k₁ k₂ + k₂) ^ 2) / 4

private def batchWork (s z k₁ k₂ : ℝ) : ℝ :=
  s * (3 * (stageOne s z k₁ k₂) ^ 2 + (stageEnd s z k₁ k₂) ^ 2) / 4 -
    batchDebit s z k₁ k₂

/-- Incoming squared-input charge of the first fine batch. -/
def firstDebit (h r a b t : ℝ) : ℝ :=
  batchDebit (h / 2) r (profile a b t (1 / 6)) (profile a b t (1 / 2))

/-- The real fibre charge agrees with the executable rational prefix plan on
the same polynomial and fine predecessor. -/
theorem prefix_debit_cast (h r a b t : ℚ) (hh : 0 < h) :
    ((((⟨6 * t, b - 6 * t, a + t⟩ : Quadratic).prefix h hh).debit r : ℚ) : ℝ) =
      firstDebit h r a b t := by
  rw [Plan.debit_eq, Plan.inputs_eq]
  simp only [Quadratic.prefix, Quadratic.halfTransfer_eq_quadrature, Quadratic.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold firstDebit batchDebit stageOne stageEnd profile
  push_cast
  have hne : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hne]
  ring

/-- Total signed work, summing credit minus ordinary debit at the three batches. -/
def fullWork (h l r a b t : ℝ) : ℝ :=
  let q := profile a b t
  let mid := stageEnd (h / 2) r (q (1 / 6)) (q (1 / 2))
  batchWork h l (-q (1 / 3)) (-q 1) + batchWork (h / 2) r (q (1 / 6)) (q (1 / 2)) +
    batchWork (h / 2) mid (q (2 / 3)) (q 1)

/-- Full and half physical transfers read from the coarse and first fine endpoints. -/
def transfers (h a b t : ℝ) : ℝ × ℝ :=
  let q := profile a b t
  (-(stageEnd h 0 (-q (1 / 3)) (-q 1)), stageEnd (h / 2) 0 (q (1 / 6)) (q (1 / 2)))

theorem transfers_eq (h a b t : ℝ) :
    transfers h a b t = (h * (a + b / 2), h * (a / 2 + b / 8)) := by
  apply Prod.ext <;> dsimp [transfers, stageEnd, profile] <;> ring

def debitCurvature (h : ℝ) : ℝ := h * (h ^ 2 + 6 * h + 36) / 864

private def debitLinear (h r a b : ℝ) : ℝ :=
  h * (12 * a * h ^ 2 + b * h ^ 2 - 12 * b * h - 72 * b + 72 * h * r) / 1728

theorem debitCurvature_pos {h : ℝ} (hh : 0 < h) : 0 < debitCurvature h := by
  unfold debitCurvature
  positivity

private theorem firstDebit_polynomial (h r a b t : ℝ) :
    firstDebit h r a b t =
      firstDebit h r a b 0 + debitLinear h r a b * t + debitCurvature h * t ^ 2 := by
  unfold firstDebit batchDebit stageOne stageEnd profile debitLinear debitCurvature
  ring

private theorem firstDebit_convex {h : ℝ} (hh : 0 < h) (r a b : ℝ) :
    ConvexOn ℝ univ (firstDebit h r a b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  simp only [smul_eq_mul, firstDebit_polynomial h r a b (p * x + q * y),
    firstDebit_polynomial h r a b x, firstDebit_polynomial h r a b y]
  obtain rfl := eq_sub_of_add_eq hpq
  have slack := mul_nonneg (mul_nonneg (mul_nonneg (debitCurvature_pos hh).le hp) hq)
    (sq_nonneg (x - y))
  linarith only [slack]

private theorem firstDebit_continuous (h r a b : ℝ) : Continuous (firstDebit h r a b) := by
  unfold firstDebit batchDebit stageOne stageEnd profile
  fun_prop

/-- The enclosing endpoints suffice for safe funding, even if neither is feasible. -/
theorem firstDebit_le_endpoint_hold {h r a b lo hi t : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc lo hi) :
    firstDebit h r a b t ≤ max (firstDebit h r a b lo) (firstDebit h r a b hi) :=
  (firstDebit_convex hh r a b).le_max_of_mem_Icc (mem_univ _) (mem_univ _) ht

/-- For the true extremes of a nonempty bounded class the hold is the least
upper bound. Continuity covers excluded endpoints of a strict branch. -/
theorem firstDebit_endpoint_isLUB {h : ℝ} (hh : 0 < h) (r a b : ℝ) {F : Set ℝ}
    (hne : F.Nonempty) (hlo : BddBelow F) (hhi : BddAbove F) :
    IsLUB (firstDebit h r a b '' F)
      (max (firstDebit h r a b (sInf F)) (firstDebit h r a b (sSup F))) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    exact firstDebit_le_endpoint_hold hh ⟨csInf_le hlo ht, le_csSup hhi ht⟩
  · intro bound hub
    have onClass : ∀ t ∈ F, firstDebit h r a b t ≤ bound :=
      fun t ht ↦ hub (mem_image_of_mem _ ht)
    have onClosure (t : ℝ) (ht : t ∈ closure F) : firstDebit h r a b t ≤ bound :=
      ContinuousWithinAt.closure_le ht (firstDebit_continuous h r a b).continuousWithinAt
        continuousWithinAt_const onClass
    exact max_le (onClosure _ (csInf_mem_closure hne hlo)) (onClosure _ (csSup_mem_closure hne hhi))

/-- Inclusive pre-cut affordability on the nonempty class. -/
theorem robust_funded_iff {h : ℝ} (hh : 0 < h) (r a b budget : ℝ) {F : Set ℝ}
    (hne : F.Nonempty) (hlo : BddBelow F) (hhi : BddAbove F) :
    (∀ t ∈ F, firstDebit h r a b t ≤ budget) ↔
      max (firstDebit h r a b (sInf F)) (firstDebit h r a b (sSup F)) ≤ budget := by
  have least := firstDebit_endpoint_isLUB hh r a b hne hlo hhi
  constructor
  · intro affordable
    apply least.2
    rintro _ ⟨t, ht, rfl⟩
    exact affordable t ht
  · intro funded t ht
    exact (least.1 (mem_image_of_mem _ ht)).trans funded

def workCurvature (h : ℝ) : ℝ := h * (26 + 7 * h) / 48

def workVertex (h b : ℝ) : ℝ := -b * (54 + 17 * h) / (6 * (26 + 7 * h))

/-- The first charge's linear coefficient in displacement from the work vertex. -/
def vertexSlope (h r a b : ℝ) : ℝ :=
  debitLinear h r a b + 2 * debitCurvature h * workVertex h b

theorem workCurvature_pos {h : ℝ} (hh : 0 < h) : 0 < workCurvature h := by
  unfold workCurvature
  positivity

private theorem fullWork_difference (h l r a b t u : ℝ) :
    fullWork h l r a b t - fullWork h l r a b u =
      (-h / 144) * (t - u) * (b * (54 + 17 * h) + 3 * (t + u) * (26 + 7 * h)) := by
  unfold fullWork batchWork batchDebit stageOne stageEnd profile
  ring

theorem centered_fullWork {h : ℝ} (hh : 0 < h) (l r a b y : ℝ) :
    fullWork h l r a b (workVertex h b + y) - fullWork h l r a b (workVertex h b) =
      -workCurvature h * y ^ 2 := by
  rw [fullWork_difference]
  unfold workVertex workCurvature
  have hden : 26 + 7 * h ≠ 0 := by positivity
  field_simp
  ring

theorem centered_firstDebit (h r a b y : ℝ) :
    firstDebit h r a b (workVertex h b + y) - firstDebit h r a b (workVertex h b) =
      vertexSlope h r a b * y + debitCurvature h * y ^ 2 := by
  rw [firstDebit_polynomial h r a b (workVertex h b + y),
    firstDebit_polynomial h r a b (workVertex h b)]
  unfold vertexSlope
  ring

private theorem sameSide_shape_bound {y z e : ℝ} (sameSide : 0 ≤ y * z)
    (squares : |y ^ 2 - z ^ 2| ≤ e) : |y - z| ≤ Real.sqrt e := by
  apply Real.abs_le_sqrt
  refine le_trans ?_ squares
  apply (sq_le_sq₀ (sq_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  nlinarith only [mul_nonneg sameSide (sq_nonneg (y - z))]

/-- On either common side of a fixed work vertex, a band of width `ε` gives
this pairwise bound in units of ordinary first debit. -/
theorem sameSide_debit_modulus {h : ℝ} (hh : 0 < h) (l r a b y z ε : ℝ)
    (sameSide : 0 ≤ y * z)
    (width : |fullWork h l r a b (workVertex h b + y) -
      fullWork h l r a b (workVertex h b + z)| ≤ ε) :
    |firstDebit h r a b (workVertex h b + y) - firstDebit h r a b (workVertex h b + z)| ≤
      |vertexSlope h r a b| * Real.sqrt (ε / workCurvature h) +
        debitCurvature h * (ε / workCurvature h) := by
  have workDiff : fullWork h l r a b (workVertex h b + y) -
      fullWork h l r a b (workVertex h b + z) = -workCurvature h * (y ^ 2 - z ^ 2) := by
    linarith only [centered_fullWork hh l r a b y, centered_fullWork hh l r a b z]
  have squares : |y ^ 2 - z ^ 2| ≤ ε / workCurvature h := by
    rw [workDiff, abs_mul, abs_neg, abs_of_pos (workCurvature_pos hh)] at width
    exact (le_div_iff₀ (workCurvature_pos hh)).mpr (by rwa [mul_comm])
  calc
    _ = |vertexSlope h r a b * (y - z) + debitCurvature h * (y ^ 2 - z ^ 2)| := by
      congr 1
      linarith only [centered_firstDebit h r a b y, centered_firstDebit h r a b z]
    _ ≤ |vertexSlope h r a b * (y - z)| + |debitCurvature h * (y ^ 2 - z ^ 2)| := abs_add_le _ _
    _ = |vertexSlope h r a b| * |y - z| + debitCurvature h * |y ^ 2 - z ^ 2| := by
      rw [abs_mul (vertexSlope h r a b), abs_mul (debitCurvature h), abs_of_pos (debitCurvature_pos hh)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sameSide_shape_bound sameSide squares)
      (abs_nonneg _)) (mul_le_mul_of_nonneg_left squares (debitCurvature_pos hh).le)

/-- If the recovered moments differ, measure each shape from its own work
vertex. The maxima and the actual works enter through their joint difference. -/
theorem moving_vertex_shape_modulus {h : ℝ} (hh : 0 < h) (l r a b l' r' a' b' y z : ℝ)
    (sameSide : 0 ≤ y * z) :
    let M := fullWork h l r a b (workVertex h b)
    let M' := fullWork h l' r' a' b' (workVertex h b')
    let W := fullWork h l r a b (workVertex h b + y)
    let W' := fullWork h l' r' a' b' (workVertex h b' + z)
    |(workVertex h b + y) - (workVertex h b' + z)| ≤ |workVertex h b - workVertex h b'| +
      Real.sqrt (|(M - W) - (M' - W')| / workCurvature h) := by
  dsimp only
  have hw := centered_fullWork hh l r a b y
  have hw' := centered_fullWork hh l' r' a' b' z
  have hid : (fullWork h l r a b (workVertex h b) - fullWork h l r a b (workVertex h b + y)) -
      (fullWork h l' r' a' b' (workVertex h b') - fullWork h l' r' a' b' (workVertex h b' + z)) =
      workCurvature h * (y ^ 2 - z ^ 2) := by linarith only [hw, hw']
  rw [hid, abs_mul, abs_of_pos (workCurvature_pos hh), mul_div_cancel_left₀ _ (workCurvature_pos hh).ne']
  calc
    _ = |(workVertex h b - workVertex h b') + (y - z)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add_right (sameSide_shape_bound sameSide (le_refl _)) _)

/-! Both counterexamples use the same physical window of length `1/8`, with
starts `69/2, 2` and linear coefficient `8`. The coordinate `x` changes the
constant coefficient from `10`. The coordinate `y` measures signed displacement
from the work vertex, which is independent of `x`. -/
namespace VertexExample

def vertex : ℝ := workVertex (1 / 8) 8
def work (x y : ℝ) : ℝ := fullWork (1 / 8) (69 / 2) 2 (10 + x) 8 (vertex + y)
def debit (x y : ℝ) : ℝ := firstDebit (1 / 8) 2 (10 + x) 8 (vertex + y)
def moments (x y : ℝ) : ℝ × ℝ := transfers (1 / 8) (10 + x) 8 (vertex + y)

theorem vertex_eq : vertex = -1796 / 645 := by norm_num [vertex, workVertex]

theorem positive_profile {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < profile (10 + x) 8 (vertex + y) θ := by
  have ht : vertex + y ≤ 0 := by rw [vertex_eq]; linarith
  have residual := mul_nonneg (neg_nonneg.mpr ht)
    (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2))
  unfold profile
  rw [vertex_eq] at *
  nlinarith only [hx, hy, hθ.1, residual]

theorem moments_change (x y : ℝ) :
    (moments x y).1 - (moments 0 0).1 = x / 8 ∧
    (moments x y).2 - (moments 0 0).2 = x / 16 := by
  simp only [moments, transfers_eq]
  constructor <;> ring

theorem work_eq (x y : ℝ) :
    work x y = 21474991 / 371520 + x / 4 - 9 * x ^ 2 / 32 - 215 * y ^ 2 / 3072 := by
  unfold work fullWork batchWork batchDebit stageOne stageEnd profile
  rw [vertex_eq]
  ring

theorem debit_change (x y : ℝ) :
    debit x y - debit 0 0 = 11017343 / 5944320 * x - 2521937 / 35665920 * y +
      817 / 12288 * x ^ 2 + x * y / 73728 + 2353 / 442368 * y ^ 2 := by
  unfold debit firstDebit batchDebit stageOne stageEnd profile
  rw [vertex_eq]
  ring

/-- Exact losses on the positive right branch with both moments fixed. The work
loss is quadratic and the first charge has a nonzero linear loss at the vertex. -/
theorem fixed_moment_losses {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    moments 0 y = moments 0 0 ∧
    |work 0 y - work 0 0| = 215 / 3072 * y ^ 2 ∧
    |debit 0 y - debit 0 0| = (2521937 / 35665920 - 2353 / 442368 * y) * y := by
  have hcoef : 0 ≤ 2521937 / 35665920 - 2353 / 442368 * y := by linarith only [hy']
  refine ⟨by simp only [moments, transfers_eq], ?_, ?_⟩
  · have loss : work 0 y - work 0 0 = -(215 / 3072 * y ^ 2) := by rw [work_eq, work_eq]; ring
    rw [loss, abs_neg, abs_of_nonneg (by positivity)]
  · have loss : debit 0 y - debit 0 0 = -((2521937 / 35665920 - 2353 / 442368 * y) * y) := by
      rw [debit_change]
      ring
    rw [loss, abs_neg, abs_of_nonneg (mul_nonneg hcoef hy)]

/-- Every proposed linear work-to-debit constant fails in every right
neighborhood of this vertex, even with fixed moments and a strictly positive profile. -/
theorem no_local_linear_work_bound (L radius : ℝ) (hL : 0 ≤ L) (hradius : 0 < radius) :
    ∃ y : ℝ, 0 < y ∧ y ≤ radius ∧ y ≤ 1 ∧ moments 0 y = moments 0 0 ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, 0 < profile 10 8 (vertex + y) θ) ∧
      L * |work 0 y - work 0 0| < |debit 0 y - debit 0 0| := by
  let y := min radius (1 / (100 * (L + 1)))
  have hden : 0 < 100 * (L + 1) := by positivity
  have hy : 0 < y := lt_min hradius (div_pos zero_lt_one hden)
  have small := (le_div_iff₀ hden).mp (min_le_right radius (1 / (100 * (L + 1))))
  change y * (100 * (L + 1)) ≤ 1 at small
  have hLy := mul_nonneg hL hy.le
  have hy' : y ≤ 1 := by linarith only [hLy, small]
  obtain ⟨same, wLoss, dLoss⟩ := fixed_moment_losses hy.le hy'
  refine ⟨y, hy, min_le_left _ _, hy', same, ?_, ?_⟩
  · intro θ hθ
    simpa only [add_zero] using positive_profile (x := 0) le_rfl hy.le hy' hθ
  · rw [wLoss, dLoss]
    have hlin : L * y ≤ 1 / 100 := by linarith only [small, hy.le]
    have hw := mul_le_mul_of_nonneg_right hlin hy.le
    have hd := mul_le_mul_of_nonneg_right hy' hy.le
    linarith only [hw, hd, hy]

/-- Rational moment increment when `m` is a positive integer. -/
def increment (m : ℝ) : ℝ := 768 / (215 * m ^ 2 + 864)

theorem joint_work_exact (m : ℝ) : work (increment m) (m * increment m) = work 0 0 := by
  rw [work_eq, work_eq]
  unfold increment
  have hden : 215 * m ^ 2 + 864 ≠ 0 := by positivity
  field_simp
  ring

private theorem increment_bounds {m : ℝ} (hm : 100 ≤ m) :
    0 < increment m ∧ increment m ≤ 1 ∧ m * increment m ≤ 1 ∧ m ^ 2 * increment m ≤ 4 := by
  have hd : 0 < increment m := by unfold increment; positivity
  have hs : m ^ 2 * increment m ≤ 4 := by
    unfold increment
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg m]
  have hscale : 4 * m ≤ m ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (by linarith only [hm])
  have hy : m * increment m ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hscale hd.le, hs]
  have hd' : increment m ≤ 1 := by
    have hm' : 1 ≤ m := by linarith only [hm]
    linarith only [mul_le_mul_of_nonneg_right hm' hd.le, hy]
  exact ⟨hd, hd', hy, hs⟩

/-- In the exact-work family the debit gap is at least `m*d/32` while the
full and half transfer widths are exactly `d/8` and `d/16`. This quantitative
bound holds for every real `m ≥ 100`, in particular for the rational stage family. -/
theorem joint_moment_family {m : ℝ} (hm : 100 ≤ m) :
    let d := increment m
    let y := m * d
    0 < d ∧ 0 < y ∧ y ≤ 1 ∧ m ^ 2 * d ≤ 4 ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, 0 < profile (10 + d) 8 (vertex + y) θ) ∧
    work d y = work 0 0 ∧
    (moments d y).1 - (moments 0 0).1 = d / 8 ∧
    (moments d y).2 - (moments 0 0).2 = d / 16 ∧
    m * d / 32 ≤ debit 0 0 - debit d y := by
  dsimp only
  obtain ⟨hd, hd', hy', hs⟩ := increment_bounds hm
  have hm' : 0 < m := by linarith only [hm]
  have hy := mul_pos hm' hd
  have moments' := moments_change (increment m) (m * increment m)
  refine ⟨hd, hy, hy', hs, fun _ hθ ↦ positive_profile hd.le hy.le hy' hθ,
    joint_work_exact m, moments'.1, moments'.2, ?_⟩
  have errorBound :
      11017343 / 5944320 - 2521937 / 35665920 * m + 817 / 12288 * increment m +
        (m * increment m) / 73728 + 2353 / 442368 * (m ^ 2 * increment m) ≤ -m / 32 := by
    linarith only [hm, hd', hy', hs]
  have error := mul_le_mul_of_nonneg_right errorBound hd.le
  linarith only [error, debit_change (increment m) (m * increment m)]

/-- No linear error constant works, even locally, for the sum of the two
physical moment widths with the full work fixed exactly. The witnesses use
integer parameters and the branch `y ≥ 0` from `joint_moment_family`. -/
theorem no_local_linear_moment_bound (L radius : ℝ) (hradius : 0 < radius) :
    ∃ m : ℕ, 100 ≤ (m : ℝ) ∧
      let d := increment m
      let y := (m : ℝ) * d
      let width := |(moments d y).1 - (moments 0 0).1| + |(moments d y).2 - (moments 0 0).2|
      0 < width ∧ width < radius ∧ work d y = work 0 0 ∧
        L * width < |debit d y - debit 0 0| := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 100 (max (6 * L) (1 / radius)))
  have hm100 : 100 ≤ (m : ℝ) := (le_max_left _ _).trans hm.le
  have hmL : 6 * L < (m : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have hmR : 1 / radius < (m : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  obtain ⟨hd, _, hy, _, _, workEq, full, half, gap⟩ := joint_moment_family hm100
  have hdR : increment m < radius := by
    by_contra! ht
    have upper := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    linarith only [upper, (div_lt_iff₀ hradius).mp hmR, hy]
  refine ⟨m, hm100, ?_⟩
  dsimp only
  rw [full, half, abs_of_pos (div_pos hd (by norm_num)), abs_of_pos (div_pos hd (by norm_num))]
  refine ⟨by positivity, by linarith only [hdR, hd], workEq, ?_⟩
  have scale := mul_lt_mul_of_pos_right hmL hd
  have absolute := neg_le_abs (debit (increment m) (m * increment m) - debit 0 0)
  linarith only [scale, gap, absolute]

/-- Exact rational values at `m = 100`, read back from the physical stage model. -/
theorem hundred_control :
    let d := increment 100
    let y := 100 * d
    work d y = 21474991 / 371520 ∧
    debit 0 0 = 37821916987 / 2875564800 ∧
    debit d y - debit 0 0 = -12462333618989 / 6713795892352320 ∧
    (moments d y).1 - (moments 0 0).1 = 6 / 134429 ∧
    (moments d y).2 - (moments 0 0).2 = 3 / 134429 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [joint_work_exact, work_eq]
    norm_num
  · norm_num [debit, firstDebit, batchDebit, stageOne, stageEnd, profile, vertex_eq]
  · rw [debit_change]
    norm_num [increment]
  · rw [(moments_change ..).1]
    norm_num [increment]
  · rw [(moments_change ..).2]
    norm_num [increment]

end VertexExample

end Navier.Semantics.RadauPrefixFunding.Fibre
