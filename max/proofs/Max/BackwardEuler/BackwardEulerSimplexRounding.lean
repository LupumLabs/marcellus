import Max.BackwardEuler.BackwardEulerMomentCharts
import Max.BackwardEuler.BackwardEulerSparseSupport
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Upward dyadic rounding of conditioned Euler moment simplices -/

namespace Max.LossRelative

open Set Metric
open scoped NNReal

set_option autoImplicit false
noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The column in the original sparse moment coordinates. -/
def simplexMomentColumn {m : ℕ} (degree : Fin m → ℕ) (x : ℝ) : E m :=
  WithLp.toLp 2 fun i => x ^ degree i

private theorem column_near {m D : ℕ} (hm : 0 < m) (degree : Fin m → ℕ)
    (bounded : ∀ i, degree i ≤ D) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ‖simplexMomentColumn degree x - simplexMomentColumn degree y‖ ≤
      (m : ℝ) * ((D : ℝ) * |x - y|) := by
  let err := (D : ℝ) * |x - y|
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have coord (i : Fin m) : |x ^ degree i - y ^ degree i| ≤ err := by
    simpa [err, sparsePowerScore] using
      (sparsePowerScore_distance (I := Unit) (coeff := fun _ => 1)
        (degree := fun _ => degree i) (fun _ => bounded i) (by simp) hx hy)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) herr)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, ((simplexMomentColumn degree x - simplexMomentColumn degree y) i) ^ 2 ≤
        ∑ _ : Fin m, err ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs ((simplexMomentColumn degree x - simplexMomentColumn degree y) i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (coord i) 2
    _ = (m : ℝ) * err ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ((m : ℝ) * err) ^ 2 := by
      rw [mul_pow (m : ℝ) err 2]
      have h : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg m)
      exact mul_le_mul_of_nonneg_right h (sq_nonneg err)

/-- Moving the columns of a finite hull spends at most the maximum displacement
from the radius of a ball with the same center. -/
theorem closedBall_subset_of_near_finite_columns {m : ℕ} {J : Type*} [Finite J] {old new : J → E m}
    {a : E m} {r ε : ℝ} (hr : 0 < r) (seed : closedBall a r ⊆ convexHull ℝ (range old))
    (near : ∀ j, ‖old j - new j‖ ≤ ε) :
    closedBall a (r - ε) ⊆ convexHull ℝ (range new) := by
  let uncenter := (AffineEquiv.constVAdd ℝ (E m) a).toAffineMap
  have translate (p : J → E m) :
      uncenter '' convexHull ℝ (range fun j => p j - a) = convexHull ℝ (range p) := by
    rw [uncenter.image_convexHull, ← range_comp]
    have uncentered : uncenter ∘ (fun j => p j - a) = p := by
      funext j
      change a + (p j - a) = p j
      abel
    rw [uncentered]
  have centered : closedBall (0 : E m) r ⊆ convexHull ℝ (range fun j => old j - a) := by
    intro z hz
    have inside : a + z ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm]
      simpa [add_comm a z] using mem_closedBall_zero_iff.mp hz
    have image : a + z ∈ uncenter '' convexHull ℝ (range fun j => old j - a) :=
      (translate old).symm ▸ seed inside
    obtain ⟨w, hw, eq⟩ := image
    have : w = z := add_left_cancel (show a + w = a + z from eq)
    exact this ▸ hw
  have small (j : J) : ‖(old j - a) - (new j - a)‖ ≤ ε := by
    simpa only [sub_sub_sub_cancel_right] using near j
  intro y hy
  have yNear : y - a ∈ closedBall (0 : E m) (r - ε) := by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact mem_closedBall_zero_iff.mpr hy
  rw [← translate new]
  refine ⟨y - a, Max.BackwardEulerCoupled.closedBall_subset_finite_chartHull hr centered small yNear, ?_⟩
  change a + (y - a) = y
  abel

private theorem injective_columns_of_ball {m : ℕ} {p : Fin (m + 1) → E m}
    {a : E m} {r : ℝ} (hr : 0 < r) (ball : closedBall a r ⊆ convexHull ℝ (range p)) :
    Function.Injective p := by
  have full : affineSpan ℝ (range p) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨a,
      (isOpen_ball.subset_interior_iff.mpr (ball_subset_closedBall.trans ball)) (mem_ball_self hr)⟩
  have rank : Module.finrank ℝ (vectorSpan ℝ (range p)) = m := by
    rw [← direction_affineSpan, full, AffineSubspace.direction_top,
      finrank_top, finrank_euclideanSpace_fin]
  exact ((affineIndependent_iff_finrank_vectorSpan_eq ℝ p (by simp)).mpr rank).injective

/-- Upward rounding preserves the closed node window. A surviving positive ball
forces distinctness, so a sorted input yields strictly ordered dyadic nodes. -/
theorem exists_dyadic_simplex_of_moment_ball {m D q : ℕ} (hm : 0 < m)
    (degree : Fin m → ℕ) (bounded : ∀ i, degree i ≤ D) {b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (a : E m) (node : Fin (m + 1) → ℝ) (order : Monotone node)
    (support : ∀ j, node j ∈ Icc b 1)
    (ball : closedBall a (2 * η) ⊆ convexHull ℝ (range (simplexMomentColumn degree ∘ node)))
    (budget : (m : ℝ) * (D : ℝ) / 2 ^ q ≤ η) :
    ∃ k : Fin (m + 1) → ℕ, StrictMono k ∧ (∀ j, k j ≤ 2 ^ q) ∧
      (∀ j, (k j : ℝ) / 2 ^ q ∈ Icc b 1) ∧
      closedBall a η ⊆ convexHull ℝ (range fun j => simplexMomentColumn degree ((k j : ℝ) / 2 ^ q)) := by
  let grid : ℝ := 2 ^ q
  have hg : 0 < grid := by dsimp [grid]; positivity
  let k (j : Fin (m + 1)) := ⌈node j * grid⌉₊
  let rounded (j : Fin (m + 1)) : ℝ := (k j : ℝ) / grid
  have under (j) : k j ≤ 2 ^ q := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_right (support j).2 hg.le).trans_eq (one_mul _)
  have stays (j) : rounded j ∈ Icc b 1 :=
    ⟨(support j).1.trans ((le_div_iff₀ hg).mpr (Nat.le_ceil _)),
      (div_le_one₀ hg).mpr (by dsimp [grid]; exact_mod_cast under j)⟩
  have close (j) : |node j - rounded j| ≤ 1 / grid := by
    have top : (k j : ℝ) ≤ node j * grid + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (hb.trans (support j).1) hg.le)).le
    have bot : node j ≤ rounded j := (le_div_iff₀ hg).mpr (Nat.le_ceil _)
    rw [abs_of_nonpos (sub_nonpos.mpr bot), neg_sub]
    apply (le_div_iff₀ hg).mpr
    simp only [sub_mul, rounded, div_mul_cancel₀ _ hg.ne']
    linarith only [top]
  have near (j) : ‖simplexMomentColumn degree (node j) - simplexMomentColumn degree (rounded j)‖ ≤ η := by
    have bound := column_near hm degree bounded ⟨hb.trans (support j).1, (support j).2⟩
      ⟨hb.trans (stays j).1, (stays j).2⟩
    calc
      _ ≤ (m : ℝ) * ((D : ℝ) * |node j - rounded j|) := bound
      _ ≤ ((m : ℝ) * D) * (1 / grid) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (close j) (by positivity)
      _ ≤ η := by simpa only [mul_one_div] using budget
  have newBall : closedBall a η ⊆ convexHull ℝ (range (simplexMomentColumn degree ∘ rounded)) := by
    simpa only [two_mul, add_sub_cancel_right, Function.comp_def] using
      closedBall_subset_of_near_finite_columns (show 0 < 2 * η by positivity) ball near
  have noCollision : Function.Injective k := by
    intro i j eq
    exact injective_columns_of_ball hη newBall (by simp only [Function.comp_apply, rounded, eq])
  have monoK : Monotone k := fun _ _ le => Nat.ceil_mono (mul_le_mul_of_nonneg_right (order le) hg.le)
  exact ⟨k, monoK.strictMono_of_injective noCollision, under, stays, newBall⟩

end
end Max.LossRelative
