import Max.Hypotheses.PolyMax.Curve.Power
import Max.Hypotheses.PolyMax.Basic
import Mathlib.Algebra.Module.Submodule.Union

/-! # One scalar test for a finite sample of vector zeros

For each isolated zero choose one nearby nonzero vector value. A single
linear functional can avoid annihilating all these witnesses. Analyticity
then makes every selected parameter an isolated zero of the scalar test.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Polynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Coordinates := Fin 3 → ℝ[X]

/-- Evaluation of the three coordinate polynomials. -/
def path (a : Coordinates) (t : ℝ) : Space :=
  WithLp.toLp 2 fun j => (a j).eval t

@[simp] theorem path_apply (a : Coordinates) (t : ℝ) (j : Fin 3) :
    path a t j = (a j).eval t := rfl

theorem exists_affine_path (x w : Space) : ∃ a : Coordinates,
    (∀ j, (a j).natDegree ≤ 1) ∧ path a = fun t => x + t • w := by
  let a : Coordinates := fun j => C (x j) + C (w j) * X
  have ha : ∀ j, (a j).natDegree ≤ 1 := fun _ =>
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le)
  have eq : path a = fun t => x + t • w := by
    funext t
    ext j
    change (C (x j) + C (w j) * X).eval t = x j + t * w j
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C, mul_comm]
  exact ⟨a, ha, eq⟩

theorem continuous_path (a : Coordinates) : Continuous (path a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun t => (analytic_eval (a j) t).continuousAt)

private def project (ℓ : Space →ₗ[ℝ] ℝ) (a : Coordinates) : ℝ[X] :=
  ∑ j, C (ℓ (EuclideanSpace.single j 1)) * a j

private theorem project_eval (ℓ : Space →ₗ[ℝ] ℝ) (a : Coordinates) (t : ℝ) :
    (project ℓ a).eval t = ℓ (path a t) := by
  have e : path a t = ∑ j, (a j).eval t • (EuclideanSpace.single j 1 : Space) := by
    ext k
    simp [WithLp.ofLp_sum, Pi.single_apply]
  rw [e, map_sum]
  simp [project, eval_finsetSum, mul_comm]

variable {ι : Type*} [Fintype ι] {d : ℕ} {A : ι → Coordinates} {B : ι → ℝ[X]}

/-- A vector of polynomial numerators for each power. -/
def vector (A : ι → Coordinates) (B : ι → ℝ[X]) (q e : ι → ℝ) (t : ℝ) : Space :=
  ∑ i, (q i * (B i).eval t ^ e i) • path (A i) t

private theorem separate {U : Set ℝ} {s : Finset ℝ} {V : ℝ → Space}
    (op : IsOpen U) (root : ∀ x ∈ s, x ∈ U ∧ Single (fun y => V y = 0) x) :
    ∃ ℓ : Space →ₗ[ℝ] ℝ, ∀ x ∈ s, ∃ D : Set ℝ, x ∈ D ∧ D ⊆ U ∧ IsPreconnected D ∧
      ∃ y ∈ D, ℓ (V y) ≠ 0 := by
  have witness (x : s) : ∃ ε : ℝ, 0 < ε ∧ Metric.ball x.val ε ⊆ U ∧
      ∃ y ∈ Metric.ball x.val ε, V y ≠ 0 := by
    obtain ⟨hx, _, near⟩ := root x x.property
    obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.mp op _ hx
    exact ⟨ε, pos, sub, ((eventually_mem_set.mpr
      (Metric.ball_mem_nhds x.val pos) |>.filter_mono nhdsWithin_le_nhds).and near).exists⟩
  choose ε pos sub y hy nz using witness
  obtain ⟨ℓ, sep⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x => V (y x)) nz
  refine ⟨ℓ, fun x hx => ?_⟩
  let i : s := ⟨x, hx⟩
  exact ⟨Metric.ball x (ε i), Metric.mem_ball_self (pos i), sub i,
    (convex_ball x _).isPreconnected, y i, hy i, sep i⟩

/-- Simultaneous zeros have the same bound as a single scalar test. -/
theorem count_vector {s : Finset ℝ}
    (ha : ∀ i j, (A i j).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d)
    (q e : ι → ℝ) (root : ∀ x ∈ s, x ∈ Positive B ∧
      Single (fun y => vector A B q e y = 0) x) :
    s.card ≤ budget d (Fintype.card ι * d) (Fintype.card ι) := by
  obtain ⟨ℓ, sep⟩ := separate (positive_open B) root
  let L i := C (q i) * project ℓ (A i)
  have hl (i) : (L i).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _
      fun j _ => (natDegree_C_mul_le _ _).trans (ha i j))
  have eq (t) : ∑ i, (L i).eval t * (B i).eval t ^ e i = ℓ (vector A B q e t) := by
    rw [vector, map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [L, eval_mul, eval_C, project_eval, map_smul, smul_eq_mul]
    ring
  apply count_all hl hb e
  intro x hx
  obtain ⟨D, dx, sub, connected, y, dy, ny⟩ := sep x hx
  obtain ⟨h, zero, _⟩ := root _ hx
  exact ⟨h, single_of_nonzero connected (fun _ ht => analytic_powers L e (sub ht))
    dx (by rw [eq, zero, map_zero]) ⟨y, dy, (eq y).symm ▸ ny⟩⟩

end
end Max.Hypotheses.PolyMax.Curve
