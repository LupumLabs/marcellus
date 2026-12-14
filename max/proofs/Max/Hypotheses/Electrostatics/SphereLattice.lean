import Max.Hypotheses.Electrostatics.SphereDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A sharp spherical interpolation grid

Lift a triangular array in the open disk to the upper hemisphere.
Lift its smaller triangle to the lower hemisphere as well. Newton
products separate the nodes in order of increasing planar degree.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Grid

variable {n : ℕ}

abbrev Index (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- The two triangles in the square label the upper and lower lifts. -/
def label (i : Index n) : ℕ × ℕ × ℕ :=
  if i.1.val + i.2.val ≤ n then (i.1.val, i.2.val, 0)
  else (n - i.1.val, n - i.2.val, 1)

private theorem label_inj : Function.Injective (label (n := n)) := by
  intro i j h
  apply Prod.ext <;> apply Fin.ext
  all_goals
    unfold label at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem label_degree (i : Index n) :
    (label i).1 + (label i).2.1 + (label i).2.2 ≤ n ∧ (label i).2.2 ≤ 1 := by
  unfold label
  split <;> dsimp <;> omega

def level (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

private theorem level_inj : Function.Injective level := by
  intro i j h
  simpa [level, one_div] using h

private theorem level_bound (k : ℕ) : level k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  have h : level k ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by simp)
  exact pow_le_pow_left₀ (by unfold level; positivity) h _

def height (a b : ℕ) := Real.sqrt (1 - level a ^ 2 - level b ^ 2)

private theorem height_pos (a b : ℕ) : 0 < 1 - level a ^ 2 - level b ^ 2 := by
  linarith [level_bound a, level_bound b]

variable (e : OrthonormalBasis (Fin 3) ℝ V)

private def lift (a b c : ℕ) : V :=
  e.repr.symm !₂[level a, level b, if c = 0 then height a b else -height a b]

private theorem norm_lift (a b c : ℕ) : ‖lift e a b c‖ = 1 := by
  have h : ‖lift e a b c‖ ^ 2 = 1 := by
    rw [lift, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖level a‖ ^ 2 + ‖level b‖ ^ 2 +
      ‖if c = 0 then height a b else -height a b‖ ^ 2 = 1
    simp only [Real.norm_eq_abs, sq_abs, height]
    split <;> simp only [neg_sq, Real.sq_sqrt (height_pos a b).le] <;> ring
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (lift e a b c)])

/-- A square array of points, expressed in an arbitrary orthonormal frame. -/
def node (i : Index n) : V := lift e (label i).1 (label i).2.1 (label i).2.2

theorem norm_node (i : Index n) : ‖node e i‖ = 1 := norm_lift e _ _ _

/-- Every point is in the same open hemisphere. Positive weights on
this interpolation grid cannot cancel even the first moment. -/
theorem first_moment_pos {q : Index n → ℝ} (positive : ∀ i, 0 < q i) :
    0 < inner ℝ (e 0) (∑ i, q i • node e i) := by
  rw [inner_sum]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rw [real_inner_smul_right, ← e.repr_apply_apply, node, lift, e.repr.apply_symm_apply]
  apply mul_pos (positive i)
  change 0 < level (label i).1
  unfold level
  positivity

private def factor (j : Fin 3) (r : ℝ) (x : V) := e.repr x j - r

private theorem factor_mem (j : Fin 3) (r : ℝ) : factor e j r ∈ space V 1 := by
  rw [space_one, mem_affine]
  exact ⟨-r, (EuclideanSpace.proj j).toLinearMap.comp e.repr.toLinearEquiv.toLinearMap,
    fun x => by change e.repr x j - r = -r + e.repr x j; ring⟩

private def prod (j : Fin 3) (k : ℕ) : V → ℝ :=
  ∏ t ∈ Finset.range k, factor e j (level t)

private theorem prod_mem (j : Fin 3) (k : ℕ) : prod e j k ∈ space V k := by
  induction k with
  | zero => rw [prod, Finset.range_zero, Finset.prod_empty]; exact const_mem 1
  | succ k ih =>
    rw [prod, Finset.prod_range_succ]
    exact mul_mem ih (factor_mem e j _)

private theorem prod_nonzero (j : Fin 3) (a b : ℕ) (x : V) (hx : e.repr x j = level b) :
    prod e j a x ≠ 0 ↔ a ≤ b := by
  rw [prod, Finset.prod_apply, Finset.prod_ne_zero_iff]
  simp only [factor, hx, ne_eq, sub_eq_zero, level_inj.eq_iff, Finset.mem_range]
  exact ⟨fun h => le_of_not_gt fun h' => h b h' rfl,
    fun h _ hk => ne_of_gt (hk.trans_le h)⟩

private def test (a b c : ℕ) :=
  prod e 0 a * prod e 1 b * factor e 2 (height a b) ^ c

private theorem test_mem (a b c : ℕ) : test e a b c ∈ space V (a + b + c) := by
  have hz := pow_mem (factor_mem e 2 (height a b)) c
  rw [one_mul] at hz
  exact mul_mem (mul_mem (prod_mem e 0 a) (prod_mem e 1 b)) hz

private theorem test_nonzero (a b c u v w : ℕ) :
    test e a b c (lift e u v w) ≠ 0 ↔
      a ≤ u ∧ b ≤ v ∧
        ((if w = 0 then height u v else -height u v) - height a b) ^ c ≠ 0 := by
  have hx : e.repr (lift e u v w) 0 = level u := by rw [lift, e.repr.apply_symm_apply]; rfl
  have hy : e.repr (lift e u v w) 1 = level v := by rw [lift, e.repr.apply_symm_apply]; rfl
  have hz : factor e 2 (height a b) (lift e u v w) =
      (if w = 0 then height u v else -height u v) - height a b := by
    rw [factor, lift, e.repr.apply_symm_apply]
    rfl
  simp only [test, Pi.mul_apply, Pi.pow_apply, mul_ne_zero_iff, hz,
    prod_nonzero e 0 a u _ hx, prod_nonzero e 1 b v _ hy, and_assoc]

private def degree (i : Index n) : ℕ :=
  2 * ((label i).1 + (label i).2.1) + (label i).2.2

private def probe (i : Index n) : restrictions V n :=
  ⟨_, _, mono (label_degree i).1 (test_mem e _ _ _), rfl⟩

def evaluation (i : Index n) : Module.Dual ℝ (restrictions V n) :=
  (LinearMap.proj ⟨node e i, norm_node e i⟩).domRestrict (restrictions V n)

private theorem probe_nonzero (i : Index n) : evaluation e i (probe e i) ≠ 0 := by
  apply (test_nonzero e (label i).1 (label i).2.1 (label i).2.2
    (label i).1 (label i).2.1 (label i).2.2).mpr
  refine ⟨le_rfl, le_rfl, ?_⟩
  split
  · rename_i h
    simp [h]
  · apply pow_ne_zero
    have h : 0 < height (label i).1 (label i).2.1 := Real.sqrt_pos.mpr (height_pos _ _)
    linarith

private theorem probe_zero (i j : Index n) (hle : degree j ≤ degree i) (hne : j ≠ i) :
    evaluation e j (probe e i) = 0 := by
  by_contra hz
  obtain ⟨hx, hy, hz⟩ := (test_nonzero e (label i).1 (label i).2.1 (label i).2.2
    (label j).1 (label j).2.1 (label j).2.2).mp hz
  have hi := (label_degree i).2
  have hj := (label_degree j).2
  unfold degree at hle
  have ha : (label j).1 = (label i).1 := by omega
  have hb : (label j).2.1 = (label i).2.1 := by omega
  have hc : (label j).2.2 ≠ (label i).2.2 := fun h =>
    hne (label_inj (Prod.ext ha (Prod.ext hb h)))
  simp [ha, hb, show (label j).2.2 = 0 by omega, show (label i).2.2 = 1 by omega] at hz

/-- The Newton products give a triangular evaluation matrix with nonzero diagonal. -/
theorem independent (n : ℕ) : LinearIndependent ℝ (evaluation e (n := n)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  by_contra h
  let s := Finset.univ.filter fun j => g j ≠ 0
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image degree ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, h⟩⟩
  have he := LinearMap.congr_fun hg (probe e j)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at he
  · exact mul_ne_zero (Finset.mem_filter.mp hj).2 (probe_nonzero e j) he
  intro k hk hkj
  by_cases hzero : g k = 0
  · rw [hzero, zero_mul]
  rw [probe_zero e j k (hmax k (Finset.mem_filter.mpr ⟨hk, hzero⟩)) hkj, mul_zero]

end Grid

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
