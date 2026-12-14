import Max.Fracture.CollectiveFractureLoadInterval

/-! A common elastic correction for all crack completions at a simplex load. -/

namespace Max.CollectiveFracture.LoadSimplex

open scoped BigOperators

set_option autoImplicit false
noncomputable section

variable {I V E : Type*} [Fintype I] (A : Instance V E)

/-- The registered anchor plus the same affine combination of shifts at every pin. -/
def FeasibleAt (d : I → V → ℚ) (w : I → ℝ) (u : V → ℝ) : Prop :=
  ∀ v a, A.anchor v = some a → u v = (a : ℝ) + ∑ i, w i * (d i v : ℝ)

/-- The lift of the barycentric load, before adding the base displacements. -/
def meanLift (w : I → ℝ) (h : I → V → ℝ) (v : V) : ℝ :=
  ∑ i, w i * h i v

private theorem shifted_square (w a : I → ℝ) (hw : ∑ i, w i = 1) (z : ℝ) :
    let m := ∑ i, w i * a i
    (∑ i, w i * (z + (a i - m)) ^ 2) = z ^ 2 + ∑ i, w i * (a i - m) ^ 2 := by
  dsimp only
  let m := ∑ i, w i * a i
  have centered : (∑ i, w i * (a i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, m, sub_self]
  calc
    _ = ∑ i, (w i * z ^ 2 + (w i * (a i - m)) * (2 * z) + w i * (a i - m) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      change w i * (z + (a i - m)) ^ 2 = _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hw, centered, one_mul, zero_mul, add_zero]

private theorem elastic_variance (S : Finset E) (w : I → ℝ) (h : I → V → ℝ)
    (hw : ∑ i, w i = 1) (u : V → ℝ) :
    (∑ i, w i * A.elastic S (fun v => u v + (h i v - meanLift w h v))) =
      A.elastic S u + ∑ i, w i * A.elastic S (fun v => h i v - meanLift w h v) := by
  unfold Instance.elastic
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have drop_mean : A.drop (meanLift w h) e = ∑ i, w i * A.drop (h i) e := by
    simp only [Instance.drop, meanLift, mul_sub, Finset.sum_sub_distrib]
  have drop_centered (i : I) : A.drop (fun v => h i v - meanLift w h v) e =
      A.drop (h i) e - A.drop (meanLift w h) e := by
    unfold Instance.drop
    ring
  have drop_shifted (i : I) : A.drop (fun v => u v + (h i v - meanLift w h v)) e =
      A.drop u e + (A.drop (h i) e - A.drop (meanLift w h) e) := by
    unfold Instance.drop
    ring
  simp_rw [drop_centered, drop_shifted, drop_mean]
  let k := (A.stiffness e : ℝ) / 2
  have rearrange (b z : ℝ) : z * ((A.stiffness e : ℝ) * b ^ 2 / 2) = k * (z * b ^ 2) := by
    dsimp [k]
    ring
  simp_rw [rearrange, ← Finset.mul_sum, shifted_square w (fun i => A.drop (h i) e) hw,
    mul_add]
  dsimp [k]
  ring

variable [DecidableEq E]

/-- The centered energies can be charged once on every spring still eligible
to be retained. Vertex bounds and lifts share the same deletion context. -/
theorem correctedBound {ctx : Context E} (d : I → V → ℚ) (h : I → V → ℝ)
    (extend : ∀ i v a, A.anchor v = some a → h i v = (d i v : ℝ))
    (w : I → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (L : I → ℝ) (vertex : ∀ i, (LoadInterval.shifted A (d i) 1).LowerBound ctx (L i))
    (crack : Finset E) (covers : ctx.Covers A.current crack)
    (u : V → ℝ) (feasible : FeasibleAt A d w u) :
    (∑ i, w i * L i) -
        (∑ i, w i * A.elastic (A.current \ ctx.broken) (fun v => h i v - meanLift w h v))
      ≤ A.energy crack u := by
  have pin (i : I) : (LoadInterval.shifted A (d i) 1).Feasible
      (fun v => u v + (h i v - meanLift w h v)) := by
    intro v a ha
    cases hp : A.anchor v with
    | none => simp [LoadInterval.shifted, hp] at ha
    | some base =>
      simp only [LoadInterval.shifted, hp, Option.map_some, one_mul, Option.some.injEq] at ha
      subst a
      change u v + (h i v - meanLift w h v) = ((base + d i v : ℚ) : ℝ)
      rw [feasible v base hp, Rat.cast_add, extend i v base hp]
      simp only [meanLift, extend _ v base hp]
      ring
  have hdrop (i : I) :
      L i ≤ A.elastic (A.current \ crack) (fun v => u v + (h i v - meanLift w h v)) +
        A.charge crack :=
    vertex i crack (fun v => u v + (h i v - meanLift w h v)) covers (pin i)
  have blended : (∑ i, w i * L i) ≤
      ∑ i, w i * (A.elastic (A.current \ crack) (fun v => u v + (h i v - meanLift w h v)) +
        A.charge crack) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdrop i) (hw₀ i)
  have charge : (∑ i, w i * A.charge crack) = A.charge crack := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  simp only [mul_add, Finset.sum_add_distrib] at blended
  rw [elastic_variance A _ w h hw₁ u, charge] at blended
  have correction : (∑ i, w i * A.elastic (A.current \ crack) (fun v => h i v - meanLift w h v)) ≤
      ∑ i, w i * A.elastic (A.current \ ctx.broken) (fun v => h i v - meanLift w h v) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw₀ i)
    unfold Instance.elastic
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff_right A.current covers.2.1)
    intro e _ _
    have hk : (0 : ℝ) < A.stiffness e := by exact_mod_cast A.stiffness_pos e
    exact div_nonneg (mul_nonneg hk.le (sq_nonneg _)) (by norm_num)
  unfold Instance.energy
  exact sub_le_iff_le_add.mpr (blended.trans (by linarith only [correction]))

end

end Max.CollectiveFracture.LoadSimplex

/-- info: 'Max.CollectiveFracture.LoadSimplex.correctedBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.LoadSimplex.correctedBound
