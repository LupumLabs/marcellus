import Max.BackwardEuler.VariableStepLeapfrog
import Mathlib.Analysis.Complex.Exponential

/-! # Stability of variable-step leapfrog

The CFL margin compares each frozen-step energy with the same physical energy.
When a squared half-step decreases, the energy comparison costs a factor controlled by
the decrease and an upper bound on the squared-curl stiffness. No lower bound on curl
is required.
-/

namespace Max.VariableStepStability

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StaggeredLeapfrog (stiffness)
open VariableStepLeapfrog (Step Steps energy physicalEnergy)

section Ordered

variable {K E B : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]

/-- The squared half-step spends at most the fraction `1 - η` of the electric mass. -/
def CFL (mass : BilinForm K E) (magnetic : BilinForm K B) (curl : E →ₗ[K] B)
    (τ η : K) : Prop :=
  ∀ x, (τ / 2) ^ 2 * stiffness magnetic curl x x ≤ (1 - η) * mass x x

/-- Positive decrease in the squared half-step when the step changes from `τ` to `τ'`. -/
def stepDecrease (τ τ' : K) : K := max 0 ((τ / 2) ^ 2 - (τ' / 2) ^ 2)

/-- Upper bound on the factor from changing the step at a fixed state. -/
def adjustmentFactor (η κ τ τ' : K) : K := 1 + (κ / η) * stepDecrease τ τ'

variable {mass : BilinForm K E} {magnetic : BilinForm K B} {curl : E →ₗ[K] B}
  {τ τ' η κ : K}

/-- Once the stiffness has a mass-relative upper bound, the CFL check is scalar. -/
theorem cfl_of_stiffness_bound (hM : mass.IsPosSemidef)
    (upper : ∀ x, stiffness magnetic curl x x ≤ κ * mass x x)
    (stepCap : (τ / 2) ^ 2 * κ ≤ 1 - η) : CFL mass magnetic curl τ η := by
  intro x
  calc
    _ ≤ (τ / 2) ^ 2 * (κ * mass x x) := mul_le_mul_of_nonneg_left (upper x) (sq_nonneg _)
    _ = ((τ / 2) ^ 2 * κ) * mass x x := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right stepCap (hM.isNonneg.nonneg x)

/-- The modified energy lies between the physical energy times the CFL margin and the
physical energy itself. The face mass may vanish on a nonzero curl. -/
theorem energy_bounds (hB : magnetic.IsPosSemidef) (hη : η ≤ 1)
    (cfl : CFL mass magnetic curl τ η) (z : E × B) :
    η * physicalEnergy mass magnetic z ≤ energy mass magnetic curl τ z ∧
      energy mass magnetic curl τ z ≤ physicalEnergy mass magnetic z := by
  have stiff : 0 ≤ stiffness magnetic curl z.1 z.1 := hB.isNonneg.nonneg (curl z.1)
  have face := hB.isNonneg.nonneg z.2
  constructor
  · unfold energy physicalEnergy
    linarith only [cfl z.1, mul_nonneg (sub_nonneg.mpr hη) face]
  · exact sub_le_self _ (mul_nonneg (sq_nonneg _) stiff)

theorem one_le_adjustmentFactor (hη : 0 < η) (hκ : 0 ≤ κ) (τ τ' : K) :
    1 ≤ adjustmentFactor η κ τ τ' :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hκ hη.le) (le_max_left _ _))

/-- Changing the weight at one state costs at most one adjustment factor, using the CFL
margin for the old weight. -/
theorem energy_reweight (hB : magnetic.IsPosSemidef) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hκ : 0 ≤ κ) (upper : ∀ x, stiffness magnetic curl x x ≤ κ * mass x x)
    (cfl : CFL mass magnetic curl τ η) (τ' : K) (z : E × B) :
    energy mass magnetic curl τ' z ≤ adjustmentFactor η κ τ τ' * energy mass magnetic curl τ z := by
  have electric : η * mass z.1 z.1 ≤ energy mass magnetic curl τ z :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hB.isNonneg.nonneg z.2)) hη.le).trans
      (energy_bounds hB hη₁ cfl z).1
  have stiff : stiffness magnetic curl z.1 z.1 ≤ (κ / η) * energy mass magnetic curl τ z := calc
    _ ≤ κ * mass z.1 z.1 := upper z.1
    _ = (κ / η) * (η * mass z.1 z.1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left electric (div_nonneg hκ hη.le)
  have switchTerm := calc
    ((τ / 2) ^ 2 - (τ' / 2) ^ 2) * stiffness magnetic curl z.1 z.1
        ≤ stepDecrease τ τ' * stiffness magnetic curl z.1 z.1 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hB.isNonneg.nonneg (curl z.1))
    _ ≤ stepDecrease τ τ' * ((κ / η) * energy mass magnetic curl τ z) :=
      mul_le_mul_of_nonneg_left stiff (le_max_left _ _)
  calc
    _ = energy mass magnetic curl τ z +
        ((τ / 2) ^ 2 - (τ' / 2) ^ 2) * stiffness magnetic curl z.1 z.1 := by unfold energy; ring
    _ ≤ _ := by unfold adjustmentFactor; linarith only [switchTerm]

/-- One exact loaded step followed by a change of weight. The work is signed. -/
theorem energy_step_bound (hM : mass.IsPosSemidef) (hB : magnetic.IsPosSemidef)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hκ : 0 ≤ κ)
    (upper : ∀ x, stiffness magnetic curl x x ≤ κ * mass x x)
    (cfl : CFL mass magnetic curl τ η) {z z' : E × B} {j : Dual K E}
    (step : Step mass magnetic curl τ z z' j) (τ' : K) :
    energy mass magnetic curl τ' z' ≤
      adjustmentFactor η κ τ τ' * (energy mass magnetic curl τ z + j (z'.1 + z.1)) := by
  have balance := VariableStepLeapfrog.energy_step hM.isSymm hB.isSymm step
  have frozen : energy mass magnetic curl τ z' = energy mass magnetic curl τ z + j (z'.1 + z.1) :=
    by linarith only [balance]
  simpa only [← frozen] using energy_reweight hB hη hη₁ hκ upper cfl τ' z'

variable {steps : ℕ → K} {state : ℕ → E × B} {load : ℕ → Dual K E}

/-- Finite-horizon bound on physical energy with explicit adjustment factors and accumulated
absolute impulse work. The CFL margin is needed through the endpoint. -/
theorem physical_bound_product (hM : mass.IsPosSemidef) (hB : magnetic.IsPosSemidef)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hκ : 0 ≤ κ)
    (upper : ∀ x, stiffness magnetic curl x x ≤ κ * mass x x)
    (trajectory : Steps mass magnetic curl steps state load) (N : ℕ)
    (cfl : ∀ n ≤ N, CFL mass magnetic curl (steps n) η) :
    η * physicalEnergy mass magnetic (state N) ≤
      (∏ n ∈ Finset.range N, adjustmentFactor η κ (steps n) (steps (n + 1))) *
        (energy mass magnetic curl (steps 0) (state 0) +
          ∑ n ∈ Finset.range N, |load n ((state (n + 1)).1 + (state n).1)|) := by
  let H (n : ℕ) := energy mass magnetic curl (steps n) (state n)
  let w (n : ℕ) := load n ((state (n + 1)).1 + (state n).1)
  let a (n : ℕ) := adjustmentFactor η κ (steps n) (steps (n + 1))
  have ha (n : ℕ) : 1 ≤ a n := one_le_adjustmentFactor hη hκ _ _
  apply (energy_bounds hB hη₁ (cfl N le_rfl) (state N)).1.trans
  change H N ≤ (∏ n ∈ Finset.range N, a n) * (H 0 + ∑ n ∈ Finset.range N, |w n|)
  induction N with
  | zero => simp
  | succ N ih =>
    have prev := ih fun n hn => cfl n (Nat.le_succ_of_le hn)
    have across : H (N + 1) ≤ a N * (H N + w N) :=
      energy_step_bound hM hB hη hη₁ hκ upper (cfl N (Nat.le_succ N)) (trajectory N) _
    have prod_one : 1 ≤ ∏ n ∈ Finset.range N, a n := Finset.one_le_prod fun n _ => ha n
    have work := (le_abs_self (w N)).trans (le_mul_of_one_le_left (abs_nonneg _) prod_one)
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc
      _ ≤ a N * (H N + w N) := across
      _ ≤ a N * ((∏ n ∈ Finset.range N, a n) * (H 0 + ∑ n ∈ Finset.range N, |w n|) +
            (∏ n ∈ Finset.range N, a n) * |w N|) :=
        mul_le_mul_of_nonneg_left (add_le_add prev work) (zero_le_one.trans (ha N))
      _ = _ := by ring

/-- For nondecreasing squared half-steps the switch term is nonpositive. The
sum of signed work bounds the modified energy change using only endpoint CFL. -/
theorem physical_bound_of_monotone (hM : mass.IsPosSemidef) (hB : magnetic.IsPosSemidef)
    (hη₁ : η ≤ 1) (trajectory : Steps mass magnetic curl steps state load) (N : ℕ)
    (cfl : CFL mass magnetic curl (steps N) η)
    (mono : ∀ n < N, (steps n / 2) ^ 2 ≤ (steps (n + 1) / 2) ^ 2) :
    η * physicalEnergy mass magnetic (state N) ≤ energy mass magnetic curl (steps 0) (state 0) +
      ∑ n ∈ Finset.range N, load n ((state (n + 1)).1 + (state n).1) := by
  apply (energy_bounds hB hη₁ cfl (state N)).1.trans
  apply sub_le_iff_le_add'.mp
  rw [VariableStepLeapfrog.energy_ledger hM.isSymm hB.isSymm trajectory N]
  apply Finset.sum_le_sum
  intro n hn
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mono n (Finset.mem_range.mp hn)))
    (hB.isNonneg.nonneg (curl (state (n + 1)).1))

end Ordered

section Real

variable {η κ : ℝ} {steps : ℕ → ℝ}

/-- The product costs at most an exponential in cumulative positive decreases. -/
theorem adjustment_product_le_exp (hη : 0 < η) (hκ : 0 ≤ κ) (steps : ℕ → ℝ) (N : ℕ) :
    (∏ n ∈ Finset.range N, adjustmentFactor η κ (steps n) (steps (n + 1))) ≤
      Real.exp ((κ / η) * ∑ n ∈ Finset.range N, stepDecrease (steps n) (steps (n + 1))) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · exact fun n _ => zero_le_one.trans (one_le_adjustmentFactor hη hκ _ _)
  · intro n _
    simpa only [adjustmentFactor, add_comm] using
      Real.add_one_le_exp ((κ / η) * stepDecrease (steps n) (steps (n + 1)))

variable {E B : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
  {mass : BilinForm ℝ E} {magnetic : BilinForm ℝ B} {curl : E →ₗ[ℝ] B}
  {state : ℕ → E × B} {load : ℕ → Dual ℝ E}

/-- If every prefix spends at most `V` in downward variation and at most `W` in absolute
impulse work, the same explicit bound holds at every endpoint. -/
theorem physical_bound_of_variation (hM : mass.IsPosSemidef) (hB : magnetic.IsPosSemidef)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hκ : 0 ≤ κ)
    (upper : ∀ x, stiffness magnetic curl x x ≤ κ * mass x x)
    (trajectory : Steps mass magnetic curl steps state load)
    (cfl : ∀ n, CFL mass magnetic curl (steps n) η) {V W : ℝ}
    (variation : ∀ N, ∑ n ∈ Finset.range N, stepDecrease (steps n) (steps (n + 1)) ≤ V)
    (work : ∀ N, ∑ n ∈ Finset.range N, |load n ((state (n + 1)).1 + (state n).1)| ≤ W) (N : ℕ) :
    η * physicalEnergy mass magnetic (state N) ≤
      Real.exp ((κ / η) * V) * (energy mass magnetic curl (steps 0) (state 0) + W) := by
  have initial : 0 ≤ energy mass magnetic curl (steps 0) (state 0) :=
    (mul_nonneg hη.le (add_nonneg (hM.isNonneg.nonneg _) (hB.isNonneg.nonneg _))).trans
      (energy_bounds hB hη₁ (cfl 0) (state 0)).1
  have cost := (adjustment_product_le_exp hη hκ steps N).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (variation N) (div_nonneg hκ hη.le)))
  exact (physical_bound_product hM hB hη hη₁ hκ upper trajectory N (fun n _ => cfl n)).trans
    (mul_le_mul cost (add_le_add le_rfl (work N))
      (add_nonneg initial (Finset.sum_nonneg fun n _ => abs_nonneg _)) (Real.exp_nonneg _))

end Real

/--
info: 'Max.VariableStepStability.energy_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_bounds

/--
info: 'Max.VariableStepStability.energy_step_bound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_step_bound

/--
info: 'Max.VariableStepStability.physical_bound_product' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_bound_product

/--
info: 'Max.VariableStepStability.physical_bound_of_monotone' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_bound_of_monotone

/--
info: 'Max.VariableStepStability.physical_bound_of_variation' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_bound_of_variation

end Max.VariableStepStability
