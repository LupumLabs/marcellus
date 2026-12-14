import Navier.CyclicTail.RelaxationFive

/-!
# Finite dual tests for a quadratic metric

Factor the sum of the symmetrized test products before charging the upper and
lower metric bounds. All factor entries, weights and mass checks are rational.
The image equalities are in the full lattice, including every outgoing row.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace

set_option autoImplicit false

namespace MetricDual

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- A positive sum of rank-one terms. Weights avoid taking square roots. -/
structure Factors (ι α : Type*) where
  col : α → ι → ℚ
  weight : α → ℚ
  nonneg : ∀ k, 0 ≤ weight k

def product (w : κ → ℚ) (x y : κ → ι → ℚ) (i j : ι) : ℚ :=
  ∑ k, w k * (x k i * y k j)

def Factors.gram (U : Factors ι α) := product U.weight U.col U.col

/-- Squared Frobenius norm, with the physical mass of each coordinate. -/
def Factors.mass (U : Factors ι α) (d : ι → ℚ) : ℚ :=
  ∑ i, U.gram i i * d i

/-- Pair a test with its checkerboard reflection. -/
def reflected (color : ι → Bool) (x : ι → ℚ) (s : Bool) (i : ι) : ℚ :=
  if s && color i then -x i else x i

/-- Project the complete input and image separately onto each color. -/
def chords (color : ι → Bool) (x y : ι → ℚ) {t : Bool → ℚ}
    (ht : ∀ s, 0 < t s) (sign : ℚ) : Factors ι Bool where
  col s i := if color i = s then x i + sign * t s * y i else 0
  weight s := (t s)⁻¹
  nonneg s := (inv_pos.mpr (ht s)).le

omit [Fintype ι] in
/-- A two-color chord gives a factor identity with just two columns per sign.
Each column can have its own length even when the metric mixes the colors. -/
theorem chord_identity (color : ι → Bool) (x y : ι → ℚ) {t : Bool → ℚ}
    (ht : ∀ s, 0 < t s) (i j : ι) :
    product (fun _ => 1) (reflected color x) (reflected color y) i j +
      product (fun _ => 1) (reflected color y) (reflected color x) i j =
      (chords color x y ht 1).gram i j - (chords color x y ht (-1)).gram i j := by
  have h₀ := (ht false).ne'
  have h₁ := (ht true).ne'
  cases hi : color i <;> cases hj : color j <;>
    simp [Factors.gram, product, reflected, chords, hi, hj] <;>
    field_simp <;> ring

noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

def vector (e : ι → Lattice) (x : ι → ℚ) : Lattice :=
  ∑ i, (x i : ℝ) • e i

private def pair (M : Op) (e : ι → Lattice) (A : ι → ι → ℚ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) * ⟪M (e i), e j⟫_ℝ

private theorem pair_product (M : Op) (e : ι → Lattice)
    (w : κ → ℚ) (x y : κ → ι → ℚ) :
    pair M e (product w x y) =
      ∑ k, (w k : ℝ) * ⟪M (vector e (x k)), vector e (y k)⟫_ℝ := by
  simp only [pair, product, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, vector, map_sum,
    map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {M : Op} {m b : ℝ} {e : ι → Lattice} {d : ι → ℚ}

private theorem pair_scale [DecidableEq ι]
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then (d i : ℝ) else 0)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (U : Factors ι α) :
    m * (U.mass d : ℝ) ≤ pair M e U.gram ∧ pair M e U.gram ≤ b * (U.mass d : ℝ) := by
  have mass : (U.mass d : ℝ) = pair (ContinuousLinearMap.id ℝ Lattice) e U.gram := by
    simp [Factors.mass, pair, he]
  rw [mass, Factors.gram, pair_product, pair_product]
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, Finset.mul_sum]
  have hw (k : α) : 0 ≤ (U.weight k : ℝ) := by exact_mod_cast U.nonneg k
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scale _).1 (hw k)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm b]
    exact mul_le_mul_of_nonneg_left (scale _).2 (hw k)

/-- For one endpoint it suffices to know dissipation on the chosen directions.
The factorization uses twice the symmetric part to avoid halves. -/
theorem bound [DecidableEq ι]
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then (d i : ℝ) else 0)
    (hs : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    {w : κ → ℚ} {x y : κ → ι → ℚ} (hw : ∀ k, 0 ≤ w k)
    (ht : ∀ k, 0 ≤ ⟪M (vector e (x k)), vector e (y k)⟫_ℝ)
    {U : Factors ι α} {V : Factors ι β}
    (hfac : ∀ i j, product w x y i j + product w y x i j = U.gram i j - V.gram i j) :
    m * (V.mass d : ℝ) ≤ b * (U.mass d : ℝ) := by
  have h : pair M e (product w x y) + pair M e (product w y x) =
      pair M e U.gram - pair M e V.gram := by
    have eq := congrArg (pair M e) (funext fun i => funext (hfac i))
    simpa only [pair, Rat.cast_add, Rat.cast_sub, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] using eq
  have symm (u v : Lattice) : ⟪M v, u⟫_ℝ = ⟪M u, v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hs, real_inner_comm]
  rw [pair_product, pair_product] at h
  have nonneg := Finset.sum_nonneg (s := Finset.univ) fun k _ =>
    mul_nonneg (show 0 ≤ (w k : ℝ) by exact_mod_cast hw k) (ht k)
  have rev : 0 ≤ ∑ k, (w k : ℝ) * ⟪M (vector e (y k)), vector e (x k)⟫_ℝ := by
    simpa only [symm (vector e (y _))] using nonneg
  exact (pair_scale he scale V).1.trans ((sub_nonneg.mp
    (h ▸ add_nonneg nonneg rev)).trans (pair_scale he scale U).2)

end
end MetricDual

open MetricDual

/-- A finite exclusion test allowing a different amplitude for each input. -/
theorem CommonMetric.dual {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}
    (h : CommonMetric M m b ρ)
    {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α] [Fintype β]
    {e : ι → Lattice} {d : ι → ℚ}
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then (d i : ℝ) else 0)
    {a : κ → ℝ} (ha : ∀ k, |a k| ≤ 20)
    {w : κ → ℚ} {x y : κ → ι → ℚ} (hw : ∀ k, 0 ≤ w k)
    (hy : ∀ k, vector e (y k) = atAmplitude (a k) (vector e (x k)) - ρ • vector e (x k))
    {U : Factors ι α} {V : Factors ι β}
    (hfac : ∀ i j, product w x y i j + product w y x i j = U.gram i j - V.gram i j)
    {c : ℚ} (hu : 0 < U.mass d) (hc : c ^ 2 * U.mass d < V.mass d) :
    (c : ℝ) < Real.sqrt (b / m) := by
  have test (k : κ) : 0 ≤ ⟪M (vector e (x k)), vector e (y k)⟫_ℝ := by
    rw [hy]
    exact h.dissipation _ (ha k) _
  have bound := MetricDual.bound he h.selfAdjoint h.scale hw test hfac
  have lt : (c : ℝ) ^ 2 * (U.mass d : ℝ) < (V.mass d : ℝ) := by exact_mod_cast hc
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ h.positive]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (U.mass d : ℝ) by exact_mod_cast hu.le)
  rw [mul_comm _ m, mul_assoc]
  exact (mul_lt_mul_of_pos_left lt h.positive).trans_le bound

end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.dual

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.chord_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.chord_identity
