import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Center
import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Cluster
import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Roots

/-! # Data of an exact local Coulomb grid -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ} {p : Fin n → Space} {q : Fin n → ℝ} {δ : ℝ}
  {y : Fin k × Fin k → Space}

/-- Exhaustion concerns the full spatial ball. Every root there is regular
and lies in the indicated plane. -/
structure Exact (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ)
    (y : Fin k × Fin k → Space) : Prop where
  injective : Function.Injective y
  near : ∀ i, y i ∈ Metric.ball (0 : Space) δ
  flat : ∀ i, y i 1 = 0
  regular : ∀ i, Nondegenerate p q (y i)
  exhaustive : ∀ u ∈ Metric.ball (0 : Space) δ, Equilibrium p q u → ∃ i, y i = u

theorem Exact.range (h : Exact p q δ y) :
    {u ∈ Metric.ball (0 : Space) δ | Equilibrium p q u} = Set.range y := by
  ext u
  exact ⟨fun ⟨hu,he⟩ => h.exhaustive u hu he, by
    rintro ⟨i,rfl⟩
    exact ⟨h.near i, (h.regular i).1⟩⟩

theorem Exact.ncard (h : Exact p q δ y) :
    {u ∈ Metric.ball (0 : Space) δ | Equilibrium p q u}.ncard = k^2 := by
  rw [h.range, Set.ncard_range_of_injective h.injective]
  simp [Nat.card_eq_fintype_card, sq]

theorem grid_injective {a : Fin k → ℝ} (inj : Function.Injective a) :
    Function.Injective (fun i : Fin k × Fin k => grid (a i.1) (a i.2)) :=
  fun _ _ h => Prod.ext (inj (congrFun h 0)) (inj (congrFun h 2))

namespace Rule

variable (R : Rule k n β)

theorem polynomial (P : ℝ[X]) (i : Fin n) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ s, R.charge P s i = Q.eval s := by
  refine ⟨∑ j ∈ range (k+1), C (P.coeff j * R.w j i) * X^(k-j),
    natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)), fun s => ?_⟩
  rw [charge, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem mass (P : ℝ[X]) (s : ℝ) : ∑ i, R.charge P s i = 0 := by
  simp only [charge]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have h := R.low j (Nat.le_of_lt_succ (mem_range.mp hj)) 0 0 (Nat.succ_pos j)
  rw [← mul_sum, show ∑ i, R.w j i = 0 by simpa using h, mul_zero]

theorem signs {P : ℝ[X]} (lead : P.coeff k = 1) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    ∀ i, 0 < R.charge P s i * R.charge P 0 i := by
  refine eventually_all.mpr fun i => ?_
  have ne : R.charge P 0 i ≠ 0 := by rw [R.charge_zero lead]; exact R.nonzero i
  have h : Continuous (fun s => R.charge P s i * R.charge P 0 i) :=
    ((continuous_apply i).comp (R.charge_continuous P)).mul continuous_const
  exact (h.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr ne))).filter_mono
    nhdsWithin_le_nhds

theorem leading_flat (β : ℝ) (k : ℕ) (u v : ℝ) :
    leading β k !₂[u,0,v] = !₂[-(u^k),0,-(β*v^k)] := by
  change -pack (model β (X^k) (grid u v)) = _
  rw [model_grid]
  ext i
  fin_cases i <;> simp [grid, pack]

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
