import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Modes

/-! # A polynomial family of strengths

The degree j+1 mode has scale s^(k-j). Its potential, divided by
s^(k+1), converges to a harmonic primitive of the j-th monomial.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics Filter Topology Finset Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

structure Rule (k n : ℕ) (β : ℝ) where
  p : Fin n → Space
  w : ℕ → Fin n → ℝ
  inj : Function.Injective p
  unit : ∀ i, ‖p i‖ = 1
  rational : ∀ i j, ∃ r : ℚ, p i j = (r : ℝ)
  symmetry : ∃ e : Equiv.Perm (Fin n), (∀ i, p (e i) = mirror (p i)) ∧
    ∀ j i, w j (e i) = w j i
  nonzero : ∀ i, w k i ≠ 0
  low : ∀ j ≤ k, Cancels p (w j) (j+1)
  top : ∀ j ≤ k, ∀ x, remainder p (w j) (j+1) (0,x) =
    (j + 1 : ℝ)⁻¹ * wave β (j+1) x

theorem rule (k : ℕ) (hb : 0 < β) : Nonempty (Rule k (4*k+4) β) := by
  classical
  let E : Fin (4*k+4) ≃ Nodes k := (Fintype.equivFinOfCardEq (by
    simp [Nodes, Wing]
    omega)).symm
  let p := nodes ∘ E
  let c (j : ℕ) := (j + 1 : ℝ)⁻¹ / Realization.factor (j+1)
  let W (j : ℕ) (hj : j ≤ k) := (mode (Nat.succ_le_succ hj)).some
  let w (j : ℕ) (i) := if h : j ≤ k then c j * (W j h).weights β (E i) else 0
  have sum (j : ℕ) (h : j ≤ k) (x : Space) (d : ℕ) :
      ∑ i, w j i * ⟪x,p i⟫^d = c j * ∑ i, (W j h).weights β i * ⟪x,nodes i⟫^d := by
    rw [← Equiv.sum_comp E (fun i => (W j h).weights β i * ⟪x,nodes i⟫^d), mul_sum]
    simp only [w, dif_pos h, p, Function.comp_apply, mul_assoc]
  refine ⟨p, w, nodes_injective.comp E.injective, fun _ => nodes_unit _,
    fun _ _ => nodes_rational _ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨E.trans ((reflect_sq.toPerm reflect).trans E.symm), ?_, ?_⟩
    · intro i
      change nodes (E (E.symm (reflect (E i)))) = mirror (nodes (E i))
      rw [E.apply_symm_apply, nodes_reflect]
    intro j i
    change w j (E.symm (reflect (E i))) = _
    by_cases h : j ≤ k
    · simp [w, h, Mode.weights_even]
    simp [w, h]
  · intro i
    rw [show w k i = c k * (W k le_rfl).weights β (E i) by simp [w]]
    exact mul_ne_zero (div_ne_zero (by positivity) (factor_ne _)) (Mode.weights_ne _ hb _)
  · intro j hj x d hd
    rw [sum j hj, Mode.test, (W j hj).low x d hd, (W j hj).low _ d hd]
    ring
  · intro j hj x
    rw [remainder_zero, sum j hj, Mode.test_top, ← mul_assoc]
    unfold c
    rw [mul_div_cancel₀ _ (factor_ne _)]

namespace Rule

variable (R : Rule k n β)

def charge (P : ℝ[X]) (s : ℝ) (i : Fin n) :=
  ∑ j ∈ range (k+1), (s^(k-j) * P.coeff j) * R.w j i

theorem charge_continuous (P : ℝ[X]) : Continuous (R.charge P) := by
  unfold charge
  fun_prop

theorem charge_zero {P : ℝ[X]} (lead : P.coeff k = 1) : R.charge P 0 = R.w k := by
  funext i
  rw [charge, sum_range_succ, lead, Nat.sub_self, pow_zero, one_mul, one_mul]
  rw [sum_eq_zero, zero_add]
  intro j hj
  simp [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hj)).ne']

theorem charge_monomial (s : ℝ) : R.charge (X^k) s = R.w k := by
  funext i
  simp [charge, coeff_X_pow]

def profile (P : ℝ[X]) (z : ℝ × Space) :=
  ∑ j ∈ range (k+1), P.coeff j * remainder R.p (R.w j) (j+1) z

theorem smooth (P : ℝ[X]) (x : Space) : ContDiffAt ℝ 2 (R.profile P) (0,x) :=
  ContDiffAt.sum fun _ _ => contDiffAt_const.mul (remainder_smooth _ _ _ _)

theorem realizes (P : ℝ[X]) (x : Space) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,x), Kelvin.potential R.p (R.charge P z.1) (z.1 • z.2) =
      z.1^(k+1) * R.profile P z := by
  have modes : ∀ᶠ z : ℝ × Space in 𝓝 (0,x), ∀ j ∈ range (k+1),
      Kelvin.potential R.p (R.w j) (z.1 • z.2) =
        z.1^(j+1) * remainder R.p (R.w j) (j+1) z := by
    exact (eventually_all_finset _).mpr fun j hj =>
      (R.low j (Nat.le_of_lt_succ (mem_range.mp hj))).expand R.unit (by omega) x
  filter_upwards [modes] with z hz
  rw [Kelvin.potential, profile, mul_sum]
  simp only [charge, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [mul_div_assoc, ← mul_sum]
  rw [← Kelvin.potential, hz j hj, mul_mul_mul_comm, ← pow_add,
    show k-j+(j+1) = k+1 by have := mem_range.mp hj; omega]

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
