import Max.Hypotheses.PolyMax.Height.Peak.Lower
import Max.Hypotheses.PolyMax.Height.Dependence
import Max.Hypotheses.PolyMax.Height.Derivative
import Max.Hypotheses.PolyMax.Height.Sampling

/-! # Effective separation of a nonzero extremum

Eliminate the coordinates from the polynomial and its partial
derivatives. The maximum on a union of components of the complement
can be singular, so use perturbed extrema before extracting the row.
-/

namespace Max.Hypotheses.PolyMax.Height.Peak

open MvPolynomial Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι]

variable {P : Poly ι} {d b : ℕ} {U : (ι → ℝ) → Prop}

/-- The value coordinate and all first partial derivatives. -/
def family (P : Poly ι) (i : Option ι) : Poly ι :=
  i.elim P (fun j => pderiv j P)

/-- A coefficient budget for an integer relation among the value and gradient. -/
def Relation (P : Poly ι) (k : ℕ) : Prop :=
  ∃ Q : Poly (Option ι), Q ≠ 0 ∧ weight Q ≤ 2^k ∧
    ∀ x, value Q (fun j => value (family P j) x) = 0

omit [Fintype ι] in
theorem family_degree (deg : P.totalDegree ≤ d) (i : Option ι) :
    (family P i).totalDegree ≤ d := by
  cases i with
  | none => exact deg
  | some j => exact (totalDegree_pderiv_le P j).trans deg

omit [Fintype ι] in
theorem family_weight (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b) (i : Option ι) :
    weight (family P i) ≤ 2^(b+d) := by
  cases i with
  | none => exact size.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  | some j =>
    rw [Nat.add_comm,pow_add]
    exact (weight_pderiv_le P j).trans
      (Nat.mul_le_mul (deg.trans (Nat.lt_two_pow_self.le)) size)

/-- A nonzero integer relation between a polynomial and all of its partial derivatives. -/
theorem relation (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b) :
    ∃ Q : Poly (Option ι), Q ≠ 0 ∧
      weight Q ≤ 2^((b+d+8) * radius (Fintype.card ι+1) d ^ 2) ∧
      ∀ x, value Q (fun j => value (family P j) x) = 0 := by
  obtain ⟨Q,nz,_,bound,h⟩ := dependence _ (by simp)
    (family_degree deg) (family_weight deg size)
  exact ⟨Q,nz,by simpa using bound,h⟩

/-- Apply any relation budget to an extremum on a union of components. -/
theorem separated_of_relation {k : ℕ} (rel : Relation P k)
    (boundary : ∀ z, ‖z‖ = 1 → value P z = 0)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x₀} (inside : ‖x₀‖ ≤ 1) (live : value P x₀ ≠ 0) (good : U x₀) :
    ∃ x, ‖x‖ < 1 ∧ U x ∧
      1 ≤ (2:ℝ)^k * |value P x| := by
  classical
  obtain ⟨x,hx,ne,ok,_,crit⟩ :=
    Sampling.maximum (differentiable_value P) boundary stable inside live good
  obtain ⟨Q,nz,bound,zero⟩ := rel
  refine ⟨x,hx,ok,(lower nz ne ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (abs_nonneg _))⟩
  intro a
  obtain ⟨y,lim,grad⟩ := Sampling.critical_limit (crit (-a))
  refine ⟨_,lim,?_⟩
  filter_upwards [grad] with t ht
  refine Eq.trans ?_ (zero (y t))
  apply congrArg (value Q)
  funext j
  cases j with
  | none => rfl
  | some i =>
    change t * a i = value (pderiv i P) (y t)
    rw [← fderiv_value_single,ht.2.2.2]
    simp

theorem separated (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (boundary : ∀ z, ‖z‖ = 1 → value P z = 0)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x₀} (inside : ‖x₀‖ ≤ 1) (live : value P x₀ ≠ 0) (good : U x₀) :
    ∃ x, ‖x‖ < 1 ∧ U x ∧
      1 ≤ (2:ℝ)^((b+d+8) * radius (Fintype.card ι+1) d ^ 2) * |value P x| :=
  separated_of_relation (relation deg size) boundary stable inside live good

end
end Max.Hypotheses.PolyMax.Height.Peak
