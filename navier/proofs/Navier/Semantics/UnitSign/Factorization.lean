import Navier.Semantics.UnitSign.Certificate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-! T5, factorization completeness over `ℚ[X]`: a nonzero rational polynomial nonnegative on
`[0, 1]` is `X ^ α * (1 - X) ^ β * s ^ 2 * h` with `h` positive on `[0, 1]`.

Induction on the degree. A root at `0` or `1` splits off `X` or `1 - X`. An interior root
`u` has a separable minimal polynomial `f`; a local minimum of `p = f * q` at `u` forces
`p' u = f' u * q u = 0`, so `f` divides `q` and `f ^ 2` splits off. Each cofactor stays
nonnegative off finitely many points, hence on `[0, 1]` by continuity. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

/-- Nonnegativity on `[0, 1]` off a finite set extends to all of `[0, 1]`. -/
theorem nonneg_of_finite_exceptions {g : ℚ[X]} {S : Set ℝ} (hS : S.Finite)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ S → 0 ≤ aeval u g) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u g := by
  have hdense : Dense Sᶜ := hS.countable.dense_compl ℝ
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.Ioo 0 1 ∩ Sᶜ) :=
    hdense.open_subset_closure_inter isOpen_Ioo
  have hclosed : IsClosed {u : ℝ | 0 ≤ aeval u g} :=
    isClosed_le continuous_const g.continuous_aeval
  have hT : closure (Set.Ioo (0 : ℝ) 1 ∩ Sᶜ) ⊆ {u | 0 ≤ aeval u g} := by
    apply closure_minimal _ hclosed
    rintro u ⟨hu, huS⟩
    exact h u (Set.Ioo_subset_Icc_self hu) huS
  intro u hu
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hu
  exact hT (closure_minimal hsub isClosed_closure hu)

/-- At an interior algebraic point `u`, nonnegativity of `minpoly ℚ u * q` on `[0, 1]`
forces `q u = 0`: the minimal polynomial is separable, so it changes sign at `u`. -/
theorem cofactor_root {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hint : IsIntegral ℚ u)
    {q : ℚ[X]} (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval x (minpoly ℚ u * q)) :
    aeval u q = 0 := by
  set F := (minpoly ℚ u * q).map (algebraMap ℚ ℝ)
  have hF (x : ℝ) : F.eval x = aeval x (minpoly ℚ u * q) := by rw [aeval_def, eval_map]
  have hmin : IsLocalMin (fun x => F.eval x) u := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with x hx
    rw [hF, hF, map_mul, minpoly.aeval, zero_mul]
    exact hnn x hx
  have hd := hmin.deriv_eq_zero
  rw [Polynomial.deriv] at hd
  simp only [F, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_map,
    ← aeval_def] at hd
  have e1 : eval u (derivative ((minpoly ℚ u).map (algebraMap ℚ ℝ))) =
      aeval u (derivative (minpoly ℚ u)) := by
    rw [derivative_map, eval_map, aeval_def]
  rw [e1, minpoly.aeval, zero_mul, add_zero] at hd
  have hsep : aeval u (derivative (minpoly ℚ u)) ≠ 0 :=
    ((minpoly.irreducible hint).separable).aeval_derivative_ne_zero (minpoly.aeval ℚ u)
  exact (mul_eq_zero.mp hd).resolve_left hsep

/-- T5, factorization completeness over `ℚ[X]`. -/
theorem factorization_complete (p : ℚ[X]) (hp : p ≠ 0)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p) :
    ∃ (α β : ℕ) (s h : ℚ[X]), p = X ^ α * (1 - X) ^ β * s ^ 2 * h ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u h := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hroot : ∃ u ∈ Set.Icc (0 : ℝ) 1, aeval u p = 0
  swap
  · push Not at hroot
    exact ⟨0, 0, 1, p, by ring, fun u hu => lt_of_le_of_ne (hnn u hu) (hroot u hu).symm⟩
  obtain ⟨u, hu, hpu⟩ := hroot
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · -- a root at `0` splits off `X`
    subst h0
    have hc : p.coeff 0 = 0 := by
      have := coeff_zero_eq_aeval_zero' (A := ℝ) p
      rw [hpu] at this
      exact (map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp this
    obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hc
    have hq : q ≠ 0 := by rintro rfl; simp at hp
    have hdeg : q.natDegree < n := by
      rw [← hn, natDegree_mul X_ne_zero hq, natDegree_X]
      omega
    have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval x q := by
      apply nonneg_of_finite_exceptions (Set.finite_singleton 0)
      intro x hx hx0
      have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have := hnn x hx
      rw [map_mul, aeval_X] at this
      exact nonneg_of_mul_nonneg_right (by linarith) hxpos
    obtain ⟨α, β, s, h, rfl, hh⟩ := ih _ hdeg q hq hqnn rfl
    exact ⟨α + 1, β, s, h, by ring, hh⟩
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · -- a root at `1` splits off `1 - X`
    subst h1
    have hr : p.IsRoot 1 := by
      have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1 : ℚ) p
      rw [map_one, hpu] at this
      exact (map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp this.symm
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hX : (X - C 1 : ℚ[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hq : q ≠ 0 := by rintro rfl; simp at hp
    have hdeg : (-q).natDegree < n := by
      rw [natDegree_neg, ← hn, natDegree_mul hX hq, natDegree_X_sub_C]
      omega
    have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval x (-q) := by
      apply nonneg_of_finite_exceptions (Set.finite_singleton 1)
      intro x hx hx1
      have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have := hnn x hx
      rw [map_mul, map_sub, aeval_X, aeval_C, map_one] at this
      rw [map_neg]
      nlinarith
    obtain ⟨α, β, s, h, hfac, hh⟩ := ih _ hdeg (-q) (neg_ne_zero.mpr hq) hqnn rfl
    refine ⟨α, β + 1, s, h, ?_, hh⟩
    have : q = -(X ^ α * (1 - X) ^ β * s ^ 2 * h) := by rw [← hfac, neg_neg]
    rw [this, map_one]
    ring
  · -- an interior root splits off the square of its minimal polynomial
    have hint : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp ⟨p, hp, hpu⟩
    set f := minpoly ℚ u with hf
    have hf0 : f ≠ 0 := minpoly.ne_zero hint
    have hfdeg : 0 < f.natDegree := minpoly.natDegree_pos hint
    obtain ⟨q, rfl⟩ := minpoly.dvd ℚ u hpu
    have hqu := cofactor_root ⟨h0, h1⟩ hint hnn
    obtain ⟨q', rfl⟩ := minpoly.dvd ℚ u hqu
    have hq' : q' ≠ 0 := by rintro rfl; simp at hp
    have hdeg : q'.natDegree < n := by
      rw [← hn, natDegree_mul hf0 (mul_ne_zero hf0 hq'), natDegree_mul hf0 hq']
      omega
    have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval x q' := by
      apply nonneg_of_finite_exceptions (rootSet_finite f ℝ)
      intro x hx hxS
      have hfx : aeval x f ≠ 0 := fun h => hxS ((mem_rootSet' ).mpr ⟨by
        rwa [Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective], h⟩)
      have := hnn x hx
      rw [map_mul, map_mul, ← mul_assoc] at this
      exact nonneg_of_mul_nonneg_right (by linarith) (mul_self_pos.mpr hfx)
    obtain ⟨α, β, s, h, rfl, hh⟩ := ih _ hdeg q' hq' hqnn rfl
    exact ⟨α, β, f * s, h, by ring, hh⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.nonneg_of_finite_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonneg_of_finite_exceptions

/-- info: 'Navier.Semantics.UnitSign.cofactor_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.cofactor_root

/-- info: 'Navier.Semantics.UnitSign.factorization_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.factorization_complete
