import Max.Hypotheses.PolyMax.Projective.Level.Nodes

/-! # Weights that kill the first powers at distinct nodes

Each coefficient of a polynomial of degree less than the number n of
distinct nodes is a fixed combination of its node values. For the
coefficient of degree n - 1 the combination is given by the nodal weights.
So the nodal weights times the values of a polynomial kill the first k
powers when its degree plus k is less than n. Conversely weights that kill
the first k powers are the nodal weights times the values of a polynomial
of degree less than n - k. Off the nodes, the Cauchy transform of such
weights is that polynomial over the nodal polynomial.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {t : Fin n → ℝ}

/-- Each coefficient of a polynomial of degree less than the number of
distinct nodes from its values at the nodes. -/
theorem coeff_nodes (inj : Function.Injective t) {Q : ℝ[X]} (deg : Q.natDegree < n) (i : ℕ) :
    Q.coeff i = ∑ j, (Lagrange.basis univ t j).coeff i * Q.eval (t j) := by
  have small : Q.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast deg)
  conv_lhs => rw [Lagrange.eq_interpolate inj.injOn small]
  rw [Lagrange.interpolate_apply,finsetSum_coeff]
  exact sum_congr rfl fun j _ => by rw [coeff_C_mul,mul_comm]

/-- The coefficient of degree n - 1 of each Lagrange basis polynomial at n
nodes is its nodal weight. -/
theorem basis_lead (t : Fin n → ℝ) (j : Fin n) :
    (Lagrange.basis univ t j).coeff (n-1) = Lagrange.nodalWeight univ t j := by
  have size : (Lagrange.nodal (univ.erase j) t).natDegree = n-1 := by
    rw [Lagrange.natDegree_nodal,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  have lead := (Lagrange.nodal_monic (s := univ.erase j) (v := t)).coeff_natDegree
  rw [size] at lead
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
    ← Lagrange.nodal_erase_eq_nodal_div (mem_univ j),coeff_C_mul,lead,mul_one]

/-- The nodal weights times the values of a polynomial kill the first k
powers when its degree plus k is less than the number of distinct nodes. -/
theorem nodal_rows (inj : Function.Injective t) {p : ℝ[X]} (deg : p.natDegree + k < n) :
    ∀ m < k, ∑ j, Lagrange.nodalWeight univ t j * p.eval (t j) * t j ^ m = 0 := by
  intro m hm
  have small : (X^m * p).natDegree < n-1 :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
  have lead := coeff_nodes inj (small.trans_le (Nat.sub_le n 1)) (n-1)
  rw [coeff_eq_zero_of_natDegree_lt small] at lead
  refine (sum_congr rfl fun j _ => ?_).trans lead.symm
  rw [basis_lead,eval_mul,eval_pow,eval_X]
  ring

/-- Weights that kill the first k powers at n distinct nodes, with k less
than n, are the nodal weights times the values of a polynomial whose degree
plus k is less than n. -/
theorem weights_natDegree (inj : Function.Injective t) (lt : k < n) {w : Fin n → ℝ}
    (rows : ∀ m < k, ∑ j, w j * t j ^ m = 0) :
    ∃ p : ℝ[X], p.natDegree + k < n ∧
      ∀ j, w j = Lagrange.nodalWeight univ t j * p.eval (t j) := by
  obtain ⟨S,-,card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n-k) (by simp)
  let p := Lagrange.interpolate S t fun j => w j / Lagrange.nodalWeight univ t j
  have small : p.natDegree ≤ S.card-1 :=
    natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ inj.injOn)
  have deg : p.natDegree + k < n := by omega
  have fit (j : Fin n) (hj : j ∈ S) : w j = Lagrange.nodalWeight univ t j * p.eval (t j) := by
    rw [Lagrange.eval_interpolate_at_node _ inj.injOn hj,
      mul_div_cancel₀ _ (Lagrange.nodalWeight_ne_zero inj.injOn (mem_univ j))]
  have zero : (fun j => w j - Lagrange.nodalWeight univ t j * p.eval (t j)) = 0 := by
    refine vanish (d := k) inj (fun m hm => ?_) (S := Sᶜ) ?_ fun j hj => ?_
    · simp only [sub_mul,sum_sub_distrib]
      rw [rows m hm,nodal_rows inj deg m hm,sub_zero]
    · rw [card_compl,Fintype.card_fin,card]
      omega
    · exact sub_eq_zero.mpr (fit j (by simpa using hj))
  exact ⟨p,deg,fun j => sub_eq_zero.mp (congrFun zero j)⟩

/-- Weights that kill the first k powers at n distinct nodes are the nodal
weights times the values of a polynomial of degree less than n - k. For k
at least n the polynomial is zero. -/
theorem weights_poly (inj : Function.Injective t) {w : Fin n → ℝ}
    (rows : ∀ m < k, ∑ j, w j * t j ^ m = 0) :
    ∃ p : ℝ[X], p.degree < ((n-k : ℕ) : WithBot ℕ) ∧
      ∀ j, w j = Lagrange.nodalWeight univ t j * p.eval (t j) := by
  rcases lt_or_ge k n with lt | ge
  · obtain ⟨p,deg,val⟩ := weights_natDegree inj lt rows
    refine ⟨p,lt_of_le_of_lt degree_le_natDegree ?_,val⟩
    exact_mod_cast (by omega : p.natDegree < n-k)
  · have zero := vanish inj rows (S := univ) (by rw [card_univ,Fintype.card_fin]; exact ge)
      fun j hj => absurd (mem_univ j) hj
    exact ⟨0,by simp,fun j => by simp [zero]⟩

/-- Off the nodes, the Cauchy transform of the nodal weights times the values
of a polynomial of degree less than the number of distinct nodes is that
polynomial over the nodal polynomial. -/
theorem cauchy_nodes (inj : Function.Injective t) {p : ℝ[X]} (deg : p.natDegree < n) {u : ℝ}
    (off : ∀ j, u ≠ t j) :
    ∑ j, Lagrange.nodalWeight univ t j * p.eval (t j) / (u - t j) =
      p.eval u / (Lagrange.nodal univ t).eval u := by
  have small : p.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast deg)
  have ne : (Lagrange.nodal univ t).eval u ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j _ => off j
  rw [eq_div_iff ne]
  conv_rhs => rw [Lagrange.eq_interpolate inj.injOn small,
    Lagrange.eval_interpolate_not_at_node _ fun j _ => off j]
  rw [mul_comm]
  exact congrArg _ (sum_congr rfl fun j _ => by
    rw [div_eq_mul_inv]
    ring)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
