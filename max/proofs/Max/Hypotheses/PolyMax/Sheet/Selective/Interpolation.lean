import Max.Hypotheses.PolyMax.Realization.Modes
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # Avoiding prescribed signed moments of a pole rule

Interpolate at zero with a moving last node. Every nontrivial linear
combination of the remaining basis values avoids any prescribed value
except at finitely many positions of that node.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Selective

open Electrostatics Realization Modes Finset Polynomial Filter

set_option autoImplicit false
noncomputable section

variable {m D : ℕ}

/-- The new label is the free node. -/
def nodes (t : Fin m → ℝ) (u : ℝ) : Option (Fin m) → ℝ := fun i => i.elim u t

theorem nodes_injective {t : Fin m → ℝ} (inj : Function.Injective t) {u : ℝ}
    (fresh : u ∉ Set.range t) : Function.Injective (nodes t u) := by
  rintro (_ | i) (_ | j) eq
  · rfl
  · exact (fresh ⟨j,eq.symm⟩).elim
  · exact (fresh ⟨i,eq⟩).elim
  · exact congrArg some (inj eq)

/-- Lagrange weights for evaluation at zero. -/
def basisAtZero (v : Option (Fin m) → ℝ) (i : Option (Fin m)) :=
  (Lagrange.basis univ v i).eval 0

theorem basis_sum {v : Option (Fin m) → ℝ} (inj : Function.Injective v)
    (P : ℝ[X]) (deg : P.degree < ↑(univ : Finset (Option (Fin m))).card) :
    ∑ i, basisAtZero v i * P.eval (v i) = P.eval 0 := by
  conv_rhs =>
    rw [Lagrange.eq_interpolate inj.injOn deg, Lagrange.interpolate_apply, eval_finsetSum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul, eval_C, mul_comm]; rfl

theorem basis_ne {v : Option (Fin m) → ℝ} (inj : Function.Injective v)
    (nz : ∀ i, v i ≠ 0) (i : Option (Fin m)) : basisAtZero v i ≠ 0 := by
  rw [basisAtZero, Lagrange.basis, eval_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  have ne : v i ≠ v j := inj.ne (mem_erase.mp hj).1.symm
  simp [Lagrange.basisDivisor, sub_ne_zero.mpr ne, nz j]

/-- The exceptional positions are among the roots of the polynomial
interpolating the desired combination at the fixed nodes and its forbidden
value at the origin. -/
theorem eventually_avoid {t : Fin m → ℝ} (inj : Function.Injective t) (nz : ∀ i, t i ≠ 0)
    {v : Fin m → ℝ} (nonzero : ∃ i, v i ≠ 0) (c : ℝ) :
    ∀ᶠ u in cofinite, (∑ i, basisAtZero (nodes t u) (some i) * v i) ≠ c := by
  have h : Function.Injective (nodes t 0) :=
    nodes_injective inj (by rintro ⟨i,e⟩; exact nz i e)
  let P := Lagrange.interpolate univ (nodes t 0) (nodes v c)
  have value (i : Option (Fin m)) : P.eval (nodes t 0 i) = nodes v c i :=
    Lagrange.eval_interpolate_at_node _ h.injOn (mem_univ _)
  have ne : P ≠ 0 := by
    obtain ⟨i,hi⟩ := nonzero
    intro zero
    exact hi ((value (some i)).symm.trans (by rw [zero, eval_zero]))
  filter_upwards [(Set.finite_range t).eventually_cofinite_notMem, eventually_cofinite_ne 0,
    (finite_setOf_isRoot ne).eventually_cofinite_notMem] with u fresh hu good
  have h' := nodes_injective inj fresh
  have bu : basisAtZero (nodes t u) none ≠ 0 := basis_ne h' (by
    rintro (_ | i)
    · exact hu
    · exact nz i) _
  have ha := basis_sum h' P (Lagrange.degree_interpolate_lt (nodes v c) h.injOn)
  have at_zero : P.eval 0 = c := value none
  have at_node (i) : P.eval (nodes t u (some i)) = v i := value (some i)
  rw [Fintype.sum_option, at_zero] at ha
  simp only [at_node] at ha
  intro bad
  rw [bad, add_eq_right] at ha
  exact good ((mul_eq_zero.mp ha).resolve_left bu)

/-- The factor compensates for the stereographic denominator. -/
def poleWeight (D : ℕ) (v : Option (Fin m) → ℝ) (i : Option (Fin m)) :=
  basisAtZero v i * (1 + (v i)^2)^D

private theorem pullback (j : Fin 3) {f : Space → ℝ} (hf : f ∈ SpherePolynomial.affine Space) :
    ∃ A : ℝ[X], A.natDegree ≤ 2 ∧ ∀ u : ℝ,
      A.eval u = (1 + u^2) * f (point 1 j u) := by
  obtain ⟨c,l,h⟩ := SpherePolynomial.mem_affine.mp hf
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  refine ⟨C c * (1 + X^2) + C (l (e 1)) * (1-X^2) + C (l (e j)) * (C 2 * X), ?_, ?_⟩
  · compute_degree!
  intro u
  have lin (i : Fin 3) (a : ℝ) : l (EuclideanSpace.single i a) = a * l (e i) := by
    have eq : EuclideanSpace.single i a = a • e i := by
      ext k
      by_cases ne : k = i <;> simp [e, ne]
    rw [eq, map_smul, smul_eq_mul]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, h,
    point, map_smul, map_add, lin, smul_eq_mul]
  field_simp
  ring

/-- Stereographic interpolation at the common pole. Products of affine
forms cover the changes of coordinates used for both physical clusters. -/
theorem pole_moment {v : Option (Fin m) → ℝ} (inj : Function.Injective v)
    (size : 2*D ≤ m) (j : Fin 3) {f g : Space → ℝ}
    (hf : f ∈ SpherePolynomial.affine Space) (hg : g ∈ SpherePolynomial.affine Space)
    (k : ℕ) (hk : k ≤ D) :
    ∑ i, poleWeight D v i *
      (f (point 1 j (v i))^(D-k) * g (point 1 j (v i))^k) =
      f (EuclideanSpace.single 1 1)^(D-k) * g (EuclideanSpace.single 1 1)^k := by
  obtain ⟨A,da,ea⟩ := pullback j hf
  obtain ⟨B,db,eb⟩ := pullback j hg
  let P := A^(D-k) * B^k
  have degree : P.degree < ↑(univ : Finset (Option (Fin m))).card := by
    have bound : P.natDegree ≤ m := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_pow]
      have a := Nat.mul_le_mul_left (D-k) da
      have b := Nat.mul_le_mul_left k db
      omega
    refine lt_of_le_of_lt degree_le_natDegree ?_
    simp only [card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_lt]
    omega
  have value (u : ℝ) : P.eval u = (1+u^2)^D *
      (f (point 1 j u)^(D-k) * g (point 1 j u)^k) := by
    unfold P
    rw [eval_mul, eval_pow, eval_pow, ea, eb,
      mul_pow, mul_pow]
    conv_rhs => lhs; rw [← Nat.sub_add_cancel hk, pow_add]
    ring
  have sum := basis_sum inj P degree
  simp_rw [value] at sum
  simpa [poleWeight, mul_assoc, show point 1 j 0 = EuclideanSpace.single 1 1 by simp [point]]
    using sum

end
end Max.Hypotheses.PolyMax.Sheet.Selective
