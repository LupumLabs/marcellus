import Max.Hypotheses.PolyMax.Parabola.Count
import Max.Hypotheses.PolyMax.Projective.Level.Dual

/-! # Dual polynomials for charges on the parabola

For a physical quartic Q at n ≥ 4 distinct parameters the weights
c j / Q(t j)^(3/2) kill 1, t and t², so they are the nodal weights times
the values of a polynomial whose degree plus four is at most n.
`physical_iff` is the converse as well, for quartics that are monic
without cubic term, positive on ℝ and of positive height. Off the nodes
this polynomial is the Cauchy transform of the weights times the nodal
polynomial, by `Level.cauchy_nodes`.

With at least five nonzero charges the polynomial determines the values of
Q at the nodes and hence Q. So there are at most as many physical quartics
as polynomials in `dual`, and at most twice as many equilibria off the
plane of the parabola. Membership in `dual` is necessary for a physical
quartic. It is not claimed to be sufficient. With six charges the
polynomial has degree at most two, and the conditions on the coefficients
read off the node values are three equations.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {n : ℕ} {t c : Fin n → ℝ} {Q : ℝ[X]}

/-- At more than three distinct parameters a quartic is physical exactly when
it is monic of degree four without cubic term, positive on ℝ and of positive
height, and its weights are the nodal weights times the values of a
polynomial whose degree plus three is less than the number of charges. -/
theorem physical_iff (inj : Function.Injective t) (lt : 3 < n) :
    Q ∈ physical t c ↔ Q.Monic ∧ Q.natDegree = 4 ∧ (∀ x, 0 < Q.eval x) ∧ Q.coeff 3 = 0 ∧
      0 < heightSq Q ∧ ∃ p : ℝ[X], p.natDegree + 3 < n ∧
        ∀ j, c j / Q.eval (t j) ^ (3/2 : ℝ) = Lagrange.nodalWeight univ t j * p.eval (t j) := by
  constructor
  · rintro ⟨⟨monic,size,pos,rows⟩,cubic,height⟩
    have kill (m : ℕ) (hm : m < 3) : ∑ j, c j / Q.eval (t j) ^ (3/2 : ℝ) * t j ^ m = 0 :=
      (sum_congr rfl fun j _ => by ring).trans (rows m hm)
    exact ⟨monic,size,pos,cubic,height,Level.weights_natDegree inj lt kill⟩
  · rintro ⟨monic,size,pos,cubic,height,p,deg,val⟩
    refine ⟨⟨monic,size,pos,fun m hm => ?_⟩,cubic,height⟩
    rw [← Level.nodal_rows inj deg m hm]
    exact sum_congr rfl fun j _ => by
      rw [← val j]
      ring

/-- The node value forced by a dual polynomial. -/
def dualValue (t c : Fin n → ℝ) (p : ℝ[X]) (j : Fin n) : ℝ :=
  (c j / (Lagrange.nodalWeight univ t j * p.eval (t j))) ^ (2/3 : ℝ)

/-- Polynomials whose degree plus four is at most n, for which each charge
divided by the product of the nodal weight and the value of the polynomial
at the node is positive, and for which the coefficients of degree three to
n - 1 computed from the forced node values are those of a monic quartic
without cubic term. For at least five nonzero charges at distinct
parameters these conditions are necessary for a physical quartic. They do
not include positivity away from the nodes or positive height. -/
def dual (t c : Fin n → ℝ) : Set ℝ[X] :=
  {p | p.natDegree + 4 ≤ n ∧
    (∀ j, 0 < c j / (Lagrange.nodalWeight univ t j * p.eval (t j))) ∧
    ∀ i, 3 ≤ i → i < n →
      ∑ j, (Lagrange.basis univ t j).coeff i * dualValue t c p j = if i = 4 then 1 else 0}

/-- A physical quartic of at least five nonzero charges at distinct
parameters has a dual polynomial. Its weights are the nodal weights times
the values of that polynomial, which forces its node values. -/
theorem physical_dual (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (five : 5 ≤ n)
    (h : Q ∈ physical t c) :
    ∃ p ∈ dual t c, (∀ j, c j / Q.eval (t j) ^ (3/2 : ℝ) =
      Lagrange.nodalWeight univ t j * p.eval (t j)) ∧
      ∀ j, Q.eval (t j) = dualValue t c p j := by
  obtain ⟨⟨monic,size,pos,rows⟩,cubic,-⟩ := h
  have four : Q.natDegree = 4 := size
  have top := monic.coeff_natDegree
  rw [four] at top
  have upper (i : ℕ) (lo : 3 ≤ i) : Q.coeff i = if i = 4 then 1 else 0 := by
    obtain rfl | rfl | gt : i = 3 ∨ i = 4 ∨ 4 < i := by omega
    · rw [cubic,if_neg (by decide)]
    · rw [top,if_pos rfl]
    · rw [coeff_eq_zero_of_natDegree_lt (four.trans_lt gt),if_neg gt.ne']
  have kill (m : ℕ) (hm : m < 3) : ∑ j, c j / Q.eval (t j) ^ (3/2 : ℝ) * t j ^ m = 0 :=
    (sum_congr rfl fun j _ => by ring).trans (rows m hm)
  obtain ⟨p,deg,val⟩ := Level.weights_natDegree inj (by omega) kill
  have ratio (j : Fin n) : c j / (Lagrange.nodalWeight univ t j * p.eval (t j)) =
      Q.eval (t j) ^ (3/2 : ℝ) := by
    rw [← val j,div_div_cancel₀ (nz j)]
  have value (j : Fin n) : Q.eval (t j) = dualValue t c p j := by
    rw [dualValue,ratio j,← Real.rpow_mul (pos (t j)).le]
    norm_num
  refine ⟨p,⟨by omega,fun j => ?_,fun i lo _ => ?_⟩,val,value⟩
  · rw [ratio j]
    exact Real.rpow_pos_of_pos (pos (t j)) _
  · rw [← upper i lo,Level.coeff_nodes inj (four.trans_lt five) i]
    exact sum_congr rfl fun j _ => by rw [value j]

/-- At least five nonzero charges at distinct parameters have at most as
many physical quartics as dual polynomials. -/
theorem dual_count (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (five : 5 ≤ n) :
    (physical t c).encard ≤ (dual t c).encard := by
  have pick (Q : ℝ[X]) (h : Q ∈ physical t c) :
      ∃ p, p ∈ dual t c ∧ ∀ j, Q.eval (t j) = dualValue t c p j := by
    obtain ⟨p,hp,-,val⟩ := physical_dual inj nz five h
    exact ⟨p,hp,val⟩
  choose! f mem val using pick
  refine Set.encard_le_encard_of_injOn mem fun Q hQ R hR eq => ?_
  refine Level.eq_of_proportional (κ := 1) inj hQ.1.1 hR.1.1 (hQ.1.2.1.trans hR.1.2.1.symm)
    (hR.1.2.1.trans_lt five) fun j => ?_
  rw [one_mul,val Q hQ j,val R hR j,eq]

/-- They have at most twice as many equilibria off the plane of the
parabola as dual polynomials. -/
theorem outside_dual (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (five : 5 ≤ n) :
    (outside t c).encard ≤ 2 * (dual t c).encard := by
  rw [outside_count]
  exact mul_le_mul_right (dual_count inj nz five) 2

end
end Max.Hypotheses.PolyMax.Parabola
