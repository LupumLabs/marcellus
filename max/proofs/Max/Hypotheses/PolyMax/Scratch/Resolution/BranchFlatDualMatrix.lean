import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatIdeal
import Mathlib.Data.Matrix.Basic

/-! # The fifteen by eighteen coefficient matrix

Rows index ternary monomials of degree four. Columns multiply one
of three quadratic forms by one of the six monomials of degree two.
The quadratic coefficients are given by an ordered three-index array
so a symmetric off-diagonal entry occurs twice in the polynomial.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMatrix

open BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

abbrev Axis := Fin 3
abbrev Tensor := Axis → Axis → Axis → ℝ

private def triangle (m : ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1))).filter fun a => a.1+a.2 ≤ m

private def triple (m : ℕ) (a : ℕ × ℕ) : Index := ![a.1,a.2,m-(a.1+a.2)]

/-- All exponent vectors of homogeneous degree m. -/
def degrees (m : ℕ) : Finset Index := (triangle m).image (triple m)

abbrev Row := ↥(degrees 4)
abbrev Pair := ↥(degrees 2)
abbrev Column := Axis × Pair

theorem member {m : ℕ} {b : Index} : b ∈ degrees m ↔ ∑ j, b j = m := by
  rw [degrees,mem_image,Fin.sum_univ_three]
  constructor
  · rintro ⟨⟨s,t⟩,h,rfl⟩
    have le : s+t ≤ m := (mem_filter.mp h).2
    change s+t+(m-(s+t)) = m
    omega
  intro h
  refine ⟨(b 0,b 1),?_,?_⟩
  · simp only [triangle,mem_filter,mem_product,mem_range]
    omega
  ext j
  fin_cases j
  · rfl
  · rfl
  change m-(b 0+b 1) = b 2
  omega

private theorem size (m : ℕ) : (degrees m).card = (triangle m).card := by
  refine card_image_of_injective _ ?_
  intro a b h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem rows : Fintype.card Row = 15 := by
  rw [Fintype.card_coe,size]
  decide +kernel

theorem columns : Fintype.card Column = 18 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,size]
  decide +kernel

def purePower (j : Axis) : Row :=
  ⟨Pi.single j 4,member.mpr (by simp)⟩

def combine (b : Pair) (k l : Axis) : Row :=
  ⟨b.val + Pi.single k 1 + Pi.single l 1,member.mpr (by
    simp only [Pi.add_apply,sum_add_distrib,member.mp b.property]
    simp)⟩

/-- Ordered coefficient array of a vector quadratic. -/
def Represents (Q : Space → Space) (T : Tensor) : Prop :=
  ∀ (z : Space) (a : Axis), Q z a = ∑ k, ∑ l, T a k l * z k * z l

/-- The matrix of multiplication by the three quadratics on the degree-two space. -/
def table (T : Tensor) : Matrix Row Column ℝ :=
  Matrix.of fun r c => ∑ k, ∑ l, if combine c.2 k l = r then T c.1 k l else 0

theorem pair (T : Tensor) (u : Row → ℝ) (c : Column) :
    (table T).transpose.mulVec u c = ∑ k, ∑ l, T c.1 k l * u (combine c.2 k l) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,table,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp

theorem monomial (b : Pair) (k l : Axis) (z : Space) :
    mon (combine b k l).val z = mon b.val z * z k * z l := by
  simp only [combine,mon_add,mon_single,pow_one]

/-- A normalized real left test of the coefficient matrix. -/
structure Nearly (T : Tensor) (W : ℕ) (u : Row → ℝ) : Prop where
  bounded : ∀ r, |u r| ≤ 1
  attained : ∃ r, |u r| = 1
  small : ∀ c, (2:ℝ)^W * |(table T).transpose.mulVec u c| < 1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMatrix
