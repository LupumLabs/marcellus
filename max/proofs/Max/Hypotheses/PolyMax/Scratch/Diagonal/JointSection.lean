import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoprime
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Coordinate sections through a point off an algebraic hypersurface

A nonzero polynomial has a witness of nonvanishing off each coordinate
plane. Cutting through such a witness prevents a common factor.
This lets the slicing plane depend on the actual equation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSection

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointTraces

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

def sheet (P : Poly) := {x : Space | eval (vec.symm x) P = 0}

def sectionEq (j : Fin 3) (r : ℝ) : Poly := X j - C r

theorem read (x : Space) (j : Fin 3) (r : ℝ) :
    eval (vec.symm x) (sectionEq j r) = x j - r := by
  rw [sectionEq,map_sub,eval_X,eval_C]
  rfl

theorem linear (j : Fin 3) (r : ℝ) : (sectionEq j r).totalDegree = 1 := by
  apply le_antisymm ((totalDegree_sub_C_le ..).trans_eq (totalDegree_X _))
  have le := totalDegree_add (sectionEq j r) (C r)
  rw [show sectionEq j r + C r = X j by simp [sectionEq],totalDegree_X,totalDegree_C,
    max_eq_left (Nat.zero_le _)] at le
  exact le

theorem prime (j : Fin 3) (r : ℝ) : Irreducible (sectionEq j r) := by
  apply irreducible_of_totalDegree_eq_one (linear ..)
  intro c h
  have eq := h (Finsupp.single j 1)
  have nz : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h
    simpa using DFunLike.congr_fun h j
  rw [sectionEq,coeff_sub,coeff_X_same,coeff_C,if_neg nz,sub_zero] at eq
  exact isUnit_of_dvd_one eq

theorem nonzero (hp : P ≠ 0) : ∃ x : Space, x ∉ sheet P := by
  by_contra! h
  apply hp
  refine MvPolynomial.funext fun x => ?_
  have z : eval (vec.symm (vec x)) P = 0 := h (vec x)
  rwa [vec.symm_apply_apply,← (eval x).map_zero] at z

theorem choose (hp : P ≠ 0) (a : Space) (j : Fin 3) :
    ∃ z : Space, z ∉ sheet P ∧ z j ≠ a j := by
  obtain ⟨z,h⟩ := nonzero (mul_ne_zero hp (prime j (a j)).ne_zero)
  change eval (vec.symm z) (P * sectionEq j (a j)) ≠ 0 at h
  rw [map_mul,read] at h
  exact ⟨z,left_ne_zero_of_mul h,sub_ne_zero.mp (right_ne_zero_of_mul h)⟩

theorem slice (hp : P ≠ 0) {z : Space} (hz : z ∉ sheet P) (j : Fin 3) :
    Covered {x ∈ sheet P | x j = z j} := by
  have live := prime j (z j)
  have cop : IsRelPrime (sectionEq j (z j)) P := by
    apply live.isRelPrime_iff_not_dvd.mpr
    rintro ⟨W,rfl⟩
    apply hz
    change eval (vec.symm z) _ = 0
    rw [map_mul,read,sub_self,zero_mul]
  apply (JointCoprime.traces hp live.ne_zero cop.symm).sub
  exact fun x h => ⟨h.1,by rw [read,h.2,sub_self]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSection
