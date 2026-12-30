import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShear
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # A real affine section with full degree and nonzero resultant

For a fixed good direction, every offset away from the zero locus of
one nonzero real bivariate polynomial gives a separable section. The
leading coefficient is retained, so the corresponding projective line
has no extra root at infinity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSlice

open MvPolynomial BranchFormGaussian BranchFormShear BranchFormFraction

set_option autoImplicit false
noncomputable section

variable {P : Form} {d : ℕ} {a b : Two}

def vertical (P : Form) (a : Two) := finSuccEquiv ℝ 2 (move a P)

def sectionPoly (P : Form) (a b : Two) := (vertical P a).map (eval b)

theorem eval_section (P : Form) (a b : Two) (t : ℝ) :
    (sectionPoly P a b).eval t = eval (Fin.cons t (b + t • a)) P := by
  rw [sectionPoly,vertical,← eval_eq_eval_mv_eval',plot]

theorem pure (a : Two) (h : P.IsHomogeneous d) :
    sectionPoly P a 0 = Polynomial.C (eval (Fin.cons 1 a) P) * Polynomial.X^d := by
  refine Polynomial.funext fun t => ?_
  have line : Fin.cons t ((0:Two) + t • a) = t • (Fin.cons 1 a : Three) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [eval_section,line,scale h,Polynomial.eval_C_mul,Polynomial.eval_X_pow,mul_comm]

theorem degree (h : P.IsHomogeneous d) (good : eval (Fin.cons 1 a) P ≠ 0) :
    (vertical P a).natDegree = d := by
  apply le_antisymm
  · rw [vertical,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (homogeneous a h).totalDegree_le
  have raw : (sectionPoly P a 0).natDegree ≤ (vertical P a).natDegree :=
    Polynomial.natDegree_map_le
  rwa [pure a h,Polynomial.natDegree_C_mul_X_pow _ _ good] at raw

theorem free (a : Two) (h : Squarefree P) : Squarefree (vertical P a) := by
  intro R div
  have v := map_dvd (finSuccEquiv ℝ 2).symm div
  rw [vertical,AlgEquiv.symm_apply_apply,map_mul] at v
  have unit := (squarefree a h _ v).map (finSuccEquiv ℝ 2)
  rwa [AlgEquiv.apply_symm_apply] at unit

def test (P : Form) (a : Two) : Poly (Fin 2) :=
  X 0 * (vertical P a).leadingCoeff * disc (vertical P a)

theorem valid (a : Two) (h : Squarefree P) : test P a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero _) (Polynomial.leadingCoeff_ne_zero.mpr
    (free a h).ne_zero)) (nonzero (free a h))

theorem qualify (hom : P.IsHomogeneous d) (good : eval (Fin.cons 1 a) P ≠ 0)
    (ok : eval b (test P a) ≠ 0) :
    b 0 ≠ 0 ∧ (sectionPoly P a b).natDegree = d ∧ (sectionPoly P a b).Separable := by
  rw [test,map_mul,map_mul,eval_X] at ok
  obtain ⟨⟨first,k⟩,sep⟩ := (mul_ne_zero_iff.mp ok).imp_left mul_ne_zero_iff.mp
  have equal : (sectionPoly P a b).natDegree = (vertical P a).natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (.inl k)
  refine ⟨first,equal.trans (degree hom good),?_⟩
  have nz : sectionPoly P a b ≠ 0 := by
    intro z
    have c := Polynomial.coeff_map (p := vertical P a) (eval b) (vertical P a).natDegree
    rw [← sectionPoly,z,Polynomial.coeff_zero,Polynomial.coeff_natDegree] at c
    exact k c.symm
  by_contra bad
  have vanish := Polynomial.resultant_eq_zero_iff.mpr
    (show (sectionPoly P a b ≠ 0 ∨ Polynomial.derivative (sectionPoly P a b) ≠ 0) ∧
       ¬ IsCoprime (sectionPoly P a b) (Polynomial.derivative (sectionPoly P a b))
      from ⟨.inl nz,bad⟩)
  rw [Polynomial.natDegree_derivative,equal,sectionPoly,Polynomial.derivative_map,
    ← Polynomial.natDegree_derivative,Polynomial.resultant_map_map] at vanish
  exact sep vanish

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSlice
