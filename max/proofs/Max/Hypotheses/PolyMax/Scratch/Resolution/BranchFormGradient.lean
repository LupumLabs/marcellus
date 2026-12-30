import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormPair

/-! # The physical directions in a binary section

The slope and offset vectors give the two columns of a real chart.
Differentiating in those directions recovers exactly the two
polynomials used in the Sylvester test. The identities at the ends
of the projective line are included by homogeneous evaluation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGradient

open MvPolynomial Finset BranchFormShear BranchFormSlice BranchFormPair

set_option autoImplicit false
noncomputable section

variable {P : Form} {k : ℕ}

def left (a : Two) : Three := Fin.cons 1 a
def right (b : Two) : Three := Fin.cons 0 b

def place (a b : Two) (y z : ℝ) : Three := y • left a + z • right b

def restrict (a b : Two) : Form →+* Polynomial ℝ :=
  (Polynomial.mapRingHom (eval b)).comp
    ((finSuccEquiv ℝ 2).toRingHom.comp (move a).toRingHom)

theorem variable_image (a b : Two) (i : Fin 3) :
    restrict a b (X i) = Polynomial.C (left a i) * Polynomial.X +
      Polynomial.C (right b i) := by
  refine Polynomial.funext fun t => ?_
  rw [show restrict a b (X i) = sectionPoly (X i) a b from rfl,eval_section,eval_X]
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [left,right]
  ring

def ray (e : Three) (P : Form) : Form := ∑ i, C (e i) * pderiv i P

theorem project (a b e) (P : Form) : restrict a b (ray e P) =
    ∑ i, Polynomial.C (e i) * restrict a b (pderiv i P) := by
  have image (c : ℝ) : restrict a b (C c) = Polynomial.C c := by
    refine Polynomial.funext fun t => ?_
    rw [show restrict a b (C c) = sectionPoly (C c) a b from rfl,eval_section,eval_C,
      Polynomial.eval_C]
  simp only [ray,map_sum,map_mul,image]

theorem along (P : Form) (a b : Two) :
    Polynomial.derivative (restrict a b P) = restrict a b (ray (left a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have eq : restrict a b (C c) = Polynomial.C c := by
      refine Polynomial.funext fun t => ?_
      rw [show restrict a b (C c) = sectionPoly (C c) a b from rfl,eval_section,eval_C,
        Polynomial.eval_C]
    simp [eq,ray]
  | add P Q h k =>
    rw [map_add,map_add,h,k,project,project,project]
    simp [mul_add,sum_add_distrib]
  | mul_X P i h =>
    rw [map_mul,Polynomial.derivative_mul,h,project,project]
    simp only [pderiv_mul,pderiv_X,Pi.single_apply,map_add,map_mul,mul_add,
      sum_add_distrib,sum_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_assoc ..
    simp [apply_ite,variable_image]
    ring

theorem across (hom : P.IsHomogeneous (k+1)) (a b : Two) :
    radial k (restrict a b P) = restrict a b (ray (right b) P) := by
  have euler := congrArg (restrict a b) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,variable_image,nsmul_eq_mul,map_natCast] at euler
  rw [radial,along,project,project,show Polynomial.C ((k:ℝ)+1) =
    (↑(k+1:ℕ) : Polynomial ℝ) by simp,← euler,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem ray_homogeneous (hom : P.IsHomogeneous (k+1)) (e : Three) :
    (ray e P).IsHomogeneous k := by
  apply MvPolynomial.IsHomogeneous.sum
  exact fun i _ => hom.pderiv.C_mul _

/-- Evaluation of the binary form of prescribed degree k, including z = 0. -/
def binary (k : ℕ) (p : Polynomial ℝ) (y z : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), p.coeff j * y^j * z^(k-j)

private theorem scale_two {Q : MvPolynomial (Fin 2) ℝ} (h : Q.IsHomogeneous k)
    (x : Two) (t : ℝ) : eval (t • x) Q = t^k * eval x Q := by
  rw [eval_eq',eval_eq',mul_sum]
  apply sum_congr rfl
  intro s hs
  have deg : ∑ i, s i = k := by
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hs)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,deg]
  ring

theorem recover (hom : P.IsHomogeneous k) (a b : Two) (y z : ℝ) :
    binary k (restrict a b P) y z = eval (place a b y z) P := by
  have bound : (sectionPoly P a (z • b)).natDegree ≤ k := by
    refine Polynomial.natDegree_map_le.trans ?_
    rw [vertical,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (homogeneous a hom).totalDegree_le
  have pos : place a b y z = Fin.cons y (z • b + y • a) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [place,left,right,add_comm]
  rw [pos,← eval_section,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le bound)]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have ph := (homogeneous a hom).finSuccEquiv_coeff_isHomogeneous j
    (k-j) (Nat.add_sub_of_le hj')
  change (sectionPoly P a b).coeff j * y^j * z^(k-j) = _
  rw [sectionPoly,sectionPoly,Polynomial.coeff_map,Polynomial.coeff_map,
    vertical,scale_two ph]
  ring

theorem pair (hom : P.IsHomogeneous (k+1)) (a b : Two) (y z : ℝ) :
    binary k (Polynomial.derivative (sectionPoly P a b)) y z =
      eval (place a b y z) (ray (left a) P) ∧
    binary k (radial k (sectionPoly P a b)) y z =
      eval (place a b y z) (ray (right b) P) := by
  rw [show sectionPoly P a b = restrict a b P from rfl,along,across hom,
    recover (ray_homogeneous hom _),recover (ray_homogeneous hom _)]
  trivial

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGradient
