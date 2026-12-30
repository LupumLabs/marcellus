import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbe

/-! # Transversality of polynomial levels on the legal sheet

Surjectivity of the measured derivative forces the cleared equations
to cut a smooth curve. No bound on a reciprocal or on the angle between
the two gradients is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeRank

open Electrostatics RaySurface Resolution Resolution.HeightApolloniusJet
open Resolution.HeightApolloniusCross JointPolynomial MvPolynomial Set Filter Topology
open JointProbe

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {d n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane}

abbrev Pair := JointProbe.Quotient × JointProbe.Quotient

def probe (R : Pair) (x : Space) : Plane := (ratio R.1 x,ratio R.2 x)

def Legal (R : Pair) (x : Space) := read R.1.den x ≠ 0 ∧ read R.2.den x ≠ 0

def Budget (R : Pair) (d : ℕ) := Low R.1 d ∧ Low R.2 d

variable {R : Pair}

theorem legal_open (R : Pair) : IsOpen {x | Legal R x} :=
  (isOpen_ne_fun (JointProbe.continuous R.1.den) continuous_const).inter
    (isOpen_ne_fun (JointProbe.continuous R.2.den) continuous_const)

theorem diff (h : Legal R x) : ContDiffAt ℝ 1 (probe R) x :=
  (good h.1).prodMk (good h.2)

theorem levels (h : Legal R x) (a : Plane) :
    x ∈ locus (level R.1 a.1) (level R.2 a.2) ↔ probe R x = a := by
  rw [Prod.ext_iff]
  exact (equation h.1 _).and (equation h.2 _)

theorem minors (bad : ¬ Transverse P Q (vec.symm x)) (i j : Fin 3) :
    read (pderiv i P) x * read (pderiv j Q) x =
      read (pderiv j P) x * read (pderiv i Q) x := by
  have vanish (r) : eval (vec.symm x) (normal P Q r) = 0 := not_not.mp fun h => bad ⟨r,h⟩
  have h0 : eval (vec.symm x) (minor P Q 1 2) = 0 := vanish 0
  have h1 : eval (vec.symm x) (minor P Q 2 0) = 0 := vanish 1
  have h2 : eval (vec.symm x) (minor P Q 0 1) = 0 := vanish 2
  simp only [minor,map_sub,map_mul,sub_eq_zero] at h0 h1 h2
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h0 | exact h1 | exact h2 |
      exact h0.symm | exact h1.symm | exact h2.symm

theorem collapse (bad : ¬ Transverse P Q (vec.symm x)) (v w : Space) :
    fderiv ℝ (read P) x v * fderiv ℝ (read Q) x w =
      fderiv ℝ (read Q) x v * fderiv ℝ (read P) x w := by
  simp only [differential,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination (v j * w i) * minors bad j i

theorem transverse (h : Legal R x) (onto : Function.Surjective (fderiv ℝ (probe R) x)) :
    Transverse (level R.1 (probe R x).1) (level R.2 (probe R x).2) (vec.symm x) := by
  obtain ⟨v,hv⟩ := onto (1,0)
  obtain ⟨w,hw⟩ := onto (0,1)
  have d := ((good h.1).differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((good h.2).differentiableAt one_ne_zero).hasFDerivAt
  rw [show fderiv ℝ (probe R) x = _ from d.fderiv] at hv hw
  have v1 : fderiv ℝ (ratio R.1) x v = 1 := congrArg Prod.fst hv
  have v2 : fderiv ℝ (ratio R.2) x v = 0 := congrArg Prod.snd hv
  have w1 : fderiv ℝ (ratio R.1) x w = 0 := congrArg Prod.fst hw
  have w2 : fderiv ℝ (ratio R.2) x w = 1 := congrArg Prod.snd hw
  by_contra bad
  have same := collapse bad v w
  simp only [probe,derivative h.1,derivative h.2,v1,v2,w1,w2,mul_zero,mul_one] at same
  exact mul_ne_zero h.1 h.2 same

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbeRank
