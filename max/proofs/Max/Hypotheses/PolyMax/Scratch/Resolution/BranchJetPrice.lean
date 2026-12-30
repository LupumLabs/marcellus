import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure

/-! # A transverse conditioning test at a single order

Multiplying the two section polynomials by the same positive number
divides both Bézout prices by that number. The product with the measured
amplitude is thus independent of the radius used for the test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrice

open Polynomial Finset BranchFormShear BranchFormSlice BranchFormPair
open BranchJetFrame BranchJetResultant BranchJetMeasure BranchJetPrimitive

set_option autoImplicit false
noncomputable section

variable {k j n : ℕ} {P Q : Polynomial ℝ} {s B r : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {F : Frame}

theorem solves (h : Solves k P Q B j) (pos : 0 < s) :
    Solves k (C s * P) (C s * Q) (B/s) j := by
  obtain ⟨u,v,hu,hv,eq,bd⟩ := h
  refine ⟨_,_,(natDegree_C_mul_le s⁻¹ u).trans_lt hu,
    (natDegree_C_mul_le s⁻¹ v).trans_lt hv,?_,?_⟩
  · calc
      _ = C s * C s⁻¹ * (P*u+Q*v) := by ring
      _ = X^j := by rw [← map_mul,mul_inv_cancel₀ pos.ne',map_one,one_mul,eq]
  have change (f : Polynomial ℝ) : cost k (C s⁻¹ * f) = s⁻¹ * cost k f := by
    simp only [cost,coeff_C_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),mul_sum]
  rw [change,change,← mul_add,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left bd (inv_pos.mpr pos).le

theorem rescale (h : Resolves k P Q B) (pos : 0 < s) :
    Resolves k (C s * P) (C s * Q) (B/s) :=
  ⟨h.pos,(natDegree_C_mul_le _ _).trans h.first,(natDegree_C_mul_le _ _).trans h.second,
    solves h.start pos,solves h.stop pos⟩

def Pair (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ)
    (k : ℕ) (F : Frame) (B : ℝ) : Prop :=
  let P := sectionPoly (form p q c r k) F.a F.b
  Resolves k (derivative P) (radial k P) B

theorem section_scale (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ)
    (k : ℕ) (F : Frame) :
    sectionPoly (form p q c r k) F.a F.b =
      C (r^k) * sectionPoly (form p q c 1 k) F.a F.b := by
  have dil (i) : BranchJetTensor.jet p q c r k i =
      MvPolynomial.C (r^k) * BranchJetTensor.jet p q c 1 k i := by
    simpa only [mul_one] using dilate p q c 1 r k i
  have e : form p q c r k = MvPolynomial.C (r^k) * form p q c 1 k := by
    simp only [form,dil,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  let R := BranchFormGradient.restrict F.a F.b
  have image (x : ℝ) : R (MvPolynomial.C x) = C x := by
    refine Polynomial.funext fun t => ?_
    change eval t (sectionPoly (MvPolynomial.C x) F.a F.b) = _
    rw [eval_section,MvPolynomial.eval_C,eval_C]
  change R _ = _ * R _
  rw [e,map_mul,image]

theorem at_radius (h : Pair p q c 1 k F B) (rp : 0 < r) :
    Pair p q c r k F (B/r^k) := by
  simp only [Pair,section_scale p q c r k F,derivative_C_mul]
  have radial_scale (P : Polynomial ℝ) : radial k (C (r^k)*P) = C (r^k)*radial k P := by
    rw [radial,radial,derivative_C_mul]
    ring
  rw [radial_scale]
  exact rescale h (pow_pos rp k)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrice
