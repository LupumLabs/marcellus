import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTail

/-! # A finite physical test for a usable order

The selected order k contributes only its axial leakage. All other
orders below n are paid from their actual coefficients. Higher terms
are paid once from the initial axial bound. The Bézout price tests
these errors simultaneously in the two selected directions, on every
finite sample of the same field in the same chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFit

open MvPolynomial Finset Electrostatics BranchJetTensor BranchJetFrame BranchJetExpansion
open BranchFormShear BranchFormGradient BranchFormPair BranchFormSlice BranchJetResultant
open BranchFlatCost BranchFlatMoment BranchSectionRank
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r M η B : ℝ} {F : Frame} {P : Form}
variable {ι : Type} [Fintype ι] {w : ι → Space}

/-- Cost of removing all terms other than the chosen transverse order. -/
def error (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r M η : ℝ) (k : ℕ) (j : Fin 3) :=
  16 * ratio p c r * M +
    (∑ l ∈ (range n).erase k, size (jet p q c r l j) * 3^l) +
    size (jet p q c r k j) * (η*6^k)

/-- All conditions concern the centre and its signed Taylor coefficients. -/
structure Witness (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r M η : ℝ) (k : ℕ) (F : Frame) (P : Form) (B : ℝ) : Prop where
  control : Controls p q c r M
  lo : 0 < η
  hi : η ≤ 1
  order : k < n
  hom : P.IsHomogeneous (k+1)
  gradient : ∀ j, pderiv j P = jet p q c r k j
  pair : Resolves k (Polynomial.derivative (sectionPoly P F.a F.b))
    (radial k (sectionPoly P F.a F.b)) B
  paid : B * (∑ j, error p q c r M η k j) ≤ 1/2

theorem row (h : Witness p q c r M η k F P B) (box : UnitBox w)
    (roots : ∀ i, field p q (c + (3*r) • sample F η (w i)) = 0) (j : Fin 3) :
    Cost w (fun i => eval (plane F (w i)) (pderiv j P)) (error p q c r M η k j) := by
  let V (l : ℕ) (i : ι) := eval (tilt F η (w i)) (jet p q c r l j)
  have other : Cost w (fun i => ∑ l ∈ (range n).erase k, V l i)
      (∑ l ∈ (range n).erase k, size (jet p q c r l j) * 3^l) := by
    apply BranchJetRank.finite
    intro l _
    exact BranchJetPolynomial.evaluate (v := fun i => tilt F η (w i))
      (jet_form _ _ _ _ _ _) (movement F h.lo.le h.hi w)
  have tail := BranchJetTail.cost h.control F h.lo.le h.hi box j
  have leak := BranchJetPolynomial.axial (jet_form p q c r k j) F h.lo.le h.hi w
  refine ((tail.add other).add leak).neg.congr fun i => ?_
  have total := sum_erase_add _ (fun l => V l i) (mem_range.mpr h.order)
  rw [h.gradient,BranchJetTail.residual,roots,PiLp.zero_apply]
  unfold V at *
  rw [← total]
  ring

theorem direction (h : Witness p q c r M η k F P B) (box : UnitBox w)
    (roots : ∀ i, field p q (c + (3*r) • sample F η (w i)) = 0)
    {u : Three} (small : ∀ j, |u j| ≤ 1) :
    Cost w (fun i => eval (plane F (w i)) (ray u P))
      (∑ j, error p q c r M η k j) := by
  simp only [ray,map_sum,map_mul,eval_C]
  apply BranchJetRank.finite
  intro j _
  exact ((row h box roots j).scale _).mono
    (mul_le_of_le_one_left (row h box roots j).pos (small j))

theorem reduce (h : Witness p q c r M η k F P B) (box : UnitBox w)
    (roots : ∀ i, field p q (c + (3*r) • sample F η (w i)) = 0) :
    Reduced w (width k) := by
  apply BranchJetRank.reduce h.pair h.paid
  · exact (direction h box roots (left_le F)).congr fun i =>
      (BranchFormGradient.pair h.hom F.a F.b (w i 1) (w i 2)).1.symm
  exact (direction h box roots (right_le F)).congr fun i =>
    (BranchFormGradient.pair h.hom F.a F.b (w i 1) (w i 2)).2.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFit
