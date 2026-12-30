import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveIdeal

/-! # Restricted equations may be paid from another source representation

A projected row of the original array may have an exact, shorter
representation after imposing other equations. It suffices to check
the scalar identity on the restricted set. The shorter array need
not vanish there as a vector. Its Taylor certificate and its own
normalization give a multiplier bound on every full zero sample in
that set. Different rows may use different source representations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRestriction

open MvPolynomial Electrostatics BranchFlatMoment BranchFlatCost
open HeightAdaptiveIdeal HeightAdaptiveMap HeightAdaptiveOmit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n N : ℕ} [NeZero n] {P : Fin n → Space} {Q : Fin n → ℝ}
  {p : Fin N → Space} {q : Fin N → ℝ}
  {c b : Space} {r : ℝ} {F : Chart} {U : Set Space}
  {ι : Type} [Fintype ι] {v : ι → Space}

def Matches (p : Fin N → Space) (q : Fin N → ℝ) (b : Space) (U : Set Space)
    (a : Term P Q c r) :=
  ∀ y ∈ U, ⟪b,field p q y⟫ = ⟪a.direction,field P Q y⟫

theorem substitute {a : Term P Q c r} (h : Matches p q b U a)
    (box : UnitBox v) (inside : ∀ i, F.point c r (v i) ∈ U)
    (zeros : ∀ i, ⟪b,field p q (F.point c r (v i))⟫ = 0) :
    Cost v (fun i => eval (v i) (a.poly F)) a.fee := by
  have tail := (omitted (d := a.degree) a.valid F box).neg
  refine ((mass a.multiplier v).mul tail).congr fun i => ?_
  rw [Term.poly,map_mul,← h _ (inside i),zeros,zero_sub,neg_neg]

theorem component {a : Term P Q c r} (h : Matches p q b U a)
    (box : UnitBox v) (inside : ∀ i, F.point c r (v i) ∈ U)
    (zeros : ∀ i, field p q (F.point c r (v i)) = 0) :
    Cost v (fun i => eval (v i) (a.poly F)) a.fee :=
  substitute h box inside (fun i => by rw [zeros,inner_zero_right])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRestriction
