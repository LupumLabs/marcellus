import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Max.Fracture.CollectiveFractureCover

/-! Exact controls for global spring-energy certificates. -/

namespace Max.CollectiveFracture.Controls

set_option autoImplicit false

private def reported {V E : Type*} [DecidableEq E] {A : Instance V E}
    {candidate : Candidate V E} (bracket : Option (VerifiedBracket A candidate)) : Option (ℚ × ℚ) :=
  bracket.map fun b => (b.lower, b.upper)

private def twoSprings : Instance (Fin 3) (Fin 2) where
  source := ![0, 1]
  target := ![1, 2]
  stiffness := fun _ => 1
  cost := fun _ => 7/32
  stiffness_pos := by decide +kernel
  cost_pos := by decide +kernel
  current := Finset.univ
  anchor := ![some 0, none, some 1]

private def oneCut : Candidate (Fin 3) (Fin 2) := ⟨{0}, ![0, 1, 1]⟩

private def seriesCover : LowerEvidence (Fin 3) (Fin 2) :=
  .split 0 (.dirichlet ![0, 1, 1])
    (.split 1 (.dirichlet ![0, 0, 1]) (.dirichlet ![0, 1/2, 1]))

theorem stress_gap_and_exact_cover :
    reported (twoSprings.checkBracket oneCut
      (.stress 0 1 ![-(1/4), -(1/4)] ![1/32, 1/32])) = some (3/16, 7/32) ∧
    reported (twoSprings.checkBracket oneCut seriesCover) = some (7/32, 7/32) := by
  decide +kernel

/-- The root stress rule on the two-spring fixture has exact ceiling `3/16`
over all admissible boxes, stresses and offsets. -/
theorem two_spring_stress_ceiling (lo hi : ℚ) (p c : Fin 2 → ℚ) (lower : ℚ)
    (accepted : twoSprings.checkStress Context.root lo hi p c = some lower) :
    lower ≤ 3 / 16 := by
  obtain ⟨⟨_, _, anchors, balanced, quadratic, rupture⟩, value⟩ :=
    (twoSprings.checkStress_eq_some_iff Context.root lo hi p c lower).mp accepted
  have left : lo ≤ 0 := (show lo ≤ 0 ∧ 0 ≤ hi from anchors 0).1
  have right : 1 ≤ hi := (show lo ≤ 1 ∧ 1 ≤ hi from anchors 2).2
  have width : 1 ≤ hi - lo := by linarith
  have offset (e : Fin 2) : -(p e) / 2 - 3 / 32 ≤ c e := by
    have active : e ∈ twoSprings.current \ Context.root.broken := by simp [twoSprings, Context.root]
    have spring : p e ^ 2 / 2 ≤ c e := by simpa [twoSprings] using quadratic e active
    have cap : (hi - lo) * |p e| - 7 / 32 ≤ c e := rupture e active (by simp [Context.root])
    have work := mul_le_mul_of_nonneg_right width (abs_nonneg (p e))
    have affine : -(p e) - 7 / 32 ≤ c e := by linarith [neg_le_abs (p e)]
    nlinarith only [spring, affine, sq_nonneg (p e + 1 / 4)]
  have flow := balanced 1 rfl
  simp +decide [Instance.divergence, twoSprings, Context.root, Fin.sum_univ_two] at flow
  simp +decide [Instance.stressBound, Instance.charge, Instance.boundaryWork, Instance.divergence,
    twoSprings, Context.root, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_two] at value
  linarith [offset 0, offset 1]

private def single (cost : ℚ) (positive : 0 < cost) : Instance (Fin 2) (Fin 1) where
  source := fun _ => 0
  target := fun _ => 1
  stiffness := fun _ => 1
  cost := fun _ => cost
  stiffness_pos := by decide +kernel
  cost_pos := fun _ => positive
  current := Finset.univ
  anchor := ![some 0, some 1]

private def cheap := single (1/4) (by decide +kernel)

theorem stress_box_and_rupture_guards :
    cheap.checkStress Context.root 0 1 ![-1] ![1/2] = none ∧
    cheap.checkStress Context.root 0 (3/4) ![-1] ![1/2] = none ∧
    cheap.checkStress Context.root 0 1 ![-1] ![3/4] = some (1/4) ∧
    cheap.checkStress ⟨∅, {0}⟩ 0 1 ![-1] ![1/2] = some (1/2) := by
  decide +kernel

private def endpoints : Fin 2 → ℚ := ![0, 1]
private def disconnected := { cheap with current := ∅ }
private def oldBreak : Candidate (Fin 2) (Fin 1) := ⟨{0}, endpoints⟩

theorem old_cracks_and_undecided_guards :
    reported (disconnected.checkBracket ⟨∅, endpoints⟩ (.dirichlet endpoints)) = some (0, 0) ∧
    reported (disconnected.checkBracket oldBreak (.dirichlet endpoints)) = none ∧
    reported (disconnected.checkBracket ⟨∅, endpoints⟩
      (.split 0 (.dirichlet endpoints) (.dirichlet endpoints))) = none ∧
    reported (cheap.checkBracket oldBreak
      (.split 0 (.split 0 (.dirichlet endpoints) (.dirichlet endpoints)) (.dirichlet endpoints))) = none := by
  decide +kernel

private def tied := single (1/2) (by decide +kernel)

theorem exact_tie :
    reported (tied.checkBracket ⟨∅, endpoints⟩
      (.split 0 (.dirichlet endpoints) (.dirichlet endpoints))) = some (1/2, 1/2) ∧
    reported (tied.checkBracket oldBreak
      (.split 0 (.dirichlet endpoints) (.dirichlet endpoints))) = some (1/2, 1/2) := by
  decide +kernel

private def collective : Instance (Fin 3) (Fin 3) where
  source := ![0, 0, 1]
  target := ![1, 1, 2]
  stiffness := fun _ => 1
  cost := ![1/8, 1/8, 1/2]
  stiffness_pos := by decide +kernel
  cost_pos := by decide +kernel
  current := Finset.univ
  anchor := ![some 0, none, some 1]

private def collectiveCover : LowerEvidence (Fin 3) (Fin 3) :=
  .split 2 (.dirichlet ![0, 0, 1])
    (.split 0
      (.split 1 (.dirichlet ![0, 1, 1]) (.dirichlet ![0, 1/2, 1]))
      (.split 1 (.dirichlet ![0, 1/2, 1]) (.dirichlet ![0, 1/3, 1])))

theorem singleton_and_collective_scores :
    collective.checkEquilibrium collective.current ![0, 1/3, 1] = true ∧
    collective.energy ∅ (![0, 1/3, 1] : Fin 3 → ℚ) = 1/3 ∧
    collective.checkEquilibrium (collective.current \ {0}) ![0, 1/2, 1] = true ∧
    collective.energy {0} (![0, 1/2, 1] : Fin 3 → ℚ) = 3/8 ∧
    collective.checkEquilibrium (collective.current \ {1}) ![0, 1/2, 1] = true ∧
    collective.energy {1} (![0, 1/2, 1] : Fin 3 → ℚ) = 3/8 ∧
    collective.checkEquilibrium (collective.current \ {2}) ![0, 0, 1] = true ∧
    collective.energy {2} (![0, 0, 1] : Fin 3 → ℚ) = 1/2 ∧
    reported (collective.checkBracket ⟨{0, 1}, ![0, 1, 1]⟩ collectiveCover) = some (1/4, 1/4) := by
  decide +kernel

end Max.CollectiveFracture.Controls
