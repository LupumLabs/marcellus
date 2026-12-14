import Max.BackwardEuler.SwitchedQuadraticRead
import Max.Remeshing.RemeshingQuadraticEnvelopeFlow
import Mathlib.Analysis.ODE.ExistUnique

/-! # Physical soundness of switched quadratic-read replay

The same coefficient table that closes the rational generator equations
drives a real linear equation on column coordinates. Its image and the
outer product of the physical trajectory solve the same linear ODE.
-/

namespace Max.SwitchedQuadraticRead

open Matrix
open Max.RemeshingQuadraticEnvelope.Flow (transition transition_hasDerivAt transition_zero)
open scoped BigOperators Matrix Matrix.Norms.Operator

set_option autoImplicit false

noncomputable section

variable {ι Mode C : Type*} [Fintype ι] [Fintype C]

/-- Entrywise rational-to-real interpretation of submitted matrices. -/
def realMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map (Rat.castHom ℝ)

private theorem equations_real (model : Model ι Mode) (w : Witness ι Mode C)
    (eqs : Equations model.initial model.generator model.read w.vectors w.seed w.coefficients) :
    Equations (fun i => (model.initial i : ℝ)) (fun i => realMatrix (model.generator i))
      (realMatrix model.read) (realMatrix w.vectors) (fun j => (w.seed j : ℝ))
      (fun i => realMatrix (w.coefficients i)) := by
  obtain ⟨initial, closed, invisible⟩ := eqs
  refine ⟨fun p => ?_, fun i j p => ?_, fun j => ?_⟩
  · have h := congrArg (Rat.castHom ℝ) (initial p)
    simpa [realMatrix, Matrix.mulVec, dotProduct, outer] using h
  · have h := congrArg (Rat.castHom ℝ) (closed i j p)
    simpa [realMatrix, generatorAction, Matrix.mul_apply] using h
  · have h := congrArg (Rat.castHom ℝ) (invisible j)
    simpa [realMatrix, readout] using h

private theorem action_outer (A : Matrix ι ι ℝ) (x : ι → ℝ) (p : ι × ι) :
    generatorAction A (outer x) p = -((A *ᵥ x) p.1 * x p.2 + x p.1 * (A *ᵥ x) p.2) := by
  unfold generatorAction outer
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem represented_transition [DecidableEq ι] [DecidableEq C]
    (A : Matrix ι ι ℝ) (V : Matrix (ι × ι) C ℝ) (M : Matrix C C ℝ)
    (closed : ∀ j p, generatorAction A (fun q => V q j) p = (V * M) p j)
    (x : ι → ℝ) (u : C → ℝ) (initial : outer x = V *ᵥ u) (t : ℝ) :
    outer (transition A t x) = V *ᵥ transition (-M) t u := by
  let B := (actionLinear A).toContinuousLinearMap
  have physical (s : ℝ) : HasDerivAt (fun r => outer (transition A r x))
      (B (outer (transition A s x))) s := by
    apply hasDerivAt_pi.mpr
    intro p
    have h := transition_hasDerivAt A x s
    have hp := (hasDerivAt_pi.mp h p.1).mul (hasDerivAt_pi.mp h p.2)
    change HasDerivAt (fun r => transition A r x p.1 * transition A r x p.2)
      (generatorAction A (outer (transition A s x)) p) s
    rw [action_outer]
    apply hp.congr_deriv
    simp only [Pi.neg_apply]
    ring
  have coordinates (s : ℝ) : HasDerivAt (fun r => V *ᵥ transition (-M) r u)
      (B (V *ᵥ transition (-M) s u)) s := by
    have h := transition_hasDerivAt (-M) u s
    have hv := V.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt (fun r => V *ᵥ transition (-M) r u)
      (V *ᵥ (-((-M) *ᵥ transition (-M) s u))) s at hv
    change HasDerivAt _ (generatorAction A (V *ᵥ transition (-M) s u)) s
    rw [action_mulVec A V M closed]
    simpa only [Matrix.neg_mulVec, neg_neg] using hv
  have equality : (fun r => outer (transition A r x)) = (fun r => V *ᵥ transition (-M) r u) := by
    apply ODE_solution_unique_univ (v := fun _ z => B z) (s := fun _ => Set.univ)
      (fun _ => B.lipschitz.lipschitzOnWith) (fun s => ⟨physical s, trivial⟩)
      (fun s => ⟨coordinates s, trivial⟩) (t₀ := 0)
    simpa using initial
  exact congrFun equality t

/-- Run the listed constant-generator exponentials in chronological order. -/
def evolve [DecidableEq ι] (L : Mode → Matrix ι ι ℝ) (x : ι → ℝ)
    (word : List (Mode × {t : ℝ // 0 ≤ t})) : ι → ℝ :=
  word.foldl (fun y step => transition (L step.1) step.2 y) x

/-- Every accepted rational witness certifies that the quadratic read is zero
after any finite word of nonnegative-duration physical exponential steps. -/
theorem check_sound [Fintype Mode] [DecidableEq ι] (model : Model ι Mode) (w : Witness ι Mode C)
    (accepted : check model w = true) (word : List (Mode × {t : ℝ // 0 ≤ t})) :
    readout (realMatrix model.read)
      (outer (evolve (fun i => realMatrix (model.generator i))
        (fun k => (model.initial k : ℝ)) word)) = 0 := by
  classical
  obtain ⟨seed, closed, invisible⟩ :=
    equations_real model w ((check_eq_true_iff model w).mp accepted)
  have go (path : List (Mode × {t : ℝ // 0 ≤ t})) (x : ι → ℝ) (u : C → ℝ)
      (repr : outer x = realMatrix w.vectors *ᵥ u) :
      readout (realMatrix model.read) (outer (evolve (fun i => realMatrix (model.generator i))
        x path)) = 0 := by
    induction path generalizing x u with
    | nil =>
      change readout _ (outer x) = 0
      rw [repr]
      exact readout_mulVec_zero _ _ invisible u
    | cons step rest ih =>
      exact ih _ _ (represented_transition _ _ _ (closed step.1) x u repr step.2)
  exact go word _ _ (funext seed).symm

end

end Max.SwitchedQuadraticRead

/-- info: 'Max.SwitchedQuadraticRead.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SwitchedQuadraticRead.check_sound
