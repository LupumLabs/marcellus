import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTilt
import Max.Hypotheses.PolyMax.Splitting.Generic

/-! # One regular tilt for any finite collection of strict zeros

Each selected point is kept in its own strict nearest-point region.
A single linear tilt is then chosen for all the regions. The tilt
makes every selected gradient equation regular simultaneously.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaMove

open HeightApolloniusFormula HeightApolloniusFormulaGradient HeightApolloniusFormulaTilt
open Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ}
  {J : Type*} [Finite J] {x : J → Space}

def zone (x : J → Space) (j : J) :=
  {y | ∀ k, j ≠ k → dist y (x j) < dist y (x k)}

theorem inside (inj : Function.Injective x) (j : J) : zone x j ∈ 𝓝 (x j) := by
  change ∀ᶠ y in 𝓝 (x j), ∀ k, j ≠ k → dist y (x j) < dist y (x k)
  apply eventually_all.mpr
  intro k
  by_cases e : j = k
  · exact Eventually.of_forall fun _ ne => False.elim (ne e)
  have near : ∀ᶠ y in 𝓝 (x j), dist y (x j) < dist y (x k) :=
    (continuousAt_id.dist continuousAt_const).eventually_lt
      (continuousAt_id.dist continuousAt_const) (by simpa using dist_pos.mpr (inj.ne e))
  exact near.mono fun _ h _ => h

omit [Finite J] in
theorem distinct {z : J → Space} (h : ∀ j, z j ∈ zone x j) : Function.Injective z := by
  intro i j eq
  by_contra ne
  have one := h i j ne
  rw [eq] at one
  exact one.not_ge (h j i (Ne.symm ne)).le

theorem common (h : Built r d f) (inj : Function.Injective x)
    (off : ∀ j, Off r (x j)) (zero : ∀ j, Strict f (x j)) :
    ∃ c : Space, ∃ z : J → Space, Function.Injective z ∧
      ∀ j, Off r (z j) ∧ grad f (z j) = c ∧ Function.Bijective (fderiv ℝ (grad f) (z j)) := by
  have near := eventually_all.mpr (fun j => approach h (off j) (zero j) (inside inj j))
  have dense := mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular_value (grad f)) 0)
  obtain ⟨c,reg,get⟩ := (dense.and_eventually near).exists
  choose z loc away values using get
  exact ⟨c,z,distinct loc,fun j =>
    ⟨away j,values j,reg _ (values j) (smooth_grad h (away j))⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaMove
