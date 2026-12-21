import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnEnsemblePrice

/-! # Captured checks of the six moment residuals -/

namespace Navier.HomPolyCapture.Meaning.ShearEnsemble

open Navier.Shear.Nonlinear.Column.Ensemble Replay

set_option autoImplicit false

def row (a : Piece) (i : Fin 3) : StrictRatio :=
  ⟨(a.charge i).natAbs, (den*clock*unit).natAbs, 2, 10^10⟩

private theorem valid {a : Piece} (ok : ∀ i, (row a i).Fits ∧ (row a i).Accepted) :
    a.Valid := by
  intro i
  have h := ((row a i).accepted_iff (ok i).1).mp (ok i).2
  change (a.charge i).natAbs * 10^10 < 2 * (den*clock*unit).natAbs at h
  have cap : (a.charge i).natAbs ≤ 8450000000000000000000 := by
    norm_num [den,clock,unit] at h
    omega
  unfold allowance
  omega

set_option maxHeartbeats 1200000 in
theorem accepted : ∀ a ∈ [first, second], ∀ i, (row a i).Fits ∧ (row a i).Accepted := by
  have test : ∀ a ∈ [first, second], ∀ i, (row a i).Fits ∧
      (row a i).num * (row a i).scale < (row a i).units * (row a i).den := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> unfold StrictRatio.Fits <;> decide +kernel
  intro a ha i
  obtain ⟨fits,lt⟩ := test a ha i
  exact ⟨fits, ((row a i).accepted_iff fits).mpr lt⟩

theorem separation {X : Type*} [AddCommGroup X] [Module ℝ X] {T C : ℝ} {D : ℝ → ℝ}
    (test : Certificate X T C D) (time : T ∈ Set.Icc 0.64829497290 0.64829497291) :
    1.7431988743 < C + (D T - D 0) :=
  Navier.Shear.Nonlinear.Column.Ensemble.separation test time
    ⟨valid (accepted first (by simp)), valid (accepted second (by simp))⟩

end Navier.HomPolyCapture.Meaning.ShearEnsemble

/-- info: 'Navier.HomPolyCapture.Meaning.ShearEnsemble.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearEnsemble.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearEnsemble.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearEnsemble.separation
