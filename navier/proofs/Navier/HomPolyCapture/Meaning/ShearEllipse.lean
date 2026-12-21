import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnEllipse

/-! # Captured short-time comparisons for the signed ellipse launch -/

namespace Navier.HomPolyCapture.Meaning.ShearEllipse

open Navier.Shear.Nonlinear.Column.Ellipse

set_option autoImplicit false

/-- Five upper comparisons followed by a lower comparison on the
squared norm of the mean projected force. -/
def row (i : Fin 6) : StrictRatio :=
  match i with
  | 0 => ⟨1871,10^14,2,10^11⟩
  | 1 => ⟨17257523,10^14,18,10^8⟩
  | 2 => ⟨538493049809906,10^14,6,1⟩
  | 3 => ⟨203892061997522,10^14,21,10⟩
  | 4 => ⟨5128603525527582,10^14,52,1⟩
  | 5 => ⟨2488,10,2488684451290737539056254006335,10^28⟩

theorem accepted (i : Fin 6) : (row i).Fits ∧ (row i).Accepted := by
  have all : ∀ j, (row j).Fits ∧
      (row j).num * (row j).scale < (row j).units * (row j).den := by
    unfold StrictRatio.Fits
    decide +kernel
  exact ⟨(all i).1,((row i).accepted_iff (all i).1).mpr (all i).2⟩

noncomputable def measurements : Data :=
  let value := fun i => ((row i).num:ℝ)/(row i).den
  ⟨value 0,value 1,value 2,value 3,value 4,((row 5).units:ℝ)/(row 5).scale⟩

theorem limits : Bounds measurements := by
  have cmp (i : Fin 6) : ((row i).num:ℝ)/(row i).den < ((row i).units:ℝ)/(row i).scale :=
    (row i).bound (accepted i).1 (accepted i).2
      ((show ∀ j, 0 < (row j).scale by decide) i) rfl
  constructor
  · exact (cmp 0).le.trans (by norm_num [row])
  · exact (cmp 1).le.trans (by norm_num [row])
  · exact (cmp 2).le.trans (by norm_num [row])
  · exact (cmp 3).le.trans (by norm_num [row])
  · exact (cmp 4).le.trans (by norm_num [row])
  · exact le_trans (by norm_num [row]) (cmp 5).le

/-- The error in the quadratic force may be as large as 0.005.
The linear residual L is arbitrary but must reverse with the sign. -/
theorem obstruction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D G E g M N : ℝ} (R L Q F : X) (test : Energy measurements D G E g)
    (obs : Observation measurements E M N ‖F‖)
    (base : ‖R‖ ≤ 0.00000001) (err : ‖F-Q‖ ≤ 0.005)
    {b r : ℝ} (point : 0.016 ≤ b ∨ (0.014 ≤ b ∧ 0.10 ≤ r)) :
    0.01^2 < 2000 * (max (‖R+L+b^2 • Q‖) (‖R-L+b^2 • Q‖))^2 +
      (0.001 + 1/325)*r^2 := by
  apply excluded R L Q base _ point
  linarith only [force test limits obs, norm_sub_norm_le F Q, err]

end Navier.HomPolyCapture.Meaning.ShearEllipse

/-- info: 'Navier.HomPolyCapture.Meaning.ShearEllipse.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearEllipse.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearEllipse.limits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearEllipse.limits

/-- info: 'Navier.HomPolyCapture.Meaning.ShearEllipse.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearEllipse.obstruction
