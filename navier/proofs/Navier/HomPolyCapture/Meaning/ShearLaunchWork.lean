import Navier.Analysis.ShearColumnLaunchWork
import Navier.HomPolyCapture.Meaning.ShearColumn

/-!
# A conditional two-stage test for competitive launches

Neither quadratic suffices on the entire half-line. The second work
enclosure is needed only between the two certified outer endpoints.
-/

namespace Navier.HomPolyCapture.Meaning.ShearLaunchWork

open Navier.Shear.Nonlinear.Column LaunchTail

set_option autoImplicit false

/-- Compare linear gain plus additive loss with slack plus net price.
Radius and net price are in thousandths, loss in millionths. -/
def row (radius net loss : ℕ) : StrictRatio :=
  ⟨44*radius + loss, 10^6, 5000000 + net*radius^2, 10^9⟩

def left := row 200 96 0
def right := row 260 96 0
def middle := row 200 120 999

private theorem fits : left.Fits ∧ right.Fits ∧ middle.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : left.Accepted ∧ right.Accepted ∧ middle.Accepted := by
  rw [left.accepted_iff fits.1, right.accepted_iff fits.2.1, middle.accepted_iff fits.2.2]
  decide

private theorem endpoint_fit {r c loss : ℕ} (fit : (row r c loss).Fits)
    (ok : (row r c loss).Accepted) :
    (0.044:ℝ)*(r/1000 : ℝ) - (c/1000 : ℝ)*(r/1000 : ℝ)^2 ≤ 0.005 - (loss:ℝ)/10^6 := by
  have h := (row r c loss).bound fit ok (by norm_num [row]) rfl
  simp only [row, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith only [h]

private theorem margins :
    (0.044:ℝ)*0.20 - 0.096*0.20^2 ≤ 0.005 ∧
    (0.044:ℝ)*0.26 - 0.096*0.26^2 ≤ 0.005 ∧
    (0.044:ℝ)*0.20 - 0.120*0.20^2 ≤ 0.005 - 0.000999 := by
  refine ⟨?_,?_,?_⟩
  · convert endpoint_fit fits.1 accepted.1 using 1 <;> norm_num
  · convert endpoint_fit fits.2.1 accepted.2.1 using 1 <;> norm_num
  · convert endpoint_fit fits.2.2 accepted.2.2 using 1 <;> norm_num

/-- Witness radii for failure of the two unrestricted estimates.
These are tests of bounds, not examples of violating PDE solutions. -/
theorem unrestricted :
    (0.005:ℝ) < 0.044*0.23 - 0.096*0.23^2 ∧
    (0.005:ℝ) < 0.044*0.18 - 0.120*0.18^2 + 0.000999 := by
  norm_num

variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A core test for ShearColumn.mixture. D is the integrated squared
velocity change. The local comparison may use a different weight. -/
theorem reduced {full core : Response H} {q h : V} {D : ℝ}
    (e : Coupled full core q h W) (base : price core ≤ 1.675)
    (grad : ‖q‖ ≤ 0.044) (path : D ≤ ‖h‖^2/625)
    (stress : e.stress ≤ 10*D) (total : ‖e.total‖^2 ≤ 625*D)
    (detector : ‖e.detector‖^2 ≤ 4*D)
    (refine_work : ‖h‖ ∈ Set.Ioo (0.20:ℝ) 0.26 →
      ∃ a, 2/0.768 ≤ a ∧ e.charge a ≤ 0.072*‖h‖^2 + 0.000999) :
    full.Reduced 1.68 0.192 := by
  apply (full.supports_iff (by norm_num)).mp
  refine localize (η := 0.044) (c := 0.096) (t := ‖h‖) (slack := 0.005)
    (core := core) (by linarith only [base]) ?_ (by norm_num)
    ⟨by norm_num, margins.1⟩ ⟨by norm_num, margins.2.1⟩ ?_
  · have outer := e.bound (a := 12.5) (by norm_num) grad
    linarith only [outer,e.coarse total detector,stress,path]
  intro region
  obtain ⟨a,ha,work⟩ := refine_work region
  have side : (0.044 - 2*0.120*0.20)*(‖h‖-0.20) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr region.1.le)
  have inner := endpoint (by norm_num : (0:ℝ) ≤ 0.120) side margins.2.2
  linarith only [base,inner,work,e.bound ha grad]

end Navier.HomPolyCapture.Meaning.ShearLaunchWork

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchWork.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchWork.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchWork.unrestricted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchWork.unrestricted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchWork.reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchWork.reduced
