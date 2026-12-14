import Navier.Analysis.ShearColumnParityFlow

/-!
#. Alignment succeeds where orthogonal projection fails

Up to roll norm 2.65 even an arbitrary moving phase loses to zero phase
at the same roll norm. Zero phase and minimum spend correspond to the
drift-free cosine roll B_z = -2 b exp(-s) cos y, fixed by H and R.
This replacement generally differs from the R projection.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k : ℝ}

/-- Charge all extra spend and the terminal angular mismatch. The two
solutions agree on every signed coefficient before restoring the phase. -/
theorem align (p : RollLadder c T k) (peak : LinearPeak T) (small : c.roll ≤ 2.65) :
    ∃ r : Response ℝ, r.roll = c.roll ∧ r.spend = c.roll^2 ∧
      ∃ q : RollLadder r T k, q.phase = (fun _ => 0) ∧
        ‖r.passive‖^2 = ‖c.passive‖^2 ∧
        price c + 0.192*(c.spend - c.roll^2) +
          0.0077*c.roll*(1 - cos (p.phase T)) ≤ price r := by
  obtain ⟨r,hr,hs,q,hq⟩ := realize_roll peak.mem.1 c.nonneg le_rfl
    (show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const)
  have hk := p.coupling
  subst k
  refine ⟨r,hr,hs,q,hq,?_⟩
  have tt := right_mem_Icc.mpr peak.mem.1
  have mass : ‖r.passive‖^2 = ‖c.passive‖^2 := by
    rw [p.passive, q.passive, p.unique q tt]
    congr 2
    exact tsum_congr fun i => by rw [p.unique q tt, p.unique q tt]
  refine ⟨mass, ?_⟩
  have W : p.W T ≤ q.W T := by
    apply compare (f := p.W) (g := q.W) tt (by rw [p.start,q.start])
    intro s h
    refine ⟨_, _, p.source s h, q.source s h, ?_⟩
    rw [hq, cos_zero, one_mul, ← p.unique q h]
    have pos : 0 ≤ p.q 0 s := (p.path peak.mem.1).sign peak small h
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pos (cos_le_one _)) (by positivity)
  have m : 0.00379 ≤ 0.5229 - 0.07392*c.roll^2 := by
    linarith only [pow_le_pow_left₀ c.nonneg small 2]
  have y : 0.00379*c.roll*0.648 ≤ p.q 0 T := by
    refine le_trans ?_ (p.cubic_ramp peak tt)
    exact mul_le_mul (mul_le_mul_of_nonneg_right m c.nonneg)
      (by linarith only [peak.time.1]) (by norm_num) (mul_nonneg (by linarith only [m]) c.nonneg)
  have loss : 0.0077*c.roll ≤ 6*exp (-T)*p.q 0 T := by
    linarith only [mul_le_mul peak.coordinate.1.le y
      (mul_nonneg (mul_nonneg (by norm_num) c.nonneg) (by norm_num)) (exp_pos _).le, c.nonneg]
  unfold price
  rw [p.forced, q.forced, hq, cos_zero, ← p.unique q tt, hs, mass]
  linarith only [mul_le_mul_of_nonneg_right loss (sub_nonneg.mpr (cos_le_one (p.phase T))), W]

/-- All model prices up to the roll cap, with arbitrary excess spend
and time-dependent phase. -/
def freePrices (T : ℝ) : Set ℝ :=
  {v | ∃ c : Response ℝ, c.roll ≤ 2.65 ∧
    Nonempty (RollLadder c T (exp (-T)*c.roll)) ∧ price c = v}

def alignedPrices (T : ℝ) : Set ℝ :=
  {v | ∃ c : Response ℝ, c.roll ≤ 2.65 ∧ c.spend = c.roll^2 ∧
    (∃ p : RollLadder c T (exp (-T)*c.roll), p.phase = (fun _ => 0)) ∧ price c = v}

/-- Equality of suprema without an attainment assumption. -/
theorem aligned_sup (peak : LinearPeak T) : sSup (freePrices T) = sSup (alignedPrices T) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨c, small, ⟨p⟩, rfl⟩
    obtain ⟨r,hr,hs,q,hq,_,h⟩ := p.align peak small
    refine ⟨price r, ⟨r, hr.trans_le small, hs.trans (by rw [hr]), ?_, rfl⟩, ?_⟩
    · rw [hr]
      exact ⟨q,hq⟩
    linarith only [h, c.budget, mul_nonneg c.nonneg (sub_nonneg.mpr (cos_le_one (p.phase T)))]
  rintro _ ⟨c, small, _, ⟨p,_⟩, rfl⟩
  exact ⟨price c, ⟨c,small,⟨p⟩,rfl⟩, le_rfl⟩

end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.align' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.align

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.aligned_sup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.aligned_sup
