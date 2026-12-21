import Navier.Analysis.ShearColumnLaunchTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Residual price of a nonvertical column

Compare with the full nonlinear velocity, the reverse detector and the
forward total scalar launched with the *trial* detector trace divided by
0.384. This choice leaves only a squared reverse error in the price.
Squared spatial L² norms use half the normalized spatial integral.

The inputs are right energy tests on continuous paths. They include the
full residual (also outside the trial Fourier support) in each equation.
The trial may change polynomial pieces at interior knots. Obtaining the
tests from the PDE and checking the residual budgets are separate tasks.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice

open Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T t M A : ℝ} {B E G R : ℝ → ℝ}

/-- A primitive of a nonnegative rate, e.g. an upper bound on the
spatial L² norm of the residual integrated in time. -/
structure Cumulative (T : ℝ) (R : ℝ → ℝ) : Prop where
  cont : ContinuousOn R (Icc 0 T)
  mono : MonotoneOn R (Icc 0 T)
  start : R 0 = 0

private theorem Cumulative.pos (h : Cumulative T R) (ht : t ∈ Icc 0 T) : 0 ≤ R t := by
  rw [← h.start]
  exact h.mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- E is squared error. A is a constant rate charged to energy, and
the residual R' is charged to the norm. G' can be any nonnegative
upper bound on growth of the norm. -/
structure Energy (T A : ℝ) (E G R : ℝ → ℝ) : Prop where
  cont : ContinuousOn E (Icc 0 T)
  pos : ∀ s ∈ Icc 0 T, 0 ≤ E s
  growth : Cumulative T G
  residual : Cumulative T R
  test : ∀ s ∈ Ico 0 T, ∃ e g r, HasDerivWithinAt E e (Ici s) s ∧
    HasDerivWithinAt G g (Ici s) s ∧ HasDerivWithinAt R r (Ici s) s ∧
    0 ≤ g ∧ 0 ≤ r ∧ e ≤ 2*g*E s + 2*r*√(E s) + A

/-- Add the remaining energy allowance before taking a square root.
A positive regularization avoids differentiating the norm at zero. -/
private theorem regularized (h : Energy T A E G R) (ha : 0 ≤ A)
    {δ : ℝ} (hd : 0 < δ) (ht : t ∈ Icc 0 T) :
    √(E t) ≤ exp (G T) * (√(E 0 + A*T + δ) + R T) := by
  let w := fun s => E s + A*(T-s) + δ
  let f := fun s => √(w s) * exp (-G s)
  have cw : ContinuousOn w (Icc 0 T) :=
    (h.cont.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
      continuousOn_const
  have cf : ContinuousOn f (Icc 0 T) :=
    cw.sqrt.mul (continuous_exp.comp_continuousOn h.growth.cont.neg)
  have inc (s : ℝ) (hs : s ∈ Icc 0 T) : E s ≤ w s :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr hs.2)))
      (le_add_of_nonneg_right hd.le)
  have slope (s : ℝ) (hs : s ∈ Ico 0 T) :
      ∃ d r, HasDerivWithinAt f d (Ici s) s ∧ HasDerivWithinAt R r (Ici s) s ∧ d ≤ r := by
    obtain ⟨e,g,r,he,hg,hr,pg,pr,row⟩ := h.test s hs
    have mem := Ico_subset_Icc_self hs
    have pw : 0 < w s :=
      add_pos_of_nonneg_of_pos (add_nonneg (h.pos s mem)
        (mul_nonneg ha (sub_nonneg.mpr mem.2))) hd
    have dw : HasDerivWithinAt w (e-A) (Ici s) s := by
      refine ((he.add (((hasDerivWithinAt_id s (Ici s)).const_sub T).const_mul A)).add_const
        δ).congr_deriv ?_
      ring
    have bound : (e-A)/(2*√(w s)) ≤ g*√(w s) + r := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [row, mul_le_mul_of_nonneg_left (inc s mem) pg,
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (inc s mem)) pr,
        congrArg (fun x => g*x) (sq_sqrt pw.le)]
    refine ⟨_,r,(dw.sqrt pw.ne').mul hg.neg.exp,hr,?_⟩
    have cap := exp_le_one_iff.mpr (neg_nonpos.mpr (h.growth.pos mem))
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right bound (exp_pos (-G s)).le,
      mul_le_mul_of_nonneg_right cap pr]
  choose! d r df dr slope_le using slope
  have start : f 0 = √(E 0 + A*T + δ) + R 0 := by
    simp [f,w,h.growth.start,h.residual.start]
  have endpt : f t ≤ √(E 0 + A*T + δ) + R t :=
    image_le_of_deriv_right_le_deriv_boundary cf df
      (B := fun s => √(E 0 + A*T + δ) + R s) (B' := r) start.le
      (continuousOn_const.add h.residual.cont) (fun s hs => (dr s hs).const_add _)
      slope_le ht
  rw [show f t = √(w t) / exp (G t) by simp [f,exp_neg,div_eq_mul_inv],
    div_le_iff₀ (exp_pos _), mul_comm] at endpt
  have last := right_mem_Icc.mpr (ht.1.trans ht.2)
  exact (sqrt_le_sqrt (inc t ht)).trans (endpt.trans (mul_le_mul
    (exp_le_exp.mpr (h.growth.mono ht last ht.2))
    (add_le_add le_rfl (h.residual.mono ht last ht.2))
    (add_nonneg (sqrt_nonneg _) (h.residual.pos ht)) (exp_pos _).le))

theorem Energy.bound (h : Energy T A E G R) (ha : 0 ≤ A) (ht : t ∈ Icc 0 T) :
    √(E t) ≤ exp (G T) * (√(E 0 + A*T) + R T) := by
  have cont : Continuous (fun δ => exp (G T) * (√(E 0 + A*T + δ) + R T)) := by fun_prop
  simpa using ContinuousWithinAt.closure_le (s := Ioi (0:ℝ)) (x := 0)
    (by simp [closure_Ioi]) (continuousWithinAt_const (b := √(E t)))
    cont.continuousWithinAt (fun _ hd => regularized h ha hd ht)

/-- Take G' to majorize the trial strain. With equal means one can
subtract the Poincaré rate one before taking the positive part. -/
def velocityError (T : ℝ) (B G R : ℝ → ℝ) := exp (G T) * (√(B 0) + R T)

theorem velocity (h : Energy T 0 B G R) (ht : t ∈ Icc 0 T) :
    √(B t) ≤ velocityError T B G R := by
  simpa [velocityError] using h.bound le_rfl ht

/-- B is squared velocity error in the scalar clock. In the reverse
test use B(T-s). Here x is the spatial norm of the gradient error.
The common advecting field cancels. Integrating the drift mismatch by
parts allows M to bound either the exact or the trial scalar in L∞. -/
structure Scalar (T M : ℝ) (B E R : ℝ → ℝ) : Prop where
  multiplier : 0 ≤ M
  cont : ContinuousOn E (Icc 0 T)
  pos : ∀ s ∈ Icc 0 T, 0 ≤ E s
  residual : Cumulative T R
  test : ∀ s ∈ Ico 0 T, ∃ e r x, HasDerivWithinAt E e (Ici s) s ∧
    HasDerivWithinAt R r (Ici s) s ∧ 0 ≤ r ∧ 0 ≤ x ∧
    e + 2*x^2 ≤ 2*r*√(E s) + 2*M*√(B s)*x

def scalarError (T M b : ℝ) (E R : ℝ → ℝ) := √(E 0 + (M*b)^2/2*T) + R T

theorem Scalar.bound {b : ℝ} (h : Scalar T M B E R)
    (vel : ∀ s ∈ Icc 0 T, √(B s) ≤ b) (ht : t ∈ Icc 0 T) :
    √(E t) ≤ scalarError T M b E R := by
  have estimate : Energy T ((M*b)^2/2) E (fun _ => 0) R := by
    refine ⟨h.cont,h.pos,⟨continuousOn_const,fun _ _ _ _ _ => le_rfl,rfl⟩,h.residual,?_⟩
    intro s hs
    obtain ⟨e,r,x,he,hr,pr,px,row⟩ := h.test s hs
    refine ⟨e,0,r,he,hasDerivWithinAt_const _ _ _,hr,le_rfl,pr,?_⟩
    have bound := mul_le_mul_of_nonneg_right (vel s (Ico_subset_Icc_self hs))
      (mul_nonneg h.multiplier px)
    linarith only [row,bound,sq_nonneg (2*x-M*b)]
  simpa [scalarError] using estimate.bound (by positivity) ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {c : Response H} {q : H} {y ep eu : ℝ}

/-- The scalar launch used by the forward trial. -/
def launch (q : H) := (0.384:ℝ)⁻¹ • q

/-- Endpoint enclosures for the same exact flow. Here q is the trial
reverse trace and y is the trial terminal total scalar reading. -/
structure Endpoints (c : Response H) (q : H) (y ep eu : ℝ) : Prop where
  detector : ‖c.passive - q‖ ≤ ep
  reading : |c.amplitude (launch q) - y| ≤ eu

/-- The reverse test uses the exact detector maximum principle. The
forward squared error U 0 must include any mismatch to the background
plus launch q. No accuracy assumption at a Fourier cutoff is used. -/
theorem endpoints {P U Rp Ru : ℝ → ℝ} (ht : 0 ≤ T) (vel : Energy T 0 B G R)
    (rev : Scalar T 2 (fun s => B (T-s)) P Rp) (fwd : Scalar T M B U Ru)
    (trace : P T = ‖c.passive - q‖^2) (unit : (c.amplitude (launch q) - y)^2 ≤ U T) :
    Endpoints c q y (scalarError T 2 (velocityError T B G R) P Rp)
      (scalarError T M (velocityError T B G R) U Ru) := by
  have last := right_mem_Icc.mpr ht
  constructor
  · have h := rev.bound (b := velocityError T B G R)
      (fun _ hs => velocity vel ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩) last
    rwa [trace,sqrt_sq (norm_nonneg _)] at h
  exact (abs_le_sqrt unit).trans (fwd.bound (fun _ hs => velocity vel hs) last)

/-- To enclose the total scalar at the exact optimum, add the cost of
transporting the difference of launches by the same exact velocity. -/
theorem optimal {opt fixed trial : H} (h : Endpoints c q y ep eu)
    (contract : ‖opt-fixed‖ ≤ ‖launch c.passive - launch q‖)
    (forward : ‖fixed-trial‖ ≤ eu) :
    ‖opt-trial‖ ≤ ep/0.384 + eu := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ fixed _).trans (add_le_add (contract.trans ?_) forward)
  rw [launch,launch,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h.detector (by positivity)

/-- Only the known trial scalar is charged. -/
def trialPrice (c : Response H) (q : H) (y : ℝ) :=
  y - ‖q‖^2 / 0.768 - 0.192*c.spend

theorem price_identity (c : Response H) (q : H) (y : ℝ) :
    price c - trialPrice c q y =
      c.amplitude (launch q) - y + ‖c.passive - q‖^2 / 0.768 := by
  rw [price,value,trialPrice,Response.amplitude,launch,real_inner_smul_right,norm_sub_sq_real]
  ring

theorem Endpoints.price_bounds (h : Endpoints c q y ep eu) :
    price c - trialPrice c q y ∈ Icc (-eu) (eu + ep^2 / 0.768) := by
  rw [price_identity]
  obtain ⟨lo,hi⟩ := abs_le.mp h.reading
  exact ⟨lo.trans (le_add_of_nonneg_right (by positivity)),
    add_le_add hi (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h.detector 2) (by norm_num))⟩

/-- Optimal reading at spend four when the transverse launch fits. -/
def fixedFour (c : Response H) := c.forced + ‖c.passive‖ * √(4-c.spend)

theorem fixedFour_best (fit : c.spend ≤ 4) (active : c.passive ≠ 0) :
    IsGreatest {z | ∃ u, c.energy u = 4 ∧ c.amplitude u = z} (fixedFour c) := by
  have pos := norm_pos_iff.mpr active
  have gap := sub_nonneg.mpr fit
  constructor
  · refine ⟨(√(4-c.spend) / ‖c.passive‖) • c.passive,?_,?_⟩
    · rw [Response.energy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ pos.ne',sq_sqrt gap]
      ring
    rw [Response.amplitude,real_inner_smul_right,real_inner_self_eq_norm_sq,fixedFour]
    field_simp
  rintro _ ⟨u,cost,rfl⟩
  rw [Response.energy] at cost
  rw [Response.amplitude,fixedFour,show 4-c.spend = ‖u‖^2 by linarith only [cost],
    sqrt_sq (norm_nonneg _)]
  exact add_le_add le_rfl (real_inner_le_norm _ _)

omit [InnerProductSpace ℝ H] in
theorem fixedFour_identity (fit : c.spend ≤ 4) :
    price c + 0.768 - fixedFour c =
      (0.384*√(4-c.spend) - ‖c.passive‖)^2 / 0.768 := by
  rw [price,value,fixedFour]
  norm_num only [div_eq_mul_inv]
  linarith only [sq_sqrt (sub_nonneg.mpr fit)]

/-- Interval form of the fixed-spend correction. Both D and d are
bounds on the absolute mismatch of the *trial* trace norm to the
target norm. The lower bound survives when the error is smaller. -/
theorem Endpoints.fixed_bounds {d D : ℝ} (h : Endpoints c q y ep eu) (fit : c.spend ≤ 4)
    (gap : |0.384*√(4-c.spend) - ‖q‖| ∈ Icc d D) :
    price c + 0.768 - fixedFour c ∈ Icc ((max 0 (d-ep))^2 / 0.768) ((D+ep)^2 / 0.768) := by
  have estimate := (abs_norm_sub_norm_le c.passive q).trans h.detector
  have shift := abs_abs_sub_abs_le (0.384*√(4-c.spend) - ‖c.passive‖)
    (0.384*√(4-c.spend) - ‖q‖)
  rw [sub_sub_sub_cancel_left,abs_sub_comm ‖q‖] at shift
  obtain ⟨lo,hi⟩ := abs_le.mp (shift.trans estimate)
  rw [fixedFour_identity fit,← sq_abs (0.384*√(4-c.spend) - ‖c.passive‖)]
  constructor
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
      (max_le (abs_nonneg _) (by linarith only [lo,gap.1])) 2) (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (by linarith only [hi,gap.2]) 2) (by norm_num)

/-- An exact terminal reading and an inaccurate scalar optimizer can
still underestimate the price. Taking q = 0 attains the entire upper
correction even when the forward readout error vanishes. -/
theorem adverse (c : Response H) (active : c.passive ≠ 0) :
    Endpoints c 0 c.forced ‖c.passive‖ 0 ∧
    trialPrice c 0 c.forced < price c ∧
    price c - trialPrice c 0 c.forced = ‖c.passive‖^2 / 0.768 := by
  have eq : price c - trialPrice c 0 c.forced = ‖c.passive‖^2 / 0.768 := by
    simp [price_identity,Response.amplitude,launch]
  refine ⟨⟨by simp,by simp [Response.amplitude,launch]⟩,sub_pos.mp ?_,eq⟩
  rw [eq]
  have := norm_pos_iff.mpr active
  positivity

/-- Finite tolerances for a trial with the forward and reverse clocks
running from 0 to T. The endpoint errors in B, P and U are squared.
Residual tolerances apply to the time integrals of the spatial norms. -/
structure Budget (T M : ℝ) (B G R P Rp U Ru : ℝ → ℝ) : Prop where
  time : T ∈ Icc 0 0.64829497291
  strain : G T ≤ 2
  size : M ≤ 21
  velocityStart : B 0 ≤ 0.000000000001^2
  detectorStart : P 0 = 0
  scalarStart : U 0 ≤ 0.000000000001^2
  velocityResidual : R T ≤ 0.0000000035
  detectorResidual : Rp T ≤ 0.000000001
  scalarResidual : Ru T ≤ 0.0000000046

variable {P Rp U Ru : ℝ → ℝ}

private theorem small_velocity (h : Budget T M B G R P Rp U Ru)
    (vel : Energy T 0 B G R) : velocityError T B G R ∈ Icc 0 0.000000029 := by
  have growth : exp (G T) ≤ 8 := by
    apply (exp_le_exp.mpr h.strain).trans
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add,← sq]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2).trans (by norm_num)
  have seed := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 0.000000000001)).mpr h.velocityStart
  have pos := add_nonneg (sqrt_nonneg (B 0)) (vel.residual.pos (right_mem_Icc.mpr h.time.1))
  exact ⟨mul_nonneg (exp_pos _).le pos,
    (mul_le_mul growth (add_le_add seed h.velocityResidual) pos
      (by norm_num)).trans (by norm_num)⟩

private theorem small_scalar {b m z r a : ℝ} (time : T ∈ Icc 0 0.64829497291)
    (size : M ∈ Icc 0 m) (vel : b ∈ Icc 0 0.000000029) (init : E 0 ≤ z)
    (res : R T ≤ r) (check : z + (m * 0.000000029)^2/2*0.64829497291 ≤ (a-r)^2)
    (room : r ≤ a) : scalarError T M b E R ≤ a := by
  have prod := mul_le_mul size.2 vel.2 vel.1 (size.1.trans size.2)
  have sqb := pow_le_pow_left₀ (mul_nonneg size.1 vel.1) prod 2
  have bound := mul_le_mul (div_le_div_of_nonneg_right sqb (by norm_num : (0:ℝ) ≤ 2))
    time.2 time.1 (by positivity)
  have root := (sqrt_le_left (sub_nonneg.mpr room)).mpr ((add_le_add init bound).trans check)
  exact (add_le_add root res).trans_eq (sub_add_cancel _ _)

theorem Budget.endpoints (h : Budget T M B G R P Rp U Ru) (vel : Energy T 0 B G R)
    (rev : Scalar T 2 (fun s => B (T-s)) P Rp) (fwd : Scalar T M B U Ru)
    (trace : P T = ‖c.passive - q‖^2) (unit : (c.amplitude (launch q) - y)^2 ≤ U T) :
    Endpoints c q y 0.0000001 0.0000005 := by
  have b := small_velocity h vel
  have a := BranchPrice.endpoints h.time.1 vel rev fwd trace unit
  constructor
  · exact a.detector.trans (small_scalar h.time (m := 2) ⟨by norm_num,le_rfl⟩ b
      h.detectorStart.le h.detectorResidual (by norm_num) (by norm_num))
  exact a.reading.trans (small_scalar h.time ⟨fwd.multiplier,h.size⟩ b h.scalarStart
    h.scalarResidual (by norm_num) (by norm_num))

/-- The launch cost uses one squared amplitude per conjugate vector
pair, including the two tilted pairs at negative vertical label. -/
theorem eight_spend :
    (1.71 : ℝ)^2 + 0.53^2 + 0.34^2 + 0.24^2 + 0.12^2 + 0.08^2 + 0.07^2 + 0.025^2 =
      3.404525 ∧ 0.192 * (3.404525 : ℝ) = 0.6536688 := by norm_num

omit [InnerProductSpace ℝ H] in
private theorem trace_gap (spend : c.spend = 3.404525)
    (mass : ‖q‖^2 ∈ Icc 0.08735 0.08736) :
    |0.384*√(4-c.spend) - ‖q‖| ∈ Icc 0.000754 0.0007711 := by
  have qlo : 0.2955503 ≤ ‖q‖ := by
    nlinarith only [mass.1,norm_nonneg q]
  have qhi : ‖q‖ ≤ 0.2955673 := by
    nlinarith only [mass.2]
  have lo : 0.2963213 ≤ 0.384*√(4-c.spend) := by
    rw [spend,← div_le_iff₀' (by norm_num),le_sqrt' (by norm_num)]
    norm_num
  have hi : 0.384*√(4-c.spend) ≤ 0.2963214 := by
    rw [spend,← le_div_iff₀' (by norm_num),sqrt_le_left (by norm_num)]
    norm_num
  rw [abs_of_nonneg (by linarith only [lo,qhi] : 0 ≤ 0.384*√(4-c.spend) - ‖q‖)]
  exact ⟨by linarith only [lo,qhi],by linarith only [hi,qlo]⟩

/-- Conditional on the tests and finite trial enclosures. The intervals
include both signs of the forward reading error, the nonnegative gain
of reoptimization and the cost of imposing spend exactly four. -/
theorem eight_pair (h : Endpoints c q y 0.0000001 0.0000005)
    (spend : c.spend = 3.404525) (mass : ‖q‖^2 ∈ Icc 0.08735 0.08736)
    (trial : trialPrice c q y ∈ Icc 1.676929901 1.676929902) :
    price c ∈ Icc 1.676929401 1.676930403 ∧
    price c + 0.768 - fixedFour c ∈ Icc 0.000000740 0.000000775 ∧
    fixedFour c ∈ Icc 2.444928626 2.444929663 := by
  have gap := h.fixed_bounds (by linarith only [spend]) (trace_gap spend mass)
  rw [max_eq_right (by norm_num)] at gap
  have p := h.price_bounds
  have j : price c ∈ Icc 1.676929401 1.676930403 :=
    ⟨by linarith only [p.1,trial.1],by linarith only [p.2,trial.2]⟩
  have k : price c + 0.768 - fixedFour c ∈ Icc 0.000000740 0.000000775 :=
    ⟨by linarith only [gap.1],by linarith only [gap.2]⟩
  exact ⟨j,k,by linarith only [j.1,k.2],by linarith only [j.2,k.1]⟩

end
end Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Energy.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Energy.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.velocity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.velocity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Scalar.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Scalar.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.endpoints

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.optimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.optimal

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.price_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.price_identity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints.price_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints.price_bounds

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.fixedFour_best' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.fixedFour_best

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.fixedFour_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.fixedFour_identity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints.fixed_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints.fixed_bounds

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.adverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.adverse

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_spend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_spend

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair
