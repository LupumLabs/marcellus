import Navier.Analysis.ShearColumnBranchPrice

/-!
# Piecewise residual estimates for a frozen scalar launch

The velocity and both scalar error norms may jump at every knot. Each
piece is tested on squared norm, including where the norm vanishes.
The velocity estimate keeps the future jumps in reserve. The scalar
estimates charge past jumps without damping them. Physical panel indices
always increase from launch to observation, including for the detector.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel

open Real Set Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {h a r t : ℝ} {x f : ℝ → ℝ}

/-- A relative energy test for one piece in its own increasing clock.
The one-sided slope condition also applies without a derivative at a knot. -/
structure Test (h a : ℝ) (f x : ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun s => x s ^ 2) (Icc 0 h)
  pos : ∀ s ∈ Icc 0 h, 0 ≤ x s
  rate : ∀ s ∈ Ico 0 h, ∀ y, 2*x s*(a*x s + f s) < y →
    ∃ᶠ z in 𝓝[>] s, slope (fun u => x u ^ 2) s z < y

/-- The comparison includes growth and damping. The strict perturbation
is applied to the barrier, avoiding division by the unknown error norm. -/
theorem Test.bound (e : Test h a f x) (ha : a ≠ 0) (hr : 0 ≤ r)
    (force : ∀ s ∈ Ico 0 h, f s ≤ r) (ht : t ∈ Icc 0 h) :
    x t ≤ exp (a*t) * x 0 + (exp (a*t)-1)/a * r := by
  let z := fun s => exp (a*s) * x 0 + (exp (a*s)-1)/a * r
  have hx := e.pos 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hz (s : ℝ) (hs : 0 ≤ s) : 0 ≤ z s := by
    have sign : 0 ≤ (exp (a*s)-1)/a := by
      rcases ha.lt_or_gt with n|p
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg n.le hs))) n.le
      exact div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg p.le hs))) p.le
    exact add_nonneg (mul_nonneg (exp_pos _).le hx) (mul_nonneg sign hr)
  have strict (δ : ℝ) (hd : 0 < δ) : x t ≤ z t + δ * exp ((a+1)*t) := by
    let b := fun s => z s + δ * exp ((a+1)*s)
    have pos (s : ℝ) (hs : 0 ≤ s) : 0 < b s :=
      add_pos_of_nonneg_of_pos (hz s hs) (mul_pos hd (exp_pos _))
    have slopeB (s : ℝ) : HasDerivAt (fun u => b u ^ 2)
        (2*b s*(a*b s + r + δ * exp ((a+1)*s))) s := by
      have d := ((hasDerivAt_id' s).const_mul a).exp
      have dd := ((hasDerivAt_id' s).const_mul (a+1)).exp
      refine ((((d.mul_const (x 0)).add (((d.sub_const 1).div_const a).mul_const r)).add
        (dd.const_mul δ)).pow 2).congr_deriv ?_
      simp only [Pi.add_apply,b,z,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      ring
    have start : x 0 ^ 2 ≤ b 0 ^ 2 := by
      apply pow_le_pow_left₀ hx
      simpa [b,z] using hd.le
    have cross (s : ℝ) (hs : s ∈ Ico 0 h) (eq : x s ^ 2 = b s ^ 2) :
        2*x s*(a*x s + f s) < 2*b s*(a*b s + r + δ * exp ((a+1)*s)) := by
      have p := pos s hs.1
      have same := (sq_eq_sq₀ (e.pos s (Ico_subset_Icc_self hs)) p.le).mp eq
      rw [same]
      exact mul_lt_mul_of_pos_left ((add_le_add le_rfl (force s hs)).trans_lt
        (lt_add_of_pos_right _ (by positivity))) (by positivity)
    have comp := image_le_of_liminf_slope_right_lt_deriv_boundary e.cont e.rate
      start slopeB cross ht
    exact (sq_le_sq₀ (e.pos t ht) (pos t ht.1).le).mp comp
  have c : Continuous (fun δ => z t + δ * exp ((a+1)*t)) := by fun_prop
  simpa [z] using ContinuousWithinAt.closure_le (s := Ioi (0:ℝ)) (x := 0)
    (by simp [closure_Ioi]) (continuousWithinAt_const (b := x t))
    c.continuousWithinAt (fun _ hd => strict _ hd)

/-- Each component is the error norm in one equation, or its upper bound. -/
structure Triple (α : Type*) where
  b : α
  p : α
  u : α

/-- Nonnegative strain, gradient and residual caps on one physical piece. -/
structure Caps where
  sigma : ℝ
  gp : ℝ
  gu : ℝ
  rho : Triple ℝ

/-- Use the *same* velocity in the two scalar tests, reversing its
local clock in the detector equation. No velocity Poincaré gain is
required, so a change of mean is allowed. -/
structure Piece (h : ℝ) (k : Caps) (v : Triple (ℝ → ℝ)) : Prop where
  velocity : Test h k.sigma (fun _ => k.rho.b) v.b
  detector : Test h (-1) (fun s => k.gp * v.b (h-s) + k.rho.p) v.p
  scalar : Test h (-1) (fun s => k.gu * v.b s + k.rho.u) v.u

/-- One local comparison. The detector enters at the *right* knot. -/
structure Step (h : ℝ) (k : Caps) (l d : Triple ℝ) : Prop where
  growth : 0 < k.sigma
  gradient : 0 ≤ k.gp ∧ 0 ≤ k.gu
  residual : 0 ≤ k.rho.b ∧ 0 ≤ k.rho.p ∧ 0 ≤ k.rho.u
  velocity : exp (k.sigma*h) * l.b + (exp (k.sigma*h)-1)/k.sigma * k.rho.b ≤ d.b
  detector : exp (-h) * d.p + (1-exp (-h))*(k.gp*d.b + k.rho.p) ≤ l.p
  scalar : exp (-h) * l.u + (1-exp (-h))*(k.gu*d.b + k.rho.u) ≤ d.u

variable {k : Caps} {v : Triple (ℝ → ℝ)} {l d : Triple ℝ} {j : ℝ}

private theorem growing (e : Piece h k v) (s : Step h k l d) (hj : 0 ≤ j)
    (hin : v.b 0 + j ≤ l.b) (ht : t ∈ Icc 0 h) : v.b t + j ≤ d.b := by
  have hg := s.growth
  have p := e.velocity.pos 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have upper := e.velocity.bound hg.ne' s.residual.1 (fun _ _ => le_rfl) ht
  have mono := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hg.le)
  have inc := one_le_exp_iff.mpr (mul_nonneg hg.le ht.1)
  apply le_trans _ s.velocity
  linarith only [upper, mul_le_mul_of_nonneg_right inc hj,
    mul_le_mul_of_nonneg_left hin (exp_pos (k.sigma*h)).le,
    mul_le_mul_of_nonneg_right mono (add_nonneg p hj),
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (sub_le_sub mono (le_refl (1 : ℝ))) hg.le) s.residual.1]

private theorem damping {a₀ a₁ : ℝ} (e : Test h (-1) f x) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (hin : x 0 ≤ a₀ + j) (hr : 0 ≤ r)
    (force : ∀ s ∈ Ico 0 h, f s ≤ r)
    (step : exp (-h)*a₀ + (1-exp (-h))*r ≤ a₁) :
    x h ≤ a₁ + j := by
  have b := e.bound (by norm_num) hr force (right_mem_Icc.mpr hh)
  rw [neg_one_mul,div_neg,div_one] at b
  linarith only [b,step,mul_le_mul_of_nonneg_left hin (exp_pos (-h)).le,
    mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hh)) hj]

variable {n : ℕ} {V : ℕ → Triple (ℝ → ℝ)} {K : ℕ → Caps} {Z : ℕ → Triple ℝ}

/-- Cumulative absolute changes of the three norms at the first i seams.
By the reverse triangle inequality a jump of the trial field bounds
the corresponding change of norm against a continuous exact field. -/
def jumps (h : ℝ) (V : ℕ → Triple (ℝ → ℝ)) (i : ℕ) : Triple ℝ :=
  ⟨∑ m ∈ Finset.range i, |(V (m+1)).b 0 - (V m).b h|,
   ∑ m ∈ Finset.range i, |(V m).p 0 - (V (m+1)).p h|,
   ∑ m ∈ Finset.range i, |(V (m+1)).u 0 - (V m).u h|⟩

/-- There are n interior seams and n+1 panels. Inputs are the kinetic
distance plus launch defect, terminal detector defect and scalar launch
defect, each increased by the appropriate total jump. -/
structure Chain (n : ℕ) (h : ℝ) (K : ℕ → Caps) (V : ℕ → Triple (ℝ → ℝ))
    (I : Triple ℝ) : Prop where
  length : 0 ≤ h
  tests : ∀ i ≤ n, Piece h (K i) (V i)
  kinetic : (V 0).b 0 + (jumps h V n).b ≤ I.b
  terminal : (V n).p 0 + (jumps h V n).p ≤ I.p
  launch : (V 0).u 0 + (jumps h V n).u ≤ I.u

structure Envelope (n : ℕ) (h : ℝ) (K : ℕ → Caps) (Z : ℕ → Triple ℝ)
    (I : Triple ℝ) : Prop where
  step : ∀ i ≤ n, Step h (K i) (Z i) (Z (i+1))
  kinetic : I.b ≤ (Z 0).b
  terminal : 0 ≤ (Z (n+1)).p
  launch : 0 ≤ (Z 0).u

variable {I : Triple ℝ}

theorem Chain.velocity (e : Chain n h K V I) (a : Envelope n h K Z I)
    (i : ℕ) (hi : i ≤ n) (ht : t ∈ Icc 0 h) : (V i).b t ≤ (Z (i+1)).b := by
  let rem := fun m => (jumps h V n).b - (jumps h V m).b
  have pos (m : ℕ) (hm : m ≤ n) : 0 ≤ rem m :=
    sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun _ _ _ => abs_nonneg _))
  have charge : (V i).b 0 + rem i ≤ (Z i).b := by
    induction i with
    | zero => simpa [rem,jumps] using e.kinetic.trans a.kinetic
    | succ m ih =>
      have hm := Nat.le_of_succ_le hi
      have prev := growing (e.tests m hm) (a.step m hm) (pos m hm)
        (ih hm) (right_mem_Icc.mpr e.length)
      have delta : rem (m+1) = rem m - |(V (m+1)).b 0 - (V m).b h| := by
        simp [rem,jumps,Finset.sum_range_succ,sub_sub]
      rw [delta]
      linarith only [prev, le_abs_self ((V (m+1)).b 0 - (V m).b h)]
  exact (le_add_of_nonneg_right (pos i hi)).trans
    (growing (e.tests i hi) (a.step i hi) (pos i hi) charge ht)

theorem Chain.scalar (e : Chain n h K V I) (a : Envelope n h K Z I) :
    (V n).u h ≤ (Z (n+1)).u + I.u := by
  let paid := fun i => (V 0).u 0 + (jumps h V i).u
  have pos := (e.tests 0 (Nat.zero_le _)).scalar.pos 0 (left_mem_Icc.mpr e.length)
  have step (i : ℕ) (hi : i ≤ n) (start : (V i).u 0 ≤ (Z i).u + paid i) :
      (V i).u h ≤ (Z (i+1)).u + paid i := by
    have b := ((e.tests i hi).velocity.pos 0 (left_mem_Icc.mpr e.length)).trans
      (e.velocity a i hi (left_mem_Icc.mpr e.length))
    have s := a.step i hi
    exact damping (e.tests i hi).scalar e.length
      (add_nonneg pos (by simp only [jumps]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)) start
      (add_nonneg (mul_nonneg s.gradient.2 b) s.residual.2.2)
      (fun _ hs => add_le_add (mul_le_mul_of_nonneg_left
        (e.velocity a i hi (Ico_subset_Icc_self hs)) s.gradient.2) le_rfl) s.scalar
  have exit (i : ℕ) (hi : i ≤ n) : (V i).u h ≤ (Z (i+1)).u + paid i := by
    induction i with
    | zero =>
      apply step 0 hi
      simpa [paid,jumps] using add_le_add_left a.launch ((V 0).u 0)
    | succ m ih =>
      apply step (m+1) hi
      have prev := ih (Nat.le_of_succ_le hi)
      simp only [paid,jumps,Finset.sum_range_succ] at prev ⊢
      linarith only [prev, le_abs_self ((V (m+1)).u 0 - (V m).u h)]
  exact (exit n le_rfl).trans (add_le_add le_rfl e.launch)

theorem Chain.detector (e : Chain n h K V I) (a : Envelope n h K Z I) :
    (V 0).p h ≤ (Z 0).p + I.p := by
  let paid := fun i => (V n).p 0 + ((jumps h V n).p - (jumps h V i).p)
  have pos (i : ℕ) (hi : i ≤ n) : 0 ≤ paid i :=
    add_nonneg ((e.tests n le_rfl).detector.pos 0 (left_mem_Icc.mpr e.length))
      (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun _ _ _ => abs_nonneg _)))
  have step (i : ℕ) (hi : i ≤ n) (start : (V i).p 0 ≤ (Z (i+1)).p + paid i) :
      (V i).p h ≤ (Z i).p + paid i := by
    have b := ((e.tests i hi).velocity.pos 0 (left_mem_Icc.mpr e.length)).trans
      (e.velocity a i hi (left_mem_Icc.mpr e.length))
    have s := a.step i hi
    exact damping (e.tests i hi).detector e.length (pos i hi) start
      (add_nonneg (mul_nonneg s.gradient.1 b) s.residual.2.1)
      (fun _ hs => add_le_add (mul_le_mul_of_nonneg_left
        (e.velocity a i hi ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩) s.gradient.1) le_rfl)
      s.detector
  have exit (i : ℕ) (hi : i ≤ n) : (V i).p h ≤ (Z i).p + paid i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      apply step n le_rfl
      simpa [paid] using add_le_add_left a.terminal ((V n).p 0)
    | of_succ i hi ih =>
      apply step i hi.le
      simp only [paid,jumps,Finset.sum_range_succ] at ih ⊢
      linarith only [ih, le_abs_self ((V i).p 0 - (V (i+1)).p h)]
  refine (exit 0 (Nat.zero_le _)).trans (add_le_add le_rfl ?_)
  simpa [paid,jumps] using e.terminal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {c : Response H} {q : H} {y : ℝ}

/-- The trial detector trace q is used both for the scalar launch and
for the terminal price. Only the forward error enters linearly. -/
theorem Chain.endpoints (e : Chain n h K V I) (a : Envelope n h K Z I)
    (trace : ‖c.passive - q‖ ≤ (V 0).p h)
    (unit : |c.amplitude (BranchPrice.launch q) - y| ≤ (V n).u h) :
    Endpoints c q y ((Z 0).p + I.p) ((Z (n+1)).u + I.u) :=
  ⟨trace.trans (e.detector a), unit.trans (e.scalar a)⟩

/-- The last jump cannot be given the damping of all panels. Two equal
panels, zero forcing and a unit jump at the seam attain this discrepancy
with exact scalar decay, in either increasing clock. -/
theorem late_jump (hh : 0 < h) :
    ∃ x y : ℝ → ℝ, Test h (-1) (fun _ => 0) x ∧ Test h (-1) (fun _ => 0) y ∧
      x 0 = 0 ∧ |y 0 - x h| = 1 ∧ exp (-(h+h)) < y h := by
  refine ⟨fun _ => 0, fun s => exp (-s), ⟨continuousOn_const,fun _ _ => le_rfl,?_⟩,
    ⟨by fun_prop,fun _ _ => (exp_pos _).le,?_⟩,rfl,by simp,exp_lt_exp.mpr (by linarith)⟩
  · intro s _ z hz
    exact (hasDerivWithinAt_const s (Ici s) ((0:ℝ)^2)).liminf_right_slope_le (by simpa using hz)
  intro s _ z hz
  apply ((hasDerivAt_id' s).neg.exp.pow 2).hasDerivWithinAt.liminf_right_slope_le
  norm_num
  linarith only [hz]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Test.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Test.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.velocity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.velocity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.scalar

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.detector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.detector

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain.endpoints

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.late_jump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.late_jump
