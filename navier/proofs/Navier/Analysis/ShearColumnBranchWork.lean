import Navier.Analysis.ShearColumnLaunchWork

/-!
# Work against an approximate nonvertical reference

Use the detector q for the perturbed velocity, with no exact solve at
the reference launch. The trial fields B, U, p and λ have residuals

    RB = B' - ΔB + Π((B·∇)B)
    RU = U' - ΔU + B·∇U - S
    Rp = -p' - Δp - B·∇p
    Radj = -λ' - Δλ - Π((B·∇)λ - (∇B)ᵀλ + U∇p).

Here Π retains means and S is the maintained profile 12 sin z.
The scalar endpoint and velocity endpoint spaces are H and V.
Their space-time counterparts are X and W. All four use the half
average energy pairing, integrated over physical time for X and W.

Continuous piecewise smooth trials need no knot terms. The hypotheses
below are integrated tests. Instantiation requires the PDE weak balances,
Poincaré for q-p, the actual field products and a full velocity path bound.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The trial velocity launch B₀ may differ from the exact center v.
The source and the initial background represent the same spatial field. -/
structure Trial (H V X W : Type*) where
  v : V
  B₀ : V
  adj₀ : V
  adjT : V
  adjoint : W
  RB : W
  Radj : W
  g : H
  background : H
  U₀ : H
  UT : H
  p₀ : H
  pT : H
  source : X
  p : X
  RU : X
  Rp : X
  gradP : W

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace Trial

variable (c : Trial H V X W)

def launch := c.U₀ - c.background - (0.384:ℝ)⁻¹ • c.p₀

def cost := ⟪c.g,c.UT⟫_ℝ - ‖c.p₀‖^2/0.768 - 0.192*‖c.v‖^2

def gradient := c.adj₀ - (0.384:ℝ) • c.v

/-- Signed correction computed entirely from the trial. -/
def corrected := c.cost + ⟪c.adj₀,c.v-c.B₀⟫_ℝ - ⟪c.adjoint,c.RB⟫_ℝ -
  ⟪c.p₀,c.launch⟫_ℝ - ⟪c.p,c.RU⟫_ℝ

end Trial

/-- The products Z = Uδ and P = pδ use the actual velocity difference
δ = B_full - B, and stress is the signed integral of δ·(δ·∇)λ.
The reverse equations are tested separately, so only the smooth trial
needs energy equality. The orthogonal launch split may include drift. -/
structure Tests (c : Trial H V X W) (full : Response H) (w h : V) where
  δ : W
  δT : V
  Z : W
  P : W
  q : X
  gradQ : W
  stress : ℝ
  split : ⟪w,h⟫_ℝ = 0
  spend : full.spend = ‖c.v+w+h‖^2
  forced : full.forced = ⟪full.passive,c.background⟫_ℝ + ⟪q,c.source⟫_ℝ
  forward : ⟪c.g,c.UT⟫_ℝ - ⟪full.passive,c.U₀⟫_ℝ =
    ⟪q,c.source+c.RU⟫_ℝ - ⟪Z,gradQ⟫_ℝ
  velocity : ⟪c.adjT,δT⟫_ℝ - ⟪c.adj₀,c.v+w+h-c.B₀⟫_ℝ =
    stress - ⟪Z,c.gradP⟫_ℝ - ⟪c.adjoint,c.RB⟫_ℝ - ⟪c.Radj,δ⟫_ℝ
  energy : ‖full.passive‖^2 + 2*‖gradQ‖^2 ≤ ‖c.g‖^2
  trial : ‖c.p₀‖^2 + 2*‖c.gradP‖^2 = ‖c.pT‖^2 + 2*⟪c.Rp,c.p⟫_ℝ
  mixed : ⟪full.passive,c.p₀⟫_ℝ + 2*⟪gradQ,c.gradP⟫_ℝ =
    ⟪c.g,c.pT⟫_ℝ + ⟪c.Rp,q⟫_ℝ + ⟪P,gradQ⟫_ℝ
  skew : ⟪P,c.gradP⟫_ℝ = 0
  poincare : ‖q-c.p‖ ≤ ‖gradQ-c.gradP‖

variable {c : Trial H V X W} {full : Response H} {w h : V}

namespace Tests

variable (e : Tests c full w h)

def first (c : Trial H V X W) (w h : V) :=
  ⟪c.gradient,w⟫_ℝ + ⟪c.gradient,h⟫_ℝ - 0.192*(‖w‖^2+‖h‖^2)

theorem reverse :
    ‖full.passive-c.p₀‖^2 + 2*‖e.gradQ-c.gradP‖^2 ≤
    ‖c.g-c.pT‖^2 - 2*⟪e.P,e.gradQ-c.gradP⟫_ℝ - 2*⟪c.Rp,e.q-c.p⟫_ℝ := by
  simp only [norm_sub_sq_real, inner_sub_right]
  linarith only [e.energy,e.trial,e.mixed,e.skew]

/-- The two tests cancel the full transport against the trial p.
The square restores exactly the scalar optimization at the new launch. -/
theorem balance :
    price full = c.cost + first c w h + e.stress +
      ⟪e.Z,e.gradQ-c.gradP⟫_ℝ + ‖full.passive-c.p₀‖^2/0.768 +
      ⟪c.adj₀,c.v-c.B₀⟫_ℝ - ⟪c.adjoint,c.RB⟫_ℝ -
      ⟪c.adjT,e.δT⟫_ℝ - ⟪c.Radj,e.δ⟫_ℝ - ⟪full.passive,c.launch⟫_ℝ - ⟪e.q,c.RU⟫_ℝ := by
  have vel := e.velocity
  have fwd := e.forward
  simp only [inner_add_right,inner_sub_right] at vel fwd
  simp only [price,value,e.spend,Trial.cost,first,Trial.gradient,Trial.launch,norm_add_sq_real,
    norm_sub_sq_real,inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,e.split]
  norm_num only [div_eq_mul_inv]
  linear_combination e.forced - fwd + vel

end Tests

private theorem optimize {a x y : ℝ} (ha : 0 < a) :
    x*y - a*y^2 ≤ x^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (x-2*a*y)]

private theorem neg_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : -(‖x‖ * ‖y‖) ≤ ⟪x,y⟫_ℝ :=
  (abs_le.mp (abs_real_inner_le_norm x y)).1

namespace Tests

variable (e : Tests c full w h) {a : ℝ}

/-- An arbitrary extra scalar residual r can be combined with the
reverse defect before Cauchy. Only their sum in this formula matters. -/
theorem weighted (ha : 0 < a) (r : X) :
    ⟪e.Z,e.gradQ-c.gradP⟫_ℝ + a/2*‖full.passive-c.p₀‖^2 - ⟪r,e.q-c.p⟫_ℝ ≤
    a/2*‖c.g-c.pT‖^2 + (‖e.Z-a • e.P‖ + ‖r+a • c.Rp‖)^2/(4*a) := by
  have center := real_inner_le_norm (e.Z-a • e.P) (e.gradQ-c.gradP)
  have res := neg_inner (r+a • c.Rp) (e.q-c.p)
  rw [inner_sub_left,real_inner_smul_left] at center
  rw [inner_add_left,real_inner_smul_left] at res
  linarith only [center,res,mul_le_mul_of_nonneg_left e.reverse ha.le,
    mul_le_mul_of_nonneg_left e.poincare (norm_nonneg (r+a • c.Rp)),
    optimize (x := ‖e.Z-a • e.P‖+‖r+a • c.Rp‖) (y := ‖e.gradQ-c.gradP‖) ha]

theorem scalar (weight : 2/0.768 ≤ a) :
    ⟪e.Z,e.gradQ-c.gradP⟫_ℝ + ‖full.passive-c.p₀‖^2/0.768 ≤
    a/2*‖c.g-c.pT‖^2 + (‖e.Z-a • e.P‖ + a*‖c.Rp‖)^2/(4*a) := by
  have ha : 0 < a := by linarith only [weight]
  have bound := e.weighted ha 0
  rw [inner_zero_left,sub_zero,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at bound
  norm_num only [div_eq_mul_inv] at bound weight ⊢
  linarith only [bound,mul_le_mul_of_nonneg_right weight (sq_nonneg ‖full.passive-c.p₀‖)]

/-- Norm version. The two unit caps hold for a contractive reverse
detector on a slab of length at most one. -/
theorem upper (weight : 2/0.768 ≤ a) (trace : ‖full.passive‖ ≤ 1) (path : ‖e.q‖ ≤ 1) :
    price full ≤ c.cost + first c w h + e.stress + a/2*‖c.g-c.pT‖^2 +
      (‖e.Z-a • e.P‖ + a*‖c.Rp‖)^2/(4*a) +
      ‖c.adj₀‖*‖c.v-c.B₀‖ + ‖c.adjoint‖*‖c.RB‖ + ‖c.adjT‖*‖e.δT‖ +
      ‖c.Radj‖*‖e.δ‖ + ‖c.launch‖ + ‖c.RU‖ := by
  rw [e.balance]
  linarith only [e.scalar weight,real_inner_le_norm c.adj₀ (c.v-c.B₀),
    neg_inner c.adjoint c.RB,neg_inner c.adjT e.δT,neg_inner c.Radj e.δ,
    neg_inner full.passive c.launch,neg_inner e.q c.RU,
    mul_le_mul_of_nonneg_right trace (norm_nonneg c.launch),
    mul_le_mul_of_nonneg_right path (norm_nonneg c.RU)]

/-- Signed version. No cap on q is needed. The trial can have a
nonzero launch mismatch in the scalar as well as the velocity. -/
theorem signed (weight : 2/0.768 < a) :
    price full ≤ c.corrected + first c w h + e.stress + a/2*‖c.g-c.pT‖^2 +
      (‖e.Z-a • e.P‖ + ‖c.RU+a • c.Rp‖)^2/(4*a) + ‖c.launch‖^2/(2*a-4/0.768) +
      ‖c.adjT‖*‖e.δT‖ + ‖c.Radj‖*‖e.δ‖ := by
  have ha : 0 < a := by linarith only [weight]
  have gap : 0 < a/2-1/0.768 := by linarith only [weight]
  have start := optimize (x := ‖c.launch‖) (y := ‖full.passive-c.p₀‖) gap
  rw [show 4*(a/2-1/0.768) = 2*a-4/0.768 by ring] at start
  have launch := neg_inner (full.passive-c.p₀) c.launch
  rw [inner_sub_left] at launch
  have cost := e.weighted ha c.RU
  rw [← real_inner_comm c.RU,inner_sub_left] at cost
  rw [e.balance,Trial.corrected]
  norm_num only [div_eq_mul_inv] at start cost ⊢
  linarith only [start,launch,cost,neg_inner c.adjT e.δT,neg_inner c.Radj e.δ]

theorem reverse_norm :
    ‖e.gradQ-c.gradP‖ ≤ ‖e.P‖ + ‖c.Rp‖ + ‖c.g-c.pT‖ := by
  have energy : 2*‖e.gradQ-c.gradP‖^2 ≤ ‖c.g-c.pT‖^2 +
      2*(‖e.P‖+‖c.Rp‖)*‖e.gradQ-c.gradP‖ := by
    linarith only [e.reverse,neg_inner e.P (e.gradQ-c.gradP),neg_inner c.Rp (e.q-c.p),
      mul_le_mul_of_nonneg_left e.poincare (norm_nonneg c.Rp),sq_nonneg ‖full.passive-c.p₀‖]
  by_contra! h
  have gap : ‖c.g-c.pT‖ < ‖e.gradQ-c.gradP‖ := by
    linarith only [h,norm_nonneg e.P,norm_nonneg c.Rp]
  linarith only [energy,mul_lt_mul_of_pos_right h ((norm_nonneg _).trans_lt gap),
    mul_le_mul_of_nonneg_right gap.le (norm_nonneg (c.g-c.pT)),sq_nonneg ‖c.g-c.pT‖]

/-- Lower comparison, including when w and h vanish. The reoptimization
square pays for the scalar launch mismatch without a detector cap. -/
theorem lower :
    c.corrected + first c w h + e.stress -
      (‖e.Z‖+‖c.RU‖)*(‖e.P‖+‖c.Rp‖+‖c.g-c.pT‖) - 0.192*‖c.launch‖^2 -
      ‖c.adjT‖*‖e.δT‖ - ‖c.Radj‖*‖e.δ‖ ≤ price full := by
  have launch := real_inner_le_norm (full.passive-c.p₀) c.launch
  have source := real_inner_le_norm (e.q-c.p) c.RU
  rw [inner_sub_left] at launch source
  rw [e.balance,Trial.corrected]
  norm_num only [div_eq_mul_inv]
  linarith only [launch,source,real_inner_le_norm c.adjT e.δT,real_inner_le_norm c.Radj e.δ,
    sq_nonneg (‖full.passive-c.p₀‖-0.384*‖c.launch‖),neg_inner e.Z (e.gradQ-c.gradP),
    mul_le_mul_of_nonneg_right e.poincare (norm_nonneg c.RU),
    mul_le_mul_of_nonneg_left e.reverse_norm (add_nonneg (norm_nonneg e.Z) (norm_nonneg c.RU))]

end Tests

namespace Heat

/-- Detector component of the zero velocity example. With x = exp(-2T),
the space-time norm of its backward heat solution is m. The maintained
profile is orthogonal to this component. Force the trial total scalar
by an extra -ε times the detector. -/
def mass (x : ℝ) := Real.sqrt ((1-x^2)/4)

def response (x : ℝ) : Response ℝ := ⟨0,0,0,x,le_rfl,by norm_num⟩

def trial (x ε : ℝ) : Trial ℝ ℝ ℝ ℝ where
  v := 0
  B₀ := 0
  adj₀ := 0
  adjT := 0
  adjoint := 0
  RB := 0
  Radj := 0
  g := 1
  background := 0
  U₀ := x/0.384
  UT := x^2/0.384 - ε*(mass x)^2
  p₀ := x
  pT := 1
  source := 0
  p := mass x
  RU := -ε*mass x
  Rp := 0
  gradP := Real.sqrt ((1-x^2)/2)

/-- The obstruction already occurs in the tested identities, including
the exact mixed energy test. All velocity difference products vanish. -/
def tests {x : ℝ} (hx : x^2 < 1) (ε : ℝ) : Tests (trial x ε) (response x) 0 0 where
  δ := 0
  δT := 0
  Z := 0
  P := 0
  q := mass x
  gradQ := Real.sqrt ((1-x^2)/2)
  stress := 0
  split := by simp
  spend := by simp [response,trial]
  forced := by simp [response,trial]
  forward := by simp [response,trial]; ring
  velocity := by simp [trial]
  energy := by
    simp only [response,trial,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (show 0 ≤ (1-x^2)/2 by linarith only [hx])]
    linarith
  trial := by
    simp only [Heat.trial,Real.norm_eq_abs,sq_abs,inner_zero_left,
      Real.sq_sqrt (show 0 ≤ (1-x^2)/2 by linarith only [hx])]
    ring
  mixed := by
    simp only [response,Heat.trial,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,
      inner_zero_left,Real.sq_sqrt (show 0 ≤ (1-x^2)/2 by linarith only [hx])]
    ring
  skew := by simp
  poincare := by simp [Heat.trial]

/-- A quadratic charge on the raw forward residual misses a first
order price error, even at the center. The signed correction is exact. -/
theorem obstruction {x K ε : ℝ} (hx : x^2 < 1) (pos : 0 < ε) (small : K*ε < 1) :
    let c := trial x ε
    let e := tests hx ε
    e.δ = 0 ∧ c.launch = 0 ∧ c.Rp = 0 ∧
      c.cost + K*‖c.RU‖^2 < price (response x) ∧ c.corrected = price (response x) := by
  have mass_pos : 0 < mass x := Real.sqrt_pos.mpr (by linarith only [hx])
  have launch : (trial x ε).launch = 0 := by
    simp [Trial.launch,trial,div_eq_mul_inv,mul_comm]
  refine ⟨rfl,launch,rfl,?_,?_⟩
  · simp only [Trial.cost,trial,price,value,response,Real.norm_eq_abs,sq_abs,Real.inner_apply]
    norm_num only [div_eq_mul_inv]
    linarith only [mul_lt_mul_of_pos_right small (show 0 < ε*(mass x)^2 by positivity)]
  rw [Trial.corrected,launch]
  simp only [Trial.cost,trial,price,value,response,Real.norm_eq_abs,sq_abs,Real.inner_apply]
  ring

end Heat

end
end Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.reverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.reverse

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.balance

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.weighted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.weighted

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.scalar

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.signed

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.reverse_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.reverse_norm

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests.lower

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Heat.tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Heat.tests

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Heat.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Heat.obstruction
