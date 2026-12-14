import Navier.Analysis.ShearJointFourier
import Mathlib.Analysis.Complex.Exponential

/-!
# From signed endpoint matrices to the continuous storage rate

The diagonal diffusion cost is affine in the weight, even on the tail.
Interpolate the quadratic forms on the same field. Only the three heat
factors need a remainder.
-/

namespace Navier.Shear.Joint

open Real Set

set_option autoImplicit false
noncomputable section

def mix (s x y : ℝ) := (1-s)*x + s*y

private theorem heat_error {n a s : ℝ} (hn : n ∈ Icc (0:ℝ) 5) (ha : 0 ≤ a)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |exp (-n*(a+s/64)) - mix s (exp (-n*a)) (exp (-n*(a+1/64)))| ≤ n^2 / 16384 := by
  let x := -n*(a+s/64)
  obtain ⟨sn, su⟩ := hs
  obtain ⟨nn, nu⟩ := hn
  have sp := sub_nonneg.mpr su
  have u := mul_le_mul nu su sn (by norm_num)
  have v := mul_le_mul nu (show 1-s ≤ 1 by linarith) sp (by norm_num)
  have err (z : ℝ) (hz : |z| ≤ 1) :
      |exp (x+z) - exp x - z * exp x| ≤ z^2 := by
    rw [exp_add, show exp x * exp z - exp x - z * exp x =
      exp x * (exp z - 1 - z) by ring, abs_mul, abs_of_pos (exp_pos x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nn) (by positivity)))).trans
        (abs_exp_sub_one_sub_id_le hz)
  have h := err (n*s/64) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have j := err (-(n*(1-s)/64)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  rw [show x + n*s/64 = -n*a by unfold x; ring] at h
  rw [show x + -(n*(1-s)/64) = -n*(a+1/64) by unfold x; ring] at j
  change |exp x - mix _ _ _| ≤ _
  unfold mix
  rw [abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  obtain ⟨jl, ju⟩ := abs_le.mp j
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl sp,
    mul_le_mul_of_nonneg_left hu sp, mul_le_mul_of_nonneg_left jl sn,
    mul_le_mul_of_nonneg_left ju sn, sq_nonneg (n*(2*s-1))]

/-- Coefficients after collecting the three signed heat rates. For unit
energy the individual strain norms give 6, √2 + 6 + 2, and 2. -/
def profile (b c z t : ℝ) :=
  b * exp (-1*t) + c * exp (-2*t) + z * exp (-5*t)

private theorem profile_error {b c z a s E : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : |b| ≤ 6*E) (hc : |c| ≤ 10*E) (hz : |z| ≤ 2*E) :
    profile b c z (a+s/64) ≤
      mix s (profile b c z a) (profile b c z (a+1/64)) + 96/16384*E := by
  have err {n x k : ℝ} (hn : n ∈ Icc (0:ℝ) 5) (hx : |x| ≤ k) :
      x * (exp (-n*(a+s/64)) - mix s (exp (-n*a)) (exp (-n*(a+1/64)))) ≤
      k * (n^2 / 16384) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hx (heat_error hn ha hs) (abs_nonneg _) ((abs_nonneg _).trans hx)
  have e₁ := err (n := 1) (by norm_num) hb
  have e₂ := err (n := 2) (by norm_num) hc
  have e₅ := err (n := 5) (by norm_num) hz
  unfold profile mix
  unfold mix at e₁ e₂ e₅
  linarith only [e₁, e₂, e₅]

/-- Running time slope dp has the opposite sign from the backward slope.
The two matrices reserve 0.17 p for the reference and 0.06 for adjoint
strain, coefficient rounding and interpolation. -/
def OnCell (t p dp L B E : ℝ) : Prop :=
  ∃ (S core : Finset Wave) (U left right f : Wave → Coeff) (a s l r b c z : ℝ),
    Domain f ∧ energy f = E ∧ -dissipation f - stress S U f = L ∧
    0 ≤ a ∧ s ∈ Icc (0:ℝ) 1 ∧ t = a+s/64 ∧ p = mix s l r ∧ dp = 64*(l-r) ∧
    |b| ≤ 6*E ∧ |c| ≤ 10*E ∧ |z| ≤ 2*E ∧ B ≤ profile b c z t + 0.052*E ∧
    profile b c z a ≤ stress S left f + 0.000001*E ∧
    profile b c z (a+1/64) ≤ stress S right f + 0.000001*E ∧
    Certificate S core left U l (dp + 0.17*l + 0.06) ∧
    Certificate S core right U r (dp + 0.17*r + 0.06)

theorem OnCell.bound {t p dp L B E M : ℝ} (h : OnCell t p dp L B E)
    (hp : 0 ≤ p) (hm : M ≤ 0.085*E) :
    B + 2*p*(L + M) + dp*E ≤ 0 := by
  obtain ⟨S, core, U, left, right, f, a, s, l, r, b, c, z, dom, energyEq, rate,
    ha, hs, rfl, price, _, hb, hc, hz, adj, lo, hi, cl, cr⟩ := h
  have j := cl.bound dom
  have k := cr.bound dom
  rw [energyEq, rate] at j k
  have pos : 0 ≤ E := by linarith only [hb, abs_nonneg b]
  have cost := profile_error ha hs hb hc hz
  have ref := mul_le_mul_of_nonneg_left hm hp
  rw [price] at ref ⊢
  unfold mix at cost ref ⊢
  linarith only [adj, cost, pos, ref, mul_le_mul_of_nonneg_left (add_le_add j lo)
    (sub_nonneg.mpr hs.2), mul_le_mul_of_nonneg_left (add_le_add k hi) hs.1]

end
end Navier.Shear.Joint

/-- info: 'Navier.Shear.Joint.OnCell.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.OnCell.bound
