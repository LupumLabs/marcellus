import Navier.Analysis.ShearColumnParity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
#. A mixed drift and phase direction defeats pointwise projection

In the roll convention q'ⱼ = -j²qⱼ + k exp(t) (qⱼ₊₁ - qⱼ₋₁), take
B_z(s,y) = -2 b exp(-s) sin y - d. In reverse time the positive vertical
frequency has translation factor exp(-i d t). Its center pairs with
12 sin z through minus its imaginary part, hence the phase π/2 - d t.
Both velocity terms are H-even and R-odd. Their R projection is zero.

The theorems concern the existing infinite Fourier model, with simultaneous
price and source evaluated on the same solution. No general PDE identification
is assumed in proving the ladder assertions.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k t b d : ℝ}

/-- Sine roll of norm b with vertical drift -d. -/
structure OddRoll (c : Response H) (T b d : ℝ) where
  norm : c.roll = b
  spend : c.spend = b^2 + d^2/2
  ladder : RollLadder c T (exp (-T) * b)
  phase : ∀ s, ladder.phase s = π/2 - d*s

theorem odd_exists (peak : LinearPeak T) (hb : 0 ≤ b) (d : ℝ) :
    ∃ c : Response ℝ, Nonempty (OddRoll c T b d) := by
  obtain ⟨c,hr,hs,p,hp⟩ := realize_roll peak.mem.1 hb
    (le_add_of_nonneg_right (show 0 ≤ d^2/2 by positivity))
    (show Continuous (fun s => π/2 - d*s) by fun_prop)
  exact ⟨c, ⟨⟨hr,hs,p,fun s => congrFun hp s⟩⟩⟩

private theorem primitive_cap (peak : LinearPeak T) (ht : t ∈ Icc 0 T) :
    primitive t ≤ 0.163 * t := by
  have lo : 1.91227756 ≤ exp T := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    linarith only [cancel T, peak.coordinate.2]
  have hi : exp T ≤ 1.91227757 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    linarith only [cancel T, peak.coordinate.1]
  have top : primitive T ≤ 0.163 * T := by
    unfold primitive
    linarith only [hi, peak.time.1, pow_le_pow_left₀ (by norm_num) lo 2,
      mul_le_mul peak.time.2.le (pow_le_pow_left₀ (exp_pos _).le hi 2) (sq_nonneg _)
        (by norm_num)]
  have mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
      exp x * LadderPath.radius x ≤ exp y * LadderPath.radius y := by
    have nn : 0 ≤ LadderPath.radius x := by
      simpa [LadderPath.radius] using radius_mono le_rfl hx
    exact mul_le_mul (exp_le_exp.mpr hy) (radius_mono hx hy) nn (exp_pos _).le
  rcases le_total (exp t * LadderPath.radius t) 0.163 with low|high
  · apply compare (g := fun s => 0.163*s) (right_mem_Icc.mpr ht.1) (by norm_num [primitive])
    intro s hs
    exact ⟨_, _, primitive_d s, (hasDerivAt_id' s).const_mul _, by simpa using (mono hs.1 hs.2).trans low⟩
  have down : 0.163*T - primitive T ≤ 0.163*t - primitive t := by
    apply dec (f := fun s => 0.163*s - primitive s) ht.2
    intro s hs
    exact ⟨_, ((hasDerivAt_id' s).const_mul _).sub (primitive_d s),
      sub_nonpos.mpr (by simpa using high.trans (mono ht.1 hs.1))⟩
  linarith only [down, top]

/-- A cubic lower envelope with positive slope through b = 2.65. -/
theorem cubic_ramp (p : RollLadder c T k) (peak : LinearPeak T)
    (ht : t ∈ Icc 0 T) :
    (0.5229 - 0.07392*c.roll^2) * c.roll * t ≤ p.q 0 t := by
  let l := p.path peak.mem.1
  have kl : 0.5229*c.roll ≤ k := by
    rw [p.coupling]
    exact mul_le_mul_of_nonneg_right (by linarith only [peak.coordinate.1]) c.nonneg
  have kc := pow_le_pow_left₀ l.nonneg (l.k_le peak) 3
  have := l.nonneg
  have y : k*t - 3.17*k^3*primitive t ≤ p.q 0 t := l.y_lower ht
  linarith only [y, mul_le_mul_of_nonneg_left (primitive_cap peak ht)
      (show 0 ≤ k^3 by positivity), mul_le_mul_of_nonneg_right kl ht.1,
    mul_le_mul_of_nonneg_right kc ht.1, mul_nonneg (pow_nonneg c.nonneg 3) ht.1]

/-- The signed center stays uniformly above a linear ramp, even though
all higher sidebands are present. -/
theorem ramp (p : RollLadder c T k) (peak : LinearPeak T) (small : c.roll ≤ 1)
    (ht : t ∈ Icc 0 T) : 0.448 * c.roll * t ≤ p.q 0 t := by
  have h : 0.448 ≤ 0.5229 - 0.07392*c.roll^2 := by
    linarith only [pow_le_one₀ c.nonneg small (n := 2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h c.nonneg) ht.1).trans
    (p.cubic_ramp peak ht)

private theorem sine (peak : LinearPeak T) (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    1.438*b*t ≤ sin (2*b*t) := by
  have hx := mul_nonneg hb.1 ht.1
  have cap : 2*b*t ≤ 1.297 := by
    linarith only [mul_le_mul_of_nonneg_right hb.2 ht.1, ht.2, peak.time.2]
  have pos : 0 ≤ 2*b*t := by linarith only [hx]
  have cut : 2*b*t - (2*b*t)^3/6 ≤ sin (2*b*t) := by
    apply compare (f := fun s => s - s^3/6) (g := sin)
      (right_mem_Icc.mpr pos) (by simp)
    intro s _
    refine ⟨_, _, (hasDerivAt_id' s).sub (((hasDerivAt_id' s).fun_pow 3).div_const 6),
      hasDerivAt_sin s, ?_⟩
    linarith only [one_sub_sq_div_two_le_cos (x := s)]
  linarith only [cut, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos cap 2) pos, hx]

namespace OddRoll

/-- On either coordinate axis the signed source vanishes identically. -/
theorem axis (r : OddRoll c T b d) (peak : LinearPeak T) (h : b = 0 ∨ d = 0) :
    c.forced = 0 ∧ price c ≤ baseline T - 0.169*b^2 - 0.096*d^2 := by
  let p := r.ladder
  have zero (s : ℝ) (hs : s ∈ Icc 0 T) : cos (p.phase s) * p.q 0 s = 0 := by
    rcases h with h|h
    · have cap : |p.q 0 s| ≤ exp (-T)*b*(exp s - 1) := (p.path peak.mem.1).slow hs
      conv_rhs at cap => rw [h, mul_zero, zero_mul]
      rw [abs_nonpos_iff.mp cap, mul_zero]
    have phase : p.phase s = π/2 - d*s := r.phase s
    simp [phase, h]
  have W : p.W T = 0 := by
    have rate (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt p.W 0 s := by
      simpa only [zero s hs, mul_zero] using p.source s hs
    refine le_antisymm ?_ ?_
    · exact (dec (f := p.W) peak.mem.1 (fun s hs => ⟨0,rate s hs,le_rfl⟩)).trans_eq p.start
    have n := dec (f := fun s => -p.W s) peak.mem.1
      (fun s hs => ⟨_, (rate s hs).neg, by simp⟩)
    linarith only [n, p.start]
  have f : c.forced = 0 := by
    rw [p.forced, W, zero T (right_mem_Icc.mpr peak.mem.1)]
    ring
  refine ⟨f, ?_⟩
  have cap := (p.passive_interval peak).2
  rw [r.norm] at cap
  unfold price
  rw [r.spend, f]
  linarith only [cap]

theorem origin (r : OddRoll c T 0 0) (peak : LinearPeak T) : price c = baseline T := by
  have lo := (r.ladder.passive_interval peak).1
  rw [r.norm] at lo
  have h := r.axis peak (Or.inl rfl)
  unfold price at *
  rw [r.spend, h.1]
  linarith only [lo, sq_nonneg (r.ladder.q 0 T), h.2, h.1, r.spend]

/-- The mixed direction wins even after charging the drift, the roll,
and a worst-case loss of passive mass relative to the exact baseline. -/
theorem mixed (r : OddRoll c T b (2*b)) (peak : LinearPeak T) (small : b ≤ 1) :
    1.032*b^2 ≤ c.forced ∧ baseline T + 0.35*b^2 ≤ price c := by
  let p := r.ladder
  have hb : 0 ≤ b := r.norm ▸ c.nonneg
  have signed (s : ℝ) (hs : s ∈ Icc 0 T) :
      2.02*b^2*s^2 ≤ 6*exp (-s)*(cos (p.phase s) * p.q 0 s) := by
    have y := p.ramp peak (r.norm.trans_le small) hs
    rw [r.norm] at y
    have phase : p.phase s = π/2 - (2*b)*s := r.phase s
    rw [phase, cos_pi_div_two_sub]
    have := hs.1
    have low : 0.5229 ≤ exp (-s) :=
      le_trans (by linarith only [peak.coordinate.1]) (exp_le_exp.mpr (neg_le_neg hs.2))
    have a := mul_le_mul (sine peak ⟨hb,small⟩ hs) y (by positivity)
      (by linarith only [sine peak ⟨hb,small⟩ hs, show 0 ≤ 1.438*b*s by positivity])
    linarith only [mul_le_mul low a (by positivity) (exp_pos _).le, sq_nonneg (b*s)]
  have W : 2.02*b^2*T^3/3 ≤ p.W T := by
    apply compare (f := fun s => 2.02*b^2*s^3/3) (right_mem_Icc.mpr peak.mem.1)
      (by simp [p.start])
    intro s hs
    refine ⟨_, _, (((hasDerivAt_id' s).fun_pow 3).const_mul (2.02*b^2)).div_const 3,
      p.source s hs, ?_⟩
    linarith only [signed s hs]
  have tt := right_mem_Icc.mpr peak.mem.1
  have f : 1.032*b^2 ≤ c.forced := by
    rw [p.forced]
    linarith only [W, signed T tt, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) peak.time.1.le 3) (sq_nonneg b),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) peak.time.1.le 2) (sq_nonneg b),
      sq_nonneg b]
  refine ⟨f, ?_⟩
  have lo := (p.passive_interval peak).1
  have y := p.ramp peak (r.norm.trans_le small) tt
  rw [r.norm] at y lo
  have y' : 0.29*b ≤ p.q 0 T := by
    linarith only [y, mul_le_mul_of_nonneg_left peak.time.1.le hb, hb]
  unfold price
  rw [r.spend]
  linarith only [f, lo, pow_le_pow_left₀ (by positivity) y' 2, sq_nonneg b]

end OddRoll

/-- A strict pointwise counterexample in the H-even class at every
scale up to spend three. Both single-coordinate tests have the opposite sign. -/
theorem mixed_witness (peak : LinearPeak T) (hb : b ∈ Ioc (0:ℝ) 1) :
    ∃ o x y z : Response ℝ, Nonempty (OddRoll o T 0 0) ∧
      Nonempty (OddRoll x T b 0) ∧ Nonempty (OddRoll y T 0 (2*b)) ∧
      Nonempty (OddRoll z T b (2*b)) ∧
      price x < price o ∧ price y < price o ∧
      price o + 0.35*b^2 ≤ price z ∧ price o < price z ∧ price z ≤ 1.665 := by
  obtain ⟨o,⟨ro⟩⟩ := odd_exists peak le_rfl 0
  obtain ⟨x,⟨rx⟩⟩ := odd_exists peak hb.1.le 0
  obtain ⟨y,⟨ry⟩⟩ := odd_exists peak le_rfl (2*b)
  obtain ⟨z,⟨rz⟩⟩ := odd_exists peak hb.1.le (2*b)
  have gain := (rz.mixed peak hb.2).2
  have pos := pow_pos hb.1 2
  refine ⟨o,x,y,z,⟨ro⟩,⟨rx⟩,⟨ry⟩,⟨rz⟩,?_⟩
  rw [ro.origin peak]
  refine ⟨?_, ?_, gain, ?_, ?_⟩
  · linarith only [(rx.axis peak (Or.inr rfl)).2, pos]
  · linarith only [(ry.axis peak (Or.inl rfl)).2, pos]
  · linarith only [gain, pos]
  have upper := (rz.ladder.path peak.mem.1).reduced peak
  unfold Response.Reduced at upper
  unfold price
  rw [show (0.768 : ℝ) = 96/125 by norm_num, div_div_eq_mul_div]
  linarith only [upper]

end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.mixed

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.mixed_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.mixed_witness
