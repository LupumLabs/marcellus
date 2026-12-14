import Navier.QuadraticShearReturn
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# signed reduction at the positive endpoint

Index `i` stores physical site `i+1`, so the first exterior equation is row zero.
The input is prescribed on the retained endpoint. The weak return negates the
incoming action there. Existence of the coupled physical solution is separate.
-/

namespace Navier.MixedShearReturn

open Filter Topology

noncomputable section

def mass (s : ℝ) (i : ℕ) : ℝ := s + (i + 1 : ℝ) ^ 2

/-- The scalar adjoint test before insertion of the alternating sign. -/
def Test (s c : ℝ) (v : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ (∀ i, v i = mass s (i + 1) / c * v (i + 1) + v (i + 2)) ∧
    Tendsto v atTop (𝓝 0)

/-- Rational-coordinate equations with `s = a²+b²`, `c = Aa/2`, `r = b/a`.
The common constant factor `s` is dropped from both weak energy sums. -/
structure Arm (s c r : ℝ) (f g : ℕ → ℝ) : Prop where
  left : f 0 = 0
  right : g 0 = 1
  first : ∀ i, mass s (i + 1) * f (i + 1) + c * (f i - f (i + 2)) +
    c * r * (g i + g (i + 2)) = 0
  second : ∀ i, mass s (i + 1) ^ 2 * g (i + 1) +
    c * ((mass s i - 1) * g i - (mass s (i + 2) - 1) * g (i + 2)) = 0
  weakF : Summable fun i => mass s i * f i ^ 2
  weakG : Summable fun i => mass s i ^ 2 * g i ^ 2

def demod (x : ℕ → ℝ) (i : ℕ) := (-1 : ℝ) ^ i * x i

def D (s c : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  mass s (i + 1) / c * x (i + 1) - x i + x (i + 2)

/-- Subtract the site-dependent particular solution of the frozen model. -/
def U (r : ℝ) (f g : ℕ → ℝ) (i : ℕ) := demod f i - r * i * demod g i

def weight (s : ℝ) (i : ℕ) := 2 * (i + 2 : ℝ) * (i + 1 : ℝ) / mass s (i + 1)

def mixedTerm (s : ℝ) (v g : ℕ → ℝ) (i : ℕ) :=
  (-1 : ℝ) ^ i * weight s i * v (i + 1) * (demod g i + demod g (i + 2))

/-- Entry of the return `B H⁻¹ C`, in weak isometric coordinates. -/
def weakReturn (s c r : ℝ) (f g : ℕ → ℝ) :=
  -((-c * f 1 + c * r * g 1) / mass s 0) / Real.sqrt (mass s 0)

variable {s c r : ℝ} {v f g x : ℕ → ℝ}

private theorem mass_ge (hs : 0 < s) (i : ℕ) : 1 ≤ mass s i := by
  unfold mass
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- The weak Gram factors on the outgoing and incoming ports cancel once. -/
theorem weak_normalization (hs : 0 < s) (c r : ℝ) (f g : ℕ → ℝ) :
    Real.sqrt (s * mass s 0) * (-((-c * f 1 + c * r * g 1) / mass s 0)) /
      (Real.sqrt s * mass s 0) = weakReturn s c r f g := by
  have hm := zero_lt_one.trans_le (mass_ge hs 0)
  have hs' := Real.sqrt_pos.2 hs
  have hm' := Real.sqrt_pos.2 hm
  rw [Real.sqrt_mul hs.le, weakReturn]
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

theorem Arm.first_demod (h : Arm s c r f g) (hc : 0 < c) (i : ℕ) :
    D s c (demod f) i = r * (demod g i + demod g (i + 2)) := by
  simp only [D, demod, pow_succ]
  field_simp
  linear_combination -h.first i

theorem Arm.second_demod (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (i : ℕ) :
    D s c (demod g) i = -(2 * (i + 2 : ℝ) / mass s (i + 1)) *
      (demod g i + demod g (i + 2)) := by
  have hm := zero_lt_one.trans_le (mass_ge hs (i + 1))
  simp only [D, demod, pow_succ]
  field_simp
  have he := h.second i
  unfold mass at he ⊢
  push_cast at he ⊢
  linear_combination -he

/-- The residual weight comes from the second channel, before taking magnitudes. -/
theorem Arm.subtraction (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (i : ℕ) :
    D s c (U r f g) i = r * weight s i * (demod g i + demod g (i + 2)) := by
  have hf := h.first_demod hc i
  have hg := h.second_demod hs hc i
  unfold D at hf hg ⊢
  unfold U weight
  push_cast
  linear_combination hf - r * (i + 1 : ℝ) * hg

private def edge (v x : ℕ → ℝ) (i : ℕ) :=
  (-1 : ℝ) ^ i * (v i * x (i + 1) - v (i + 1) * x i)

private theorem drop (hv : Test s c v) (x : ℕ → ℝ) (i : ℕ) :
    (-1 : ℝ) ^ i * v (i + 1) * D s c x i = edge v x i - edge v x (i + 1) := by
  unfold edge D
  rw [pow_succ, hv.2.1 i]
  ring

/-- Both endpoints survive for arbitrary boundary data and every cut. -/
theorem green_finite (hv : Test s c v) (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * v (i + 1) * D s c x i =
      x 1 - v 1 * x 0 - (-1 : ℝ) ^ n * (v n * x (n + 1) - v (n + 1) * x n) := by
  simp_rw [drop hv, Finset.sum_range_sub']
  simp [edge, hv.1]

theorem unique_test (hs : 0 < s) (hc : 0 < c) : ∃! v, Test s c v := by
  have he (i : ℕ) : mass s (i + 1) = s + (i + 2 : ℝ) ^ 2 := by
    unfold mass
    push_cast
    ring
  simpa only [Test, he] using QuadraticShearReturn.unique_site_one_response hs hc

private theorem test_lower (hs : 0 < s) (hc : 0 < c) (i : ℕ) :
    1 / c ≤ mass s (i + 1) / c :=
  div_le_div_of_nonneg_right (mass_ge hs _) hc.le

private theorem test_sq (hs : 0 < s) (hc : 0 < c) (hv : Test s c v) :
    Summable fun i => v i ^ 2 :=
  QuadraticShearReturn.summable_sq_of_lower_bound (by positivity) (test_lower hs hc) hv

private theorem edge_sum (hv : Summable fun i => v i ^ 2) (hx : Summable fun i => x i ^ 2) :
    Summable (edge v x) := by
  have hv' := (summable_nat_add_iff 1).mpr hv
  have hx' := (summable_nat_add_iff 1).mpr hx
  refine .of_norm_bounded ((hv.add hx').add (hv'.add hx)) (fun i => ?_)
  rw [Real.norm_eq_abs, edge, abs_mul, abs_neg_one_pow, one_mul]
  apply (abs_sub _ _).trans
  have bound (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  exact add_le_add (bound _ _) (bound _ _)

/-- Square summability controls the absolute series and the far endpoint. -/
theorem green (hs : 0 < s) (hc : 0 < c) (hv : Test s c v)
    (hx : Summable fun i => x i ^ 2) :
    HasSum (fun i => (-1 : ℝ) ^ i * v (i + 1) * D s c x i) (x 1 - v 1 * x 0) := by
  have hp := edge_sum (test_sq hs hc hv) hx
  have ht := (hp.sub ((summable_nat_add_iff 1).mpr hp)).hasSum
  simp_rw [drop hv]
  suffices (∑' i, (edge v x i - edge v x (i + 1))) = x 1 - v 1 * x 0 by
    rw [← this]
    exact ht
  have hl := ht.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at hl
  have he := (tendsto_const_nhds (x := edge v x 0)).sub hp.tendsto_atTop_zero
  rw [sub_zero] at he
  simpa [edge, hv.1] using tendsto_nhds_unique hl he

private theorem demod_sq (x : ℕ → ℝ) (i : ℕ) : demod x i ^ 2 = x i ^ 2 := by
  rw [demod, mul_pow, ← pow_mul, mul_comm i, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The second channel uses the boundary factor `m₁ - 1 = s`. -/
def W (s : ℝ) (g : ℕ → ℝ) (i : ℕ) := (mass s i - 1) * demod g i / s

def rationalDiagonal (s c : ℝ) (i : ℕ) :=
  mass s (i + 1) ^ 2 / (c * (mass s (i + 1) - 1))

private theorem mass_sub_pos (hs : 0 < s) (i : ℕ) : 0 < mass s i - 1 := by
  unfold mass
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- The unbounded change of variables is legitimate on the weak domain. -/
theorem Arm.summable_W (h : Arm s c r f g) (hs : 0 < s) :
    Summable fun i => W s g i ^ 2 := by
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (h.weakG.div_const (s ^ 2))
  rw [W, div_pow, mul_pow, demod_sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith [mass_ge hs i]) (sq_nonneg _)) (sq_nonneg _)

theorem Arm.rational_response (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) :
    QuadraticShearReturn.ResponseFor (rationalDiagonal s c) (W s g) := by
  refine ⟨by simp [W, mass, demod, h.right, hs.ne'], ?_, ?_⟩
  · intro i
    have hm := mass_sub_pos hs (i + 1)
    simp only [rationalDiagonal, W, demod, pow_succ]
    field_simp
    linear_combination h.second i
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero]
      using (h.summable_W hs).tendsto_atTop_zero.sqrt

theorem Arm.positive_demod (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (i : ℕ) :
    0 < demod g i := by
  have lower (j : ℕ) : 1 / c ≤ rationalDiagonal s c j := by
    have hm := mass_sub_pos hs (j + 1)
    unfold rationalDiagonal
    field_simp
    nlinarith
  have hp := QuadraticShearReturn.positive_of_lower_bound (by positivity) lower
    (h.rational_response hs hc) i
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hs).mp hp) (mass_sub_pos hs i).le

/-- Removing the adjoint sign leaves a strictly positive amplitude. -/
theorem Arm.alternating (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c)
    (hv : Test s c v) (i : ℕ) : 0 < (-1 : ℝ) ^ i * mixedTerm s v g i := by
  have hp := QuadraticShearReturn.positive_of_lower_bound (by positivity) (test_lower hs hc)
    (v := v) hv (i + 1)
  have hw : 0 < weight s i := by unfold weight mass; positivity
  have hg := add_pos (h.positive_demod hs hc i) (h.positive_demod hs hc (i + 2))
  rw [mixedTerm, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← sq, ← pow_mul, mul_comm i,
    pow_mul, neg_one_sq, one_pow, one_mul]
  exact mul_pos (mul_pos hw hp) hg

/-- Multiplication by the site index is paid for by the second weak weight. -/
theorem Arm.weak_U (h : Arm s c r f g) (hs : 0 < s) :
    Summable fun i => mass s i * U r f g i ^ 2 := by
  refine .of_nonneg_of_le (fun i => by unfold mass; positivity) (fun i => ?_)
    ((h.weakF.add (h.weakG.mul_left (r ^ 2))).mul_left 2)
  have hm := zero_lt_one.trans_le (mass_ge hs i)
  have hi : (i : ℝ) ^ 2 ≤ mass s i := by unfold mass; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hb := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ r ^ 2 * mass s i * g i ^ 2 by positivity)
  have he := mul_nonneg hm.le (sq_nonneg (demod f i + r * i * demod g i))
  unfold U
  rw [sub_sq, mul_pow, demod_sq, demod_sq]
  rw [add_sq, mul_pow, demod_sq, demod_sq] at he
  linarith only [hb, he]

private theorem unweight (hs : 0 < s) (hx : Summable fun i => mass s i * x i ^ 2) :
    Summable fun i => x i ^ 2 :=
  .of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => le_mul_of_one_le_left (sq_nonneg _) (mass_ge hs i)) hx

/-- Before subtraction the measured amplitude is the full neighbor sum. -/
theorem Arm.first_sum (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (hv : Test s c v) :
    HasSum (fun i => (-1 : ℝ) ^ i * v (i + 1) *
      (r * (demod g i + demod g (i + 2)))) (demod f 1) := by
  have ha : Summable fun i => demod f i ^ 2 := by
    simp_rw [demod_sq]
    exact unweight hs h.weakF
  have ha' := green hs hc hv ha
  simp_rw [h.first_demod hc, show demod f 0 = 0 by simp [demod, h.left], mul_zero, sub_zero] at ha'
  exact ha'

/-- Signed series for the remaining mixed amplitude. -/
theorem Arm.signed_sum (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (hv : Test s c v) :
    HasSum (fun i => r * mixedTerm s v g i) (U r f g 1) := by
  have ha := green hs hc hv (unweight hs (h.weak_U hs))
  have he (i : ℕ) : (-1 : ℝ) ^ i * v (i + 1) * D s c (U r f g) i =
      r * mixedTerm s v g i := by
    rw [h.subtraction hs hc, mixedTerm]
    ring
  simp_rw [he, show U r f g 0 = 0 by simp [U, demod, h.left], mul_zero, sub_zero] at ha
  exact ha

/-- For nonzero coupling the unscaled signed series is absolutely summable. -/
theorem Arm.mixed_sum (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c)
    (hv : Test s c v) (hr : r ≠ 0) :
    HasSum (mixedTerm s v g) (U r f g 1 / r) := by
  simpa only [← mul_assoc, inv_mul_cancel₀ hr, one_mul, div_eq_inv_mul]
    using (h.signed_sum hs hc hv).mul_left r⁻¹

/-- The minus sign converts prescribed data to the returned entry. -/
theorem Arm.signed_return (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (hv : Test s c v) :
    weakReturn s c r f g = -(c * r) / (mass s 0 * Real.sqrt (mass s 0)) *
      ∑' i, mixedTerm s v g i := by
  have he := (h.signed_sum hs hc hv).tsum_eq
  rw [tsum_mul_left] at he
  calc
    _ = -c / (mass s 0 * Real.sqrt (mass s 0)) * U r f g 1 := by
      simp [weakReturn, U, demod]
      ring
    _ = _ := by rw [← he]; ring

/-- Freezing both channels to the same diagonal would give `U = 0`.
The true residual is already nonzero in the first exterior row. -/
theorem Arm.not_frozen (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) (hr : r ≠ 0) :
    D s c (U r f g) 0 ≠ 0 := by
  rw [h.subtraction hs hc]
  have hw : 0 < weight s 0 := by unfold weight mass; positivity
  exact mul_ne_zero (mul_ne_zero hr hw.ne')
    (add_pos (h.positive_demod hs hc 0) (h.positive_demod hs hc 2)).ne'

end

end Navier.MixedShearReturn

/-- info: 'Navier.MixedShearReturn.unique_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.unique_test

/-- info: 'Navier.MixedShearReturn.green_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.green_finite

/-- info: 'Navier.MixedShearReturn.green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.green

/-- info: 'Navier.MixedShearReturn.Arm.rational_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.rational_response

/-- info: 'Navier.MixedShearReturn.Arm.alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.alternating

/-- info: 'Navier.MixedShearReturn.Arm.signed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.signed_return

/-- info: 'Navier.MixedShearReturn.Arm.not_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.not_frozen

/-- info: 'Navier.MixedShearReturn.weak_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.weak_normalization

/-- info: 'Navier.MixedShearReturn.Arm.mixed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.mixed_sum
