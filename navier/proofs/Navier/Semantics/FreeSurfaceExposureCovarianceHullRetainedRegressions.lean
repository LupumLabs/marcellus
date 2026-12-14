import Navier.Semantics.FreeSurfaceExposureCovarianceHullRetained
import Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions

/-! Ladder D14 and D15: with `V`, the exact ends are not the free ends cut by the joint ends
of the two-stage box. Lower instance: `A = [0, 1/2]`, `B = [0, 1]`, `C = D = {1}`, `V = 5/2`;
the cut gives `11/10`, the exact minimum is `(267 - 15√70)/121` at `b = (2 + √70)/11`. Upper
instance: `A = [-1, 0]`, `B = [0, 1]`, `C = [-1/2, 0]`, `D = {1/2}`, `V = 3`; the cut gives
`√2`, the exact maximum is `√6/2 + 1/8` at `b = √6/4`. Both extremizers are interior and the
values irrational. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions

open Set FreeSurfaceExposureCovariance FreeSurfaceExposureCovarianceHull
  FreeSurfaceExposureCovarianceHullRegressions
open FreeSurfaceExposureCovarianceHull.Witness

set_option autoImplicit false

noncomputable section

theorem not_isSquare_70 : ¬ IsSquare (70 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 9 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_6 : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem irrational_sqrt_70 : Irrational (Real.sqrt 70) := irrational_sqrt_ofNat_iff.mpr not_isSquare_70

theorem irrational_sqrt_6 : Irrational (Real.sqrt 6) := irrational_sqrt_ofNat_iff.mpr not_isSquare_6

/-! ### D14: the lower end -/

def d14Witness : Witness := ⟨0, 1 / 2, 0, 1, 1, 1, 1, 1⟩

def d14Star : ℝ := (2 + Real.sqrt 70) / 11

def d14Min : ℝ := (267 - 15 * Real.sqrt 70) / 121

theorem sqrt_70_bounds : Real.sqrt 70 ^ 2 = 70 ∧ 83 / 10 < Real.sqrt 70 ∧ Real.sqrt 70 < 84 / 10 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 70)
  have h0 := Real.sqrt_nonneg 70
  exact ⟨h, by nlinarith, by nlinarith⟩

theorem d14_nondegenerate : d14Witness.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d14Witness, Witness.bNear]

theorem d14_freeLower : d14Witness.freeLower = 1 := by
  refine freeLower_eq_of d14_nondegenerate ?_ (a := 1 / 2) (b := 1) (c := 1) (d := 1)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d14Witness]) (by norm_num [change])
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
  simp only [d14Witness, mem_Icc] at ha hb hc hd
  have hc0 : c = 1 := le_antisymm hc.2 hc.1
  have hd0 : d = 1 := le_antisymm hd.2 hd.1
  subst hc0 hd0
  unfold change
  nlinarith [mul_nonneg ha.1 hb.1, mul_nonneg (by linarith [ha.2] : 0 ≤ 1 / 2 - a) hb.1]

theorem d14_stage : d14Witness.stageBox.crossLower = 1 / 2 ∧ d14Witness.stageBox.crossUpper = 1 ∧
    d14Witness.stageBox.omittedLower = 0 ∧ d14Witness.stageBox.omittedUpper = 1 := by
  norm_num [Witness.stageBox, d14Witness, MomentBox.crossLower, MomentBox.crossUpper,
    MomentBox.omittedLower, MomentBox.omittedUpper, productLower, productUpper, squareLower,
    squareUpper, max_def, min_def]

theorem d14_joint : jointLower (5 / 2) (1 / 2) 1 0 1 = 11 / 10 := by
  have hs : jointStar (5 / 2) (1 / 2) 1 0 1 = 1 / 10 := by
    norm_num [jointStar, jointFloor, jointTurn, max_def, min_def]
  have hr : Real.sqrt (5 / 2 * (1 / 10)) = 1 / 2 := by
    rw [show (5 / 2 : ℝ) * (1 / 10) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [jointLower, hs, jointG, hr]
  norm_num [max_def]

/-- The cut of the free hull by the two-stage joint hull gives `11/10`. -/
theorem d14_intersect : d14Witness.intersectLower (5 / 2) = 11 / 10 := by
  obtain ⟨h1, h2, h3, h4⟩ := d14_stage
  rw [intersectLower, h1, h2, h3, h4, d14_joint, d14_freeLower]
  norm_num

theorem d14_lower_bound : ∀ x ∈ d14Witness.rangeV (5 / 2), d14Min ≤ x := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩, rfl⟩
  simp only [d14Witness, mem_Icc] at ha hb hc hd
  have hc0 : c = 1 := le_antisymm hc.2 hc.1
  have hd0 : d = 1 := le_antisymm hd.2 hd.1
  subst hc0 hd0
  obtain ⟨hs, hs1, hs2⟩ := sqrt_70_bounds
  have ht := hadm.omitted
  have hcs := hadm.cauchySchwarz
  have hm : 1 - b / 2 ≤ 1 - a * b := by nlinarith [mul_le_mul_of_nonneg_right ha.2 hb.1]
  have hm0 : 0 ≤ 1 - b / 2 := by linarith [hb.2]
  have hsq : (1 - b / 2) ^ 2 ≤ 5 / 2 * (1 - b ^ 2) := by
    have h1 : (1 - b / 2) ^ 2 ≤ (1 - a * b) ^ 2 := pow_le_pow_left₀ hm0 hm 2
    have h2 : v * (1 - b ^ 2) ≤ 5 / 2 * (1 - b ^ 2) := mul_le_mul_of_nonneg_right hv ht
    linarith
  have hbs : b ≤ d14Star := by
    unfold d14Star
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (by linarith : 0 < b - (2 + Real.sqrt 70) / 11)
      (by linarith : 0 < b - (2 - Real.sqrt 70) / 11)]
  have hmin : d14Min = 3 - d14Star - d14Star ^ 2 := by
    unfold d14Min d14Star; linear_combination (1 / 121) * hs
  rw [hmin]
  have hstar0 : 0 ≤ d14Star := by unfold d14Star; positivity
  unfold change
  nlinarith [mul_nonneg (sub_nonneg.mpr hbs) (by linarith [hb.1] : 0 ≤ 1 + b + d14Star)]

/-- D14 exact: the minimum with `V = 5/2` is `(267 - 15√70)/121`, at an interior irrational `b`. -/
theorem d14_exact : IsLeast (d14Witness.rangeV (5 / 2)) d14Min := by
  refine ⟨?_, d14_lower_bound⟩
  obtain ⟨hs, hs1, hs2⟩ := sqrt_70_bounds
  have hq : 11 * d14Star ^ 2 - 4 * d14Star - 6 = 0 := by
    unfold d14Star; linear_combination (1 / 11) * hs
  have hb1 : d14Star < 1 := by unfold d14Star; linarith
  have hb0 : 0 < d14Star := by unfold d14Star; positivity
  refine ⟨1 / 2, d14Star, 1, 1, 5 / 2, ⟨⟨⟨?_, ?_, ?_, ?_⟩, by norm_num, ?_, ?_⟩, le_rfl⟩, ?_⟩
  · simp only [d14Witness, mem_Icc]; norm_num
  · simp only [d14Witness, mem_Icc]; constructor <;> linarith
  · simp only [d14Witness, mem_Icc]; norm_num
  · simp only [d14Witness, mem_Icc]; norm_num
  · nlinarith
  · nlinarith
  · unfold change d14Min d14Star; linear_combination (-1 / 121) * hs

theorem d14_interior : 0 < d14Star ∧ d14Star < 1 ∧ Irrational d14Min := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_70_bounds
  refine ⟨by unfold d14Star; positivity, by unfold d14Star; linarith, ?_⟩
  have e : d14Min = ((267 / 121 : ℚ) : ℝ) - ((15 / 121 : ℚ) : ℝ) * Real.sqrt 70 := by
    unfold d14Min; push_cast; ring
  rw [e]
  exact (irrational_sqrt_70.ratCast_mul (q := 15 / 121) (by norm_num)).ratCast_sub (267 / 121)

/-- D14. Kills taking `intersectLower`, the free lower end cut by the joint lower end of the
two-stage box, as the exact lower end with `V`: here it is not the infimum of the source
corrections. -/
theorem intersect_lower_is_not_exact :
    ¬ IsGLB (d14Witness.sourceChangesV (5 / 2)) (d14Witness.intersectLower (5 / 2)) := by
  rw [sourceChangesV_eq_rangeV]
  intro h
  have he := h.unique d14_exact.isGLB
  rw [d14_intersect] at he
  obtain ⟨hs, hs1, hs2⟩ := sqrt_70_bounds
  unfold d14Min at he
  linarith

/-! ### D15: the upper end -/

def d15Witness : Witness := ⟨-1, 0, 0, 1, -1 / 2, 0, 1 / 2, 1 / 2⟩

def d15Max : ℝ := Real.sqrt 6 / 2 + 1 / 8

theorem sqrt_6_bounds : Real.sqrt 6 ^ 2 = 6 ∧ 24 / 10 < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h0 := Real.sqrt_nonneg 6
  exact ⟨h, by nlinarith, by nlinarith⟩

theorem d15_nondegenerate : d15Witness.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d15Witness, Witness.bNear]

theorem d15_freeUpper : d15Witness.freeUpper = Real.sqrt 2 := by
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hs := sq_sqrt_two
  refine freeUpper_eq_of d15_nondegenerate ?_ (a := -1) (b := Real.sqrt 2 / 2) (c := 0)
    (d := 1 / 2) ?_ ?_
  · rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
    simp only [d15Witness, mem_Icc] at ha hb hc hd
    have hd0 : d = 1 / 2 := le_antisymm hd.2 hd.1
    subst hd0
    have ht := hadm.omitted
    have hbs : b ≤ Real.sqrt 2 / 2 := by nlinarith
    have hab : -(a * b) ≤ b := by nlinarith [mul_nonneg (by linarith [ha.1] : 0 ≤ a + 1) hb.1]
    unfold change
    nlinarith [mul_nonneg (sub_nonneg.mpr hbs) (by linarith : 0 ≤ 2 - Real.sqrt 2 / 2 - b)]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [d15Witness, mem_Icc]) <;>
      first | (constructor <;> linarith) | nlinarith
  · unfold change; nlinarith

theorem d15_stage : d15Witness.stageBox.crossUpper = 1 ∧ d15Witness.stageBox.omittedUpper = 1 / 2 := by
  norm_num [Witness.stageBox, d15Witness, MomentBox.crossUpper, MomentBox.omittedUpper,
    productLower, squareLower, max_def, min_def]

theorem d15_joint : jointUpper 3 1 (1 / 2) = 5 / 2 := by
  have h : 1 ≤ Real.sqrt (3 * (1 / 2)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [jointUpper, min_eq_left (by simpa using h)]
  norm_num

/-- The cut of the free hull by the two-stage joint hull gives `√2`. -/
theorem d15_intersect : d15Witness.intersectUpper 3 = Real.sqrt 2 := by
  obtain ⟨h1, h2⟩ := d15_stage
  rw [intersectUpper, h1, h2, d15_joint, d15_freeUpper]
  exact min_eq_left (by linarith [sqrt_two_bounds.2])

theorem d15_upper_bound : ∀ x ∈ d15Witness.rangeV 3, x ≤ d15Max := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩, rfl⟩
  simp only [d15Witness, mem_Icc] at ha hb hc hd
  have hd0 : d = 1 / 2 := le_antisymm hd.2 hd.1
  subst hd0
  obtain ⟨hs, hs1, hs2⟩ := sqrt_6_bounds
  have ht := hadm.omitted
  have hcs := hadm.cauchySchwarz
  have hvt : v * (1 / 2 - b ^ 2) ≤ 3 * (1 / 2 - b ^ 2) := mul_le_mul_of_nonneg_right hv ht
  have hmb : c - a * b ≤ b := by
    nlinarith [mul_nonneg (by linarith [ha.1] : 0 ≤ a + 1) hb.1, hc.2]
  set m := c - a * b
  set r := Real.sqrt 6 / 4
  have hr : r ^ 2 = 3 / 8 := by simp only [r]; nlinarith
  unfold change
  rcases le_total m 0 with hm | hm
  · unfold d15Max; nlinarith
  · have hm2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hm hmb 2
    have hmr : m ≤ r := by
      have : m ^ 2 ≤ r ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' this (by simp only [r]; positivity)).2
    have hd15 : d15Max = 2 * r + 1 / 2 - r ^ 2 := by
      unfold d15Max; simp only [r]; nlinarith
    rw [hd15]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmr) (by nlinarith : 0 ≤ 2 - r - m)]

/-- D15 exact: the maximum with `V = 3` is `√6/2 + 1/8`, at the interior `b = √6/4`. -/
theorem d15_exact : IsGreatest (d15Witness.rangeV 3) d15Max := by
  refine ⟨?_, d15_upper_bound⟩
  obtain ⟨hs, hs1, hs2⟩ := sqrt_6_bounds
  refine ⟨-1, Real.sqrt 6 / 4, 0, 1 / 2, 3, ⟨⟨⟨?_, ?_, ?_, ?_⟩, by norm_num, ?_, ?_⟩, le_rfl⟩, ?_⟩
  · simp only [d15Witness, mem_Icc]; norm_num
  · simp only [d15Witness, mem_Icc]; constructor <;> nlinarith
  · simp only [d15Witness, mem_Icc]; norm_num
  · simp only [d15Witness, mem_Icc]; norm_num
  · nlinarith
  · nlinarith
  · unfold change d15Max; nlinarith

theorem d15_interior : 0 < Real.sqrt 6 / 4 ∧ Real.sqrt 6 / 4 < 1 ∧ Irrational d15Max := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_6_bounds
  refine ⟨by positivity, by linarith, ?_⟩
  have e : d15Max = ((1 / 2 : ℚ) : ℝ) * Real.sqrt 6 + ((1 / 8 : ℚ) : ℝ) := by
    unfold d15Max; push_cast; ring
  rw [e]
  exact (irrational_sqrt_6.ratCast_mul (q := 1 / 2) (by norm_num)).add_ratCast (1 / 8)

/-- D15. Kills taking `intersectUpper`, the free upper end cut by the joint upper end of the
two-stage box, as the exact upper end with `V`: here it is not the supremum of the source
corrections. -/
theorem intersect_upper_is_not_exact :
    ¬ IsLUB (d15Witness.sourceChangesV 3) (d15Witness.intersectUpper 3) := by
  rw [sourceChangesV_eq_rangeV]
  intro h
  have he := h.unique d15_exact.isLUB
  rw [d15_intersect] at he
  obtain ⟨hs, hs1, hs2⟩ := sqrt_6_bounds
  have ⟨h1, h2⟩ := sqrt_two_bounds
  have h2s := sq_sqrt_two
  have : 141 / 100 < Real.sqrt 2 := by nlinarith
  unfold d15Max at he
  linarith

/-! ### Each check of `RetainedNonempty` is needed -/

theorem sourceChangesV_eq_empty_iff (w : Witness) (V : ℝ) :
    w.sourceChangesV V = ∅ ↔ ¬ w.RetainedNonempty V := by
  rw [sourceChangesV_eq_rangeV, ← existsV_iff_candidates, eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨a, b, c, d, v, hk⟩
    exact h _ ⟨a, b, c, d, v, hk, rfl⟩
  · rintro h x ⟨a, b, c, d, v, hk, -⟩
    exact h ⟨a, b, c, d, v, hk⟩

/-- The test with the order check dropped. -/
def withoutOrder (w : Witness) (V : ℝ) : Prop := 0 ≤ V ∧ w.RetainedCandidates V

/-- The test with the sign check `0 ≤ V` dropped. -/
def withoutSign (w : Witness) (V : ℝ) : Prop := w.Ordered ∧ w.RetainedCandidates V

/-- The test with the conjunct `z² ≤ d₁` dropped from the candidate list. -/
def withoutSquare (w : Witness) (V : ℝ) : Prop :=
  0 ≤ V ∧ w.Ordered ∧
    ((w.bLo ≤ 0 ∧ ∃ z, HalfCandidate V w.cLo w.aLo w.cHi w.aHi w.bLo (min w.bHi 0) z ∧
        z ∈ Icc w.bLo (min w.bHi 0) ∧ halfTest V w.cLo w.aLo w.cHi w.aHi z ≤ V * w.dHi) ∨
      (0 ≤ w.bHi ∧ ∃ z, HalfCandidate V w.cLo w.aHi w.cHi w.aLo (max w.bLo 0) w.bHi z ∧
        z ∈ Icc (max w.bLo 0) w.bHi ∧ halfTest V w.cLo w.aHi w.cHi w.aLo z ≤ V * w.dHi))

/-- `A = [1, 0]` reversed, `B = C = D = [0, 0]`. -/
def reversedWitness : Witness := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Kills dropping the order check: with `A` reversed the candidate `b = 0` scores `0`, the
test without the check passes, yet no source fits. -/
theorem order_check_needed :
    withoutOrder reversedWitness 1 ∧ reversedWitness.sourceChangesV 1 = ∅ := by
  refine ⟨⟨zero_le_one, Or.inl ⟨by norm_num [reversedWitness], 0, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · unfold HalfCandidate; simp [reversedWitness]
  · norm_num [reversedWitness]
  · norm_num [halfTest, reversedWitness]
  · norm_num [reversedWitness]
  · rw [sourceChangesV_eq_empty_iff]
    rintro ⟨-, ⟨hA, -⟩, -⟩
    norm_num [reversedWitness] at hA

/-- `A = B = C = D = [0, 0]`, used with `V = -1`. -/
def signWitness : Witness := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Kills dropping the sign check `0 ≤ V`: at `V = -1` the candidate `b = 0` scores `0 ≤ 0`, the
test without the check passes, yet no source fits since `0 ≤ v ≤ V` is impossible. -/
theorem sign_check_needed :
    withoutSign signWitness (-1) ∧ signWitness.sourceChangesV (-1) = ∅ := by
  refine ⟨⟨by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [signWitness],
    Or.inl ⟨by norm_num [signWitness], 0, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · unfold HalfCandidate; simp [signWitness]
  · norm_num [signWitness]
  · norm_num [halfTest, signWitness]
  · norm_num [signWitness]
  · rw [sourceChangesV_eq_empty_iff]
    rintro ⟨h, -⟩
    norm_num at h

/-- `A = {0}`, `B = {2}`, `C = {0}`, `D = {1}`, used with `V = 0`. -/
def squareWitness : Witness := ⟨0, 0, 2, 2, 0, 0, 1, 1⟩

/-- Kills dropping `z² ≤ d₁`: at `V = 0` the test `F(z) ≤ V d₁` forgets `t ≥ 0`; the candidate
`b = 2` scores `0 ≤ 0`, the test without the conjunct passes, yet no source fits since
`t = 1 - 4 < 0`. -/
theorem square_check_needed :
    withoutSquare squareWitness 0 ∧ squareWitness.sourceChangesV 0 = ∅ := by
  refine ⟨⟨le_rfl, by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [squareWitness],
    Or.inr ⟨by norm_num [squareWitness], 2, ?_, ?_, ?_⟩⟩, ?_⟩
  · unfold HalfCandidate; simp [squareWitness]
  · norm_num [squareWitness]
  · norm_num [halfTest, squareWitness]
  · rw [sourceChangesV_eq_empty_iff]
    rintro ⟨-, -, h | h⟩
    · norm_num [squareWitness] at h
    · obtain ⟨-, z, -, hz, -, hz2⟩ := h
      simp only [squareWitness, mem_Icc] at hz hz2
      have : z = 2 := le_antisymm hz.2 (by have := hz.1; simpa using this)
      rw [this] at hz2
      norm_num at hz2

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.not_isSquare_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.not_isSquare_70

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.not_isSquare_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.not_isSquare_6

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.irrational_sqrt_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.irrational_sqrt_70

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.irrational_sqrt_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.irrational_sqrt_6

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sqrt_70_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sqrt_70_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_freeLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_freeLower

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_stage

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_joint

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_intersect

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d14_interior

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.intersect_lower_is_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.intersect_lower_is_not_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sqrt_6_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sqrt_6_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_freeUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_freeUpper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_stage

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_joint

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_intersect

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_upper_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.d15_interior

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.intersect_upper_is_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.intersect_upper_is_not_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sourceChangesV_eq_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sourceChangesV_eq_empty_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.order_check_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.order_check_needed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sign_check_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.sign_check_needed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.square_check_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRetainedRegressions.square_check_needed
