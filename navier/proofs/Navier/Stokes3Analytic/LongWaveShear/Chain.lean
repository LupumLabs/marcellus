import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! The complete nonzero Fourier chain of the Kolmogorov shear at viscosity `3/5`.

For a streamwise wave number `a`, write `A_m = m² + a²` and use the
negative vorticity coefficients `w_m = A_m φ_m`, where `φ` is the stream function.
Normalizing `φ₀ = 1` gives the first-harmonic source below. The fast chain
sets its own zero coefficient to zero and acts on bounded real sequences.
Multiplication by `i sin y` has real Fourier entries, so this real space
retains the couplings of the complex Bloch equation.
-/

namespace Navier.Stokes3Analytic.LongWaveShear

open scoped NNReal

noncomputable section

abbrev Chain := BoundedContinuousFunction ℤ ℝ

def viscosity : ℝ := 3 / 5

def laplaceSymbol (a : ℝ) (m : ℤ) : ℝ := (m : ℝ) ^ 2 + a ^ 2

theorem laplaceSymbol_nonneg (a : ℝ) (m : ℤ) : 0 ≤ laplaceSymbol a m :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem laplaceSymbol_pos {a : ℝ} (ha : 0 < a) (m : ℤ) : 0 < laplaceSymbol a m :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha)

theorem one_le_laplaceSymbol (a : ℝ) {m : ℤ} (hm : m ≠ 0) :
    1 ≤ laplaceSymbol a m := by
  have hm' : (1 : ℤ) ≤ m ∨ m ≤ -1 := by omega
  have hs : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rcases hm' with hm' | hm'
    · have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith)
        (show 0 ≤ (m : ℝ) + 1 by linarith)]
    · have h : (m : ℝ) ≤ -1 := by exact_mod_cast hm'
      nlinarith [mul_nonneg (show 0 ≤ -(m : ℝ) - 1 by linarith)
        (show 0 ≤ -(m : ℝ) + 1 by linarith)]
  exact hs.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The weight on the fast vorticity modes. The mean enters through the explicit source. -/
def harmonicWeight (a : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then 0 else 1 - 1 / laplaceSymbol a m

theorem harmonicWeight_mem_Icc (a : ℝ) (m : ℤ) :
    harmonicWeight a m ∈ Set.Icc 0 1 := by
  by_cases hm : m = 0
  · simp [harmonicWeight, hm]
  have hs := one_le_laplaceSymbol a hm
  have hp : 0 < laplaceSymbol a m := zero_lt_one.trans_le hs
  rw [harmonicWeight, if_neg hm]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).2 (by simpa using hs)),
    sub_le_self _ (by positivity)⟩

def harmonicShift (a : ℝ) (w : ℤ → ℝ) (m : ℤ) : ℝ :=
  (harmonicWeight a (m - 1) * w (m - 1) -
    harmonicWeight a (m + 1) * w (m + 1)) / 2

theorem abs_harmonicShift_le {a C : ℝ} {w : ℤ → ℝ}
    (h : ∀ m, |harmonicWeight a m * w m| ≤ C) (m : ℤ) :
    |harmonicShift a w m| ≤ C := by
  rw [harmonicShift, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := abs_sub_le (harmonicWeight a (m - 1) * w (m - 1)) 0
    (harmonicWeight a (m + 1) * w (m + 1))
  rw [sub_zero, zero_sub, abs_neg] at hs
  linarith [h (m - 1), h (m + 1)]

/-- The complete weighted shift is bounded by one in the supremum norm. -/
theorem abs_harmonicShift_le_norm (a : ℝ) (w : Chain) (m : ℤ) :
    |harmonicShift a w m| ≤ ‖w‖ := by
  apply abs_harmonicShift_le _ m
  intro j
  obtain ⟨h₀, h₁⟩ := harmonicWeight_mem_Icc a j
  calc
    |harmonicWeight a j * w j| = harmonicWeight a j * |w j| := by
      rw [abs_mul, abs_of_nonneg h₀]
    _ ≤ 1 * |w j| := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
    _ ≤ ‖w‖ := by simpa using w.norm_coe_le_norm j

private theorem harmonicShift_sub (a : ℝ) (v w : Chain) (m : ℤ) :
    harmonicShift a (v - w : Chain) m = harmonicShift a v m - harmonicShift a w m := by
  simp only [harmonicShift, BoundedContinuousFunction.sub_apply]
  ring

/-- The signed pair of first harmonics of `i sin y`, with the factor `1/2` removed. -/
def firstPair (m : ℤ) : ℝ := if m = 1 then 1 else if m = -1 then -1 else 0

theorem abs_firstPair_le (m : ℤ) : |firstPair m| ≤ 1 := by
  unfold firstPair
  split
  · norm_num
  · split <;> norm_num

def harmonicSource (a : ℝ) (m : ℤ) : ℝ := (a * (1 - a ^ 2) / 2) * firstPair m

theorem abs_harmonicSource_le (a : ℝ) (m : ℤ) :
    |harmonicSource a m| ≤ |a * (1 - a ^ 2) / 2| := by
  rw [harmonicSource, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_firstPair_le m) (abs_nonneg _)

def harmonicDiagonal (a lam : ℝ) (m : ℤ) : ℝ := lam + viscosity * laplaceSymbol a m

theorem viscosity_le_harmonicDiagonal {a lam : ℝ} (hlam : 0 ≤ lam) {m : ℤ} (hm : m ≠ 0) :
    viscosity ≤ harmonicDiagonal a lam m := by
  have hs := one_le_laplaceSymbol a hm
  have hp : 0 ≤ viscosity := by norm_num [viscosity]
  simpa [harmonicDiagonal] using
    add_le_add hlam (mul_le_mul_of_nonneg_left hs hp)

private theorem harmonicDiagonal_pos {a lam : ℝ} (hlam : 0 ≤ lam) {m : ℤ} (hm : m ≠ 0) :
    0 < harmonicDiagonal a lam m :=
  (by norm_num [viscosity] : 0 < viscosity).trans_le (viscosity_le_harmonicDiagonal hlam hm)

private def boundedChain (w : ℤ → ℝ) (C : ℝ) (h : ∀ m, |w m| ≤ C) : Chain :=
  BoundedContinuousFunction.mkOfBound ⟨w, continuous_of_discreteTopology⟩ (2 * C)
    (BoundedContinuousFunction.dist_le_two_norm' (fun m => by simpa using h m))

private def fastStepValue (a lam : ℝ) (w : Chain) (m : ℤ) : ℝ :=
  if m = 0 then 0 else
    (harmonicSource a m - a * harmonicShift a w m) / harmonicDiagonal a lam m

private theorem abs_fastStepValue_le (a lam : ℝ) (hlam : 0 ≤ lam) (w : Chain) (m : ℤ) :
    |fastStepValue a lam w m| ≤ (|a * (1 - a ^ 2) / 2| + |a| * ‖w‖) / viscosity := by
  by_cases hm : m = 0
  · simp [fastStepValue, hm]
    exact div_nonneg (by positivity) (by norm_num [viscosity])
  rw [fastStepValue, if_neg hm, abs_div, abs_of_pos (harmonicDiagonal_pos hlam hm)]
  have ha := abs_harmonicSource_le a m
  have hw := mul_le_mul_of_nonneg_left (abs_harmonicShift_le_norm a w m) (abs_nonneg a)
  have hn := abs_sub_le (harmonicSource a m) 0 (a * harmonicShift a w m)
  rw [sub_zero, zero_sub, abs_neg, abs_mul] at hn
  exact ((div_le_div_iff_of_pos_right (harmonicDiagonal_pos hlam hm)).2
    (hn.trans (add_le_add ha hw))).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num [viscosity])
        (viscosity_le_harmonicDiagonal hlam hm))

/-- The diagonal-preconditioned affine map on all harmonics. -/
def fastStep (a lam : ℝ) (hlam : 0 ≤ lam) (w : Chain) : Chain :=
  boundedChain (fastStepValue a lam w) _ (abs_fastStepValue_le a lam hlam w)

@[simp] theorem fastStep_apply_zero (a lam : ℝ) (hlam : 0 ≤ lam) (w : Chain) :
    fastStep a lam hlam w 0 = 0 := by
  change fastStepValue a lam w 0 = 0
  simp [fastStepValue]

theorem fastStep_apply_of_ne {a lam : ℝ} (hlam : 0 ≤ lam) (w : Chain) {m : ℤ} (hm : m ≠ 0) :
    fastStep a lam hlam w m =
      (harmonicSource a m - a * harmonicShift a w m) / harmonicDiagonal a lam m := by
  change fastStepValue a lam w m = _
  simp [fastStepValue, hm]

theorem fastStep_contracting {a lam : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) (hlam : 0 ≤ lam) :
    ContractingWith (1 / 6 : ℝ≥0) (fastStep a lam hlam) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  rw [dist_eq_norm, dist_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro m
  rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs]
  by_cases hm : m = 0
  · subst m
    simp only [fastStep_apply_zero, sub_self, abs_zero]
    positivity
  rw [fastStep_apply_of_ne hlam v hm, fastStep_apply_of_ne hlam w hm]
  have he :
      (harmonicSource a m - a * harmonicShift a v m) / harmonicDiagonal a lam m -
        (harmonicSource a m - a * harmonicShift a w m) / harmonicDiagonal a lam m =
        -(a * harmonicShift a (v - w : Chain) m) / harmonicDiagonal a lam m := by
    rw [harmonicShift_sub, ← sub_div]
    ring
  rw [he, abs_div, abs_neg, abs_mul, abs_of_nonneg ha₀,
    abs_of_pos (harmonicDiagonal_pos hlam hm)]
  calc
    _ ≤ (a * ‖v - w‖) / harmonicDiagonal a lam m := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_harmonicShift_le_norm a (v - w) m) ha₀)
        (harmonicDiagonal_pos hlam hm).le
    _ ≤ (a * ‖v - w‖) / viscosity :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num [viscosity])
        (viscosity_le_harmonicDiagonal hlam hm)
    _ ≤ _ := by
      push_cast
      norm_num [viscosity]
      nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v - w))]

def fastSolution {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) {lam : ℝ} (hlam : 0 ≤ lam) : Chain :=
  (fastStep_contracting ha₀ ha hlam).fixedPoint _

private theorem fastSolution_isFixedPt {a lam : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) (hlam : 0 ≤ lam) :
    Function.IsFixedPt (fastStep a lam hlam) (fastSolution ha₀ ha hlam) :=
  (fastStep_contracting ha₀ ha hlam).fixedPoint_isFixedPt

@[simp] theorem fastSolution_apply_zero {a lam : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10) (hlam : 0 ≤ lam) : fastSolution ha₀ ha hlam 0 = 0 := by
  simpa using congrArg (fun w : Chain => w 0) (fastSolution_isFixedPt ha₀ ha hlam).eq.symm

def harmonicResidual (a lam : ℝ) (w : Chain) (m : ℤ) : ℝ :=
  harmonicDiagonal a lam m * w m + a * harmonicShift a w m - harmonicSource a m

theorem fastSolution_residual_zero {a lam : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) {m : ℤ} (hm : m ≠ 0) :
    harmonicResidual a lam (fastSolution ha₀ ha hlam) m = 0 := by
  have he := congrArg (fun w : Chain => w m) (fastSolution_isFixedPt ha₀ ha hlam).eq
  simp only [fastStep_apply_of_ne hlam _ hm] at he
  have hp := (div_eq_iff (harmonicDiagonal_pos hlam hm).ne').mp he
  unfold harmonicResidual
  linarith

/-- A complete fast-chain residual controls the distance to the exact solution. -/
theorem fastSolution_error {a lam ε : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) (w : Chain) (hw : w 0 = 0) (hε : 0 ≤ ε)
    (hr : ∀ m ≠ 0, |harmonicResidual a lam w m| ≤ ε) :
    ‖w - fastSolution ha₀ ha hlam‖ ≤ 2 * ε := by
  have hs : ‖w - fastStep a lam hlam w‖ ≤ ε / viscosity := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro m
    rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs]
    by_cases hm : m = 0
    · subst m
      rw [hw, fastStep_apply_zero, sub_self, abs_zero]
      exact div_nonneg hε (by norm_num [viscosity])
    rw [fastStep_apply_of_ne hlam w hm]
    have hd := harmonicDiagonal_pos (a := a) hlam hm
    rw [(eq_div_iff hd.ne').mpr (show
      (w m - (harmonicSource a m - a * harmonicShift a w m) / harmonicDiagonal a lam m) *
        harmonicDiagonal a lam m = harmonicResidual a lam w m by
          rw [sub_mul, div_mul_cancel₀ _ hd.ne']
          unfold harmonicResidual
          ring)]
    -- The pointwise difference is the residual divided by the diagonal.
    rw [abs_div, abs_of_pos hd]
    exact ((div_le_div_iff_of_pos_right hd).2 (hr m hm)).trans
      (div_le_div_of_nonneg_left hε (by norm_num [viscosity])
        (viscosity_le_harmonicDiagonal hlam hm))
  have h := (fastStep_contracting ha₀ ha hlam).dist_fixedPoint_le w
  simp only [dist_eq_norm] at h
  change ‖w - fastSolution ha₀ ha hlam‖ ≤ _ at h
  have hk : (0 : ℝ) < 1 - ((1 / 6 : ℝ≥0) : ℝ) := by norm_num
  refine h.trans (((div_le_div_iff_of_pos_right hk).2 hs).trans ?_)
  norm_num [viscosity]
  ring_nf
  exact le_rfl

end

end Navier.Stokes3Analytic.LongWaveShear
