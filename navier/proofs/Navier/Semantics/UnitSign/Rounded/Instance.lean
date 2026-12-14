import Navier.Semantics.UnitSign.Rounded

/-! Regression: the rounded verifier on `X^32 + (3X - 1)^2` at formal degree `32` and scale
`P = 58`, root `Rounded.floorRoot` from the integer coefficients. The 26-leaf tiling is the
greedy rounded tree at this scale, of depth `25`. Cleared integer leaf vectors
`C(32, j) 2^(32 D) b_j` of this polynomial reach about 750 bits at depth `24` (external
computation, not checked here). Here every root entry has absolute value below `2^61`, so
every coefficient value the subdivision forms, on every cell, has absolute value below `2^62`:
signed 63-bit words. The root
conversion itself is exact integer arithmetic outside that bound (its numerators reach
`2^58 * 32!`). Kernel evaluation by `decide +kernel` on the greedy run (`Rounded.run`), which
reuses parent vectors. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

namespace Rounded

/-- Power coefficients of `X^32 + (3X - 1)^2`. -/
def regressionCoeffs (i : Fin 33) : ℤ :=
  (if i.val = 0 then 1 else 0) + (if i.val = 1 then -6 else 0) + (if i.val = 2 then 9 else 0) +
    (if i.val = 32 then 1 else 0)

/-- The root vector at scale `58`. -/
def regressionRoot : Fin 33 → ℤ :=
  ![288230376151711744, 234187180623265792, 185373971758862996, 141790749558503357,
    103437514022186875, 70314265149913550, 42421002941683381, 19757727397496369,
    2324438517352514, -9878863698748185, -16852179250805727, -18595508138820113,
    -15108850362791342, -6392205922719414, 7554425181395670, 26731042949553911,
    51137647381755309, 80774238477999863, 115640816238287574, 155737380662618442,
    201063931750992466, 251620469503409647, 307406993919869985, 368423505000373479,
    434670002744920130, 506146487153509937, 582852958226142901, 664789415962819022,
    751955860363538299, 844352291428300733, 941978709157106324, 1044835113549955072,
    1441151880758558720]

/-- The greedy rounded tiling at scale `58`, in order. -/
def regressionLeaves : List Leaf :=
  [⟨2, 0⟩, ⟨4, 4⟩, ⟨6, 20⟩, ⟨8, 84⟩, ⟨10, 340⟩, ⟨12, 1364⟩, ⟨14, 5460⟩, ⟨16, 21844⟩,
    ⟨18, 87380⟩, ⟨20, 349524⟩, ⟨22, 1398100⟩, ⟨24, 5592404⟩, ⟨25, 11184810⟩,
    ⟨25, 11184811⟩, ⟨23, 2796203⟩, ⟨21, 699051⟩, ⟨19, 174763⟩, ⟨17, 43691⟩, ⟨15, 10923⟩,
    ⟨13, 2731⟩, ⟨11, 683⟩, ⟨9, 171⟩, ⟨7, 43⟩, ⟨5, 11⟩, ⟨3, 3⟩, ⟨1, 1⟩]

theorem regressionRoot_eq : floorRoot 32 58 regressionCoeffs = regressionRoot := by
  decide +kernel

/-- The greedy rounded run from the root returns the listed tiling. -/
theorem regression_run : run 25 0 0 regressionRoot = some regressionLeaves := by
  decide +kernel

theorem regression_tiling : DyadicTiling regressionLeaves := (run_tiling regression_run).1

theorem regression_verifies : Verifies regressionRoot regressionLeaves :=
  (run_tiling regression_run).2

theorem regressionRoot_range :
    ∀ j, -(2 ^ 61 - 1) ≤ regressionRoot j ∧ regressionRoot j ≤ 2 ^ 61 - 1 := by
  decide +kernel

theorem regression_coeff (i : Fin 33) :
    ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2).coeff i = (regressionCoeffs i : ℝ) := by
  have h : ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2) = X ^ 32 + C 9 * X ^ 2 + C (-6) * X + 1 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [h]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one,
    regressionCoeffs]
  have hi := i.isLt
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;>
    by_cases h32 : i.val = 32 <;> simp [h0, h1, h2, h32]

theorem regression_degree : ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2).natDegree ≤ 32 := by
  compute_degree

end Rounded

/-- Regression for the rounded verifier: for `h = X^32 + (3X - 1)^2` at degree `32` and scale
`58`, the floor root is the listed vector and an admissible lower bound, the 26 listed leaves
tile `[0, 1]` and are all accepted, hence `h > 0` on `[0, 1]`, and every coefficient value formed
by the subdivision on every cell (row entries and pairwise sums) has absolute value below
`2^62`. -/
theorem rounded_regression :
    Rounded.floorRoot 32 58 Rounded.regressionCoeffs = Rounded.regressionRoot ∧
      Rounded.run 25 0 0 Rounded.regressionRoot = some Rounded.regressionLeaves ∧
      (∀ j, (Rounded.regressionRoot j : ℝ) ≤
        2 ^ 58 * restricted 32 ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2) 0 1 j) ∧
      DyadicTiling Rounded.regressionLeaves ∧ Rounded.regressionLeaves.length = 26 ∧
      Rounded.Verifies Rounded.regressionRoot Rounded.regressionLeaves ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2).eval u) ∧
      ∀ D a r k, k + r ≤ 32 →
        |Rounded.halve^[r] (Rounded.pad (Rounded.cell Rounded.regressionRoot D a)) k| < 2 ^ 62 ∧
        (k + r + 1 ≤ 32 →
          |Rounded.halve^[r] (Rounded.pad (Rounded.cell Rounded.regressionRoot D a)) k +
            Rounded.halve^[r] (Rounded.pad (Rounded.cell Rounded.regressionRoot D a)) (k + 1)| <
              2 ^ 62) := by
  have hlow : ∀ j, (Rounded.regressionRoot j : ℝ) ≤
      2 ^ 58 * restricted 32 ((X : ℝ[X]) ^ 32 + (3 * X - 1) ^ 2) 0 1 j := by
    intro j
    rw [← Rounded.regressionRoot_eq]
    exact (Rounded.floorRoot_bounds Rounded.regression_coeff j).1
  refine ⟨Rounded.regressionRoot_eq, Rounded.regression_run, hlow, Rounded.regression_tiling, rfl,
    Rounded.regression_verifies,
    (rounded_sound Rounded.regression_degree hlow Rounded.regression_tiling
      Rounded.regression_verifies).2, fun D a r k hrk => ?_⟩
  have h := Rounded.intermediate_range (by norm_num) (by norm_num) Rounded.regressionRoot_range
    D a r k hrk
  refine ⟨abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩, fun hk => ?_⟩
  have h2 := h.2 hk
  exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.rounded_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rounded_regression
