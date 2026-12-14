import Navier.HangingFaceFluxSource.MidpointPairing.Link

/-! Replay of the one-cell, 24-bit midpoint pairing witness. -/

open Aeneas Aeneas.Std InnerProductSpace MeasureTheory
open scoped BigOperators

namespace Navier.HangingFaceFluxSource.MidpointPairing

open Navier.HangingFaceFlux

noncomputable section

private def aWord : I64 := 3#i64
private def bWord : I64 := 16#i64
private def cWord : I64 := (-12884901888)#i64
private def dWord : I64 := 4294967292#i64

def solverReconstruction : RectReconstruction grid (fun _ => 0) pressure :=
  reconstruction aWord.val bWord.val cWord.val dWord.val

-- These are the delivered uniform1_b24.json arrays on the common divisor 2^24.
-- Rows are ordered by increasing y, and within each row x increases.
-- BEGIN uniform1_b24 node words
private def potentialNodes : Fin 4 → Fin 4 → ℤ :=
  ![![150994944, 184549376, -184549376, -150994944],
    ![-385875968, 5592405, -5592405, 385875968],
    ![-385875968, 5592405, -5592405, 385875968],
    ![150994944, 184549376, -184549376, -150994944]]

private def streamfunctionNodes : Fin 4 → Fin 4 → ℤ :=
  ![![0, -805306368, -805306368, 0],
    ![-474733075, -743168531, -743168531, -474733075],
    ![-1068770797, -800335341, -800335341, -1068770797],
    ![-1543503872, -738197504, -738197504, -1543503872]]
-- END uniform1_b24 node words

private def q3Shape (i : Fin 4) (s : ℝ) : ℝ :=
  ![-(s - 1) * (s - 2) * (s - 3) / 6, s * (s - 2) * (s - 3) / 2,
    -s * (s - 1) * (s - 3) / 2, s * (s - 1) * (s - 2) / 6] i

private def interpolate (words : Fin 4 → Fin 4 → ℤ) (z : ℂ) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, (words j i : ℝ) / 16777216 *
    q3Shape i ((z.re + 3) / 2) * q3Shape j (3 * (z.im + 2) / 4)

/-- Both polynomials equal the tensor Lagrange interpolants of the raw arrays.
The streamfunction has the delivered constant gauge of −46. -/
theorem uniform1_b24_reconstructs (z : ℂ) :
    potential aWord.val z = interpolate potentialNodes z ∧
    streamfunction bWord.val cWord.val dWord.val z - 46 = interpolate streamfunctionNodes z := by
  constructor
  · norm_num [potential, CubicReconstruction.potential_eq, coefficientDivisor,
      aWord, interpolate, potentialNodes, q3Shape, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · norm_num [streamfunction, coefficientDivisor, bWord, cWord, dWord,
      interpolate, streamfunctionNodes, q3Shape, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- The checked flux is the curl of the interpolated streamfunction itself. -/
theorem uniform1_b24_flux_from_nodes (z : ℂ) :
    flux bWord.val cWord.val dWord.val z =
      ⟨fderiv ℝ (interpolate streamfunctionNodes) z Complex.I,
        -(fderiv ℝ (interpolate streamfunctionNodes) z 1)⟩ := by
  rw [← funext (fun w => (uniform1_b24_reconstructs w).2), fderiv_sub_const, flux_eq_curl]

private def squaredResidual (z : ℂ) : ℝ :=
  ((124 - 36 * z.re ^ 2 - 39 * z.im ^ 2 + 9 * z.re ^ 2 * z.im ^ 2) ^ 2 +
    (-54 * z.re * z.im + 6 * z.re ^ 3 * z.im) ^ 2) / coefficientDivisor ^ 2

private theorem squaredResidual_eq (z : ℂ) :
    ‖flux bWord.val cWord.val dWord.val z - physicalFlux 1 (potential aWord.val) z‖ ^ 2 =
      squaredResidual z := by
  rw [potential_flux, ← Complex.normSq_eq_norm_sq]
  norm_num [flux, squaredResidual, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    coefficientDivisor, aWord, bWord, cWord, dWord]
  ring

private theorem integral_even (a b c d L : ℝ) :
    (∫ x in -L..L, a + b * x ^ 2 + c * x ^ 4 + d * x ^ 6) =
      2 * L * a + (2 * L ^ 3 / 3) * b + (2 * L ^ 5 / 5) * c + (2 * L ^ 7 / 7) * d := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  norm_num [smul_eq_mul]
  ring

private theorem squaredResidual_integral :
    (∫ y in (-2 : ℝ)..2, ∫ x in (-3 : ℝ)..3, squaredResidual ⟨x, y⟩) =
      32187 / 3152519739159347200 := by
  have expand (x y : ℝ) :
      squaredResidual ⟨x, y⟩ =
        ((124 - 39 * y ^ 2) ^ 2 +
          (2 * (124 - 39 * y ^ 2) * (-36 + 9 * y ^ 2) + 2916 * y ^ 2) * x ^ 2 +
          ((-36 + 9 * y ^ 2) ^ 2 - 648 * y ^ 2) * x ^ 4 + (36 * y ^ 2) * x ^ 6) /
          coefficientDivisor ^ 2 := by
    unfold squaredResidual
    ring
  have inner (y : ℝ) :
      (∫ x in (-3 : ℝ)..3, squaredResidual ⟨x, y⟩) =
        (287616 / 5 + (-640512 / 35) * y ^ 2 + (21816 / 5) * y ^ 4 + 0 * y ^ 6) /
          coefficientDivisor ^ 2 := by
    simp_rw [expand, intervalIntegral.integral_div, integral_even]
    norm_num
    ring
  simp_rw [inner, intervalIntegral.integral_div, integral_even]
  norm_num [coefficientDivisor]

/-- Squared constitutive mismatch of the actual represented solver fields. -/
theorem uniform1_b24_mismatch_sq :
    ‖solverReconstruction.equilibratedLp - solverReconstruction.conformingLp 1‖ ^ 2 =
      32187 / 3152519739159347200 := by
  let recon := solverReconstruction
  change ‖recon.equilibratedLp - recon.conformingLp 1‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have integrand :
      (fun z => ⟪(recon.equilibratedLp - recon.conformingLp 1) z,
        (recon.equilibratedLp - recon.conformingLp 1) z⟫_ℝ) =ᵐ[volume.restrict grid.domain]
        squaredResidual := by
    filter_upwards [Lp.coeFn_sub recon.equilibratedLp (recon.conformingLp 1),
      conforming_ae aWord.val bWord.val cWord.val dWord.val,
      equilibrated_ae aWord.val bWord.val cWord.val dWord.val] with z hsub hc ht
    rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply]
    dsimp only [recon, solverReconstruction]
    rw [hc, ht, squaredResidual_eq]
  rw [integral_congr_ae integrand, grid.integral_domain_eq_iterated]
  · exact squaredResidual_integral
  · unfold squaredResidual
    fun_prop

theorem uniform1_b24_mismatch :
    0 < ‖solverReconstruction.equilibratedLp - solverReconstruction.conformingLp 1‖ ∧
      ‖solverReconstruction.equilibratedLp - solverReconstruction.conformingLp 1‖ ≤
        434 / coefficientDivisor := by
  have nonneg := norm_nonneg
    (solverReconstruction.equilibratedLp - solverReconstruction.conformingLp 1)
  constructor
  · apply lt_of_le_of_ne nonneg
    intro zero
    have square := uniform1_b24_mismatch_sq
    rw [← zero] at square
    norm_num at square
  · apply (sq_le_sq₀ nonneg (by norm_num [coefficientDivisor])).1
    rw [uniform1_b24_mismatch_sq]
    norm_num [coefficientDivisor]

private def levels : Fin 6 → U8 := ![1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8]

private def endpoints : Fin 6 → I64 × I64 :=
  ![(17592186021958#i64, 17592186021959#i64), (4398046505398#i64, 4398046505399#i64),
    (1099511626343#i64, 1099511626344#i64), (274877906585#i64, 274877906586#i64),
    (68719476646#i64, 68719476647#i64), (17179869161#i64, 17179869162#i64)]

private def reversedEndpoints : Fin 6 → I64 × I64 :=
  ![((-17592186021959)#i64, (-17592186021958)#i64), ((-4398046505399)#i64, (-4398046505398)#i64),
    ((-1099511626344)#i64, (-1099511626343)#i64), ((-274877906586)#i64, (-274877906585)#i64),
    ((-68719476647)#i64, (-68719476646)#i64), ((-17179869162)#i64, (-17179869161)#i64)]

/-- All six adjacent endpoint pairs are accepted by the captured Rust checker
in each orientation. The pairing lies strictly between them. -/
theorem uniform1_b24_accepts (i : Fin 6) :
    let level := levels i
    let lo := (endpoints i).1
    let hi := (endpoints i).2
    let reverseLo := (reversedEndpoints i).1
    let reverseHi := (reversedEndpoints i).2
    NavierMidpointPairingSource.leaf.check aWord cWord dWord level false lo hi = .ok true ∧
    NavierMidpointPairingSource.leaf.check aWord cWord dWord level true reverseLo reverseHi = .ok true ∧
    hi.val = lo.val + 1 ∧
    reverseLo.val = -hi.val ∧ reverseHi.val = -lo.val ∧
    NavierMidpointPairingSource.leaf.check aWord cWord dWord level false lo lo = .ok false ∧
    NavierMidpointPairingSource.leaf.check aWord cWord dWord level false hi hi = .ok false := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two retained word intervals enclose the actual midpoint pairings of
the reconstructed solver fields. -/
theorem uniform1_b24_pairing (i : Fin 6) :
    let level := levels i
    let lo := (endpoints i).1
    let hi := (endpoints i).2
    let reverseLo := (reversedEndpoints i).1
    let reverseHi := (reversedEndpoints i).2
    let forward := orientedPairing aWord.val bWord.val cWord.val dWord.val level.val false
    let reverse := orientedPairing aWord.val bWord.val cWord.val dWord.val level.val true
    ((lo.val : ℝ) / (2 : ℝ) ^ 45 ≤ forward ∧ forward ≤ (hi.val : ℝ) / (2 : ℝ) ^ 45) ∧
    ((reverseLo.val : ℝ) / (2 : ℝ) ^ 45 ≤ reverse ∧ reverse ≤ (reverseHi.val : ℝ) / (2 : ℝ) ^ 45) := by
  have forward := ((check_midpoint_pairing_iff aWord bWord cWord dWord (levels i) false
    (endpoints i).1 (endpoints i).2).1 (uniform1_b24_accepts i).1).2.2
  have reverse := ((check_midpoint_pairing_iff aWord bWord cWord dWord (levels i) true
    (reversedEndpoints i).1 (reversedEndpoints i).2).1 (uniform1_b24_accepts i).2.1).2.2
  exact ⟨forward, reverse⟩

private def cubic : Pressure where
  xxx := 1
  xyy := -3

private theorem true_means {h : ℝ} (hh : 0 < h) :
    pressureMeans pressure h = ⟨-h ^ 3, -h ^ 3 / 4, -h ^ 3 / 4, 9 * h ^ 3 / 4, 9 * h ^ 3 / 4⟩ := by
  rw [show pressure = (fun z => cubic.value z.re z.im) from funext fun z => by
    rw [pressure_eq]
    norm_num [Pressure.value, cubic]
    ring]
  rw [pressureMeans_polynomial, trueSquareMeans_eq _ hh]
  unfold squareMeansAt onFiveSquares
  congr 1 <;> (norm_num [Pressure.boxMoment, cubic, momentOne, momentTwo, momentThree]; ring)

private def trueMeanWords : FiveMeans (I64 × I64) :=
  ⟨((-4)#i64, (-4)#i64), ((-1)#i64, (-1)#i64), ((-1)#i64, (-1)#i64), (9#i64, 9#i64), (9#i64, 9#i64)⟩

private theorem true_mean_box {h : ℝ} (hh : 0 < h) :
    PressureBox (4 / h ^ 3) trueMeanWords (pressureMeans pressure h) := by
  rw [true_means hh]
  have coarse : (4 / h ^ 3) * (-h ^ 3) = -4 := by field_simp
  have fine : (4 / h ^ 3) * (-h ^ 3 / 4) = -1 := by field_simp
  have far : (4 / h ^ 3) * (9 * h ^ 3 / 4) = 9 := by field_simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals norm_num [trueMeanWords, coarse, fine, far]

private theorem true_row_numerator :
    NavierHangingFaceFluxSource.leaf.upper_numerator_range
      trueMeanWords.coarse trueMeanWords.lower trueMeanWords.upper
      trueMeanWords.nextLower trueMeanWords.nextUpper
      ⦃ q => q.1.val = -32 ∧ q.2.val = -32 ⦄ :=
  WP.spec_mono (upper_range_spec _ _ _ _ _) fun _ bounds =>
    ⟨bounds.1.trans (by decide), bounds.2.trans (by decide)⟩

private def sharpEndpoints (i : Fin 6) : ℝ × ℝ :=
  let h := observationWidth (levels i).val
  let radius := (434 / coefficientDivisor) / 2 * (3 / h)
  ⟨-h ^ 2 + ((endpoints i).1.val / (2 : ℝ) ^ 45 - radius),
    -h ^ 2 + ((endpoints i).2.val / (2 : ℝ) ^ 45 + radius)⟩

/-- With the exact five-mean boxes for this fixture, the checked midpoint
interval and the nonzero mismatch enclose a positive sharp mean. Reversal
negates and exchanges the endpoints. Each width is at most h²/2. -/
theorem uniform1_b24_signed_sharp (i : Fin 6) :
    let h := observationWidth (levels i).val
    let sharp := upperSharpMean h (horizontalFlux 1 pressure)
    let reverseSharp := upperSharpMean h (fun z => -horizontalFlux 1 pressure z)
    let lo := (sharpEndpoints i).1
    let hi := (sharpEndpoints i).2
    0 < lo ∧ hi - lo ≤ h ^ 2 / 2 ∧ lo ≤ sharp ∧ sharp ≤ hi ∧
      -hi ≤ reverseSharp ∧ reverseSharp ≤ -lo ∧ reverseSharp < 0 := by
  let h := observationWidth (levels i).val
  have hh : 0 < h := observationWidth_pos (levels i).val
  have certificate := upper_sharp_range_of_checked_pairing aWord bWord cWord dWord (levels i)
    (endpoints i).1 (endpoints i).2 (uniform1_b24_accepts i).1 trueMeanWords
    (show 0 < 4 / h ^ 3 by positivity) (true_mean_box hh) uniform1_b24_mismatch.2
  obtain ⟨q, returned, bounds⟩ := WP.spec_imp_exists certificate
  have rawRow := true_row_numerator
  rw [returned, WP.spec_ok] at rawRow
  have rowValue (word : ℤ) (hw : word = -32) :
      1 / h * ((word : ℝ) / (8 * (4 / h ^ 3))) = -h ^ 2 := by
    rw [hw]
    field_simp
    norm_num
  rw [rowValue _ rawRow.1, rowValue _ rawRow.2] at bounds
  have margins : 0 < (sharpEndpoints i).1 ∧
      (sharpEndpoints i).2 - (sharpEndpoints i).1 ≤ h ^ 2 / 2 := by
    fin_cases i <;> norm_num [sharpEndpoints, h, observationWidth, levels, endpoints,
      coefficientDivisor, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
  have reversed : upperSharpMean h (fun z => -horizontalFlux 1 pressure z) =
      -upperSharpMean h (horizontalFlux 1 pressure) := by
    simp only [upperSharpMean, intervalIntegral.integral_neg, neg_div]
  dsimp only
  rw [reversed]
  exact ⟨margins.1, margins.2, bounds.1, bounds.2,
    neg_le_neg bounds.2, neg_le_neg bounds.1, neg_neg_of_pos (margins.1.trans_le bounds.1)⟩

end

end Navier.HangingFaceFluxSource.MidpointPairing
