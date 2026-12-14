import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesData
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoTable
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourChecked
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualReality
import Navier.Stokes3Analytic.Reference.SignedBounds


/-! Closed first-slab degree-zero cap with exact prices on the complete smaller carrier. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedCorrection (ArchiveRow RawIndex firstRows firstCoefficients archived_initial)
open ArchivedContinuation (first)
open ArchivedCaps (first_nodup_keys first_finite first_coefficients coefficients amplitude mode rowValue)

set_option autoImplicit false

private def zeroTables (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 0 then firstZeroBuckets else grouped firstRows p q fun _ => true

private theorem first_buckets : grouped firstRows 0 0 (fun _ => true) = firstZeroBuckets := by
  with_unfolding_all decide

private theorem zero_tables_sound (p q : Fin 4) : zeroTables p q = grouped firstRows p q (fun _ => true) := by
  by_cases same : p = 0 ∧ q = 0
  · obtain ⟨rfl,rfl⟩ := same
    simp [zeroTables, first_buckets]
  · simp [zeroTables, same]

private theorem price_checks : firstZeroPriceWords.all (priceChecks firstRows zeroTables 0) = true := by
  with_unfolding_all decide

private theorem price_keys : firstZeroPriceWords.map Prod.fst = positiveKeys 2 := by
  with_unfolding_all decide

private theorem price_nodup : (firstZeroPriceWords.map Prod.fst).Nodup := by decide
private theorem price_total : (firstZeroPriceWords.map Prod.snd).sum = 10290831794 := by decide

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide

private def degreeOneSupport (row : ArchiveRow) : Bool :=
  decide (indexNorm row.index.mode ≤ 2 ∨ ∀ i : Fin 3, amplitude row 1 i = 0)

private theorem degreeOneSupport_ok : firstRows.all degreeOneSupport = true := by
  with_unfolding_all decide

private theorem first_one_finite : OnCarrier (carrier fixtureK 2) (first.coeff 1) := by
  classical
  intro l outside
  by_cases isZero : l = 0
  · subst l
    exact first_finite 1 0 (zero_not_carrier determinant)
  · change firstCoefficients 1 l = 0
    rw [first_coefficients]
    unfold coefficients
    apply Finset.sum_eq_zero
    intro row inside
    by_cases same : l = mode row
    · rw [if_pos same]
      have checked : indexNorm row.index.mode ≤ 2 ∨ ∀ i : Fin 3, amplitude row 1 i = 0 :=
        of_decide_eq_true (List.all_eq_true.mp degreeOneSupport_ok row (List.mem_toFinset.mp inside))
      rcases checked with small | zero
      · exfalso
        apply outside
        rw [same]
        have nonzero : mode row ≠ 0 := by simpa only [← same] using isZero
        exact frequency_mem_carrier_of_bound fixtureK row.index.mode nonzero small
      · have amp : EnergyBasis.vecC (amplitude row 1) = 0 := by ext i; simp [EnergyBasis.vecC, zero i]
        simp [rowValue, amp]
    · exact if_neg same

private noncomputable def firstZeroResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 0

private theorem first_zero_finite : OnCarrier (carrier fixtureK 2) firstZeroResidual := by
  have conv := Residual.B_onCarrier PrimarySeeds.velocity_onCarrier PrimarySeeds.velocity_onCarrier fixtureLengths
  have convZero := B_meanZero fixtureLengths PrimarySeeds.velocity PrimarySeeds.velocity
  have convOrder : OnCarrier (carrier fixtureK 2) (B fixtureLengths PrimarySeeds.velocity PrimarySeeds.velocity) :=
    (onCarrier_erase_zero conv convZero).mono fun l inside =>
      residual_carrier_subset fixtureK 1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp inside).1,
        Finset.mem_union_right _ (Finset.mem_erase.mp inside).2⟩)
  have formula : firstZeroResidual = first.coeff 1 + B fixtureLengths PrimarySeeds.velocity PrimarySeeds.velocity := by
    change (2 / (2 : ℝ)) • first.coeff 1 +
      Residual.diagonal (1 / 20) fixtureLengths (first.coeff 0 - PrimarySeeds.velocity) +
      B fixtureLengths (first.coeff 0) (first.coeff 0) = _
    have initial : first.coeff 0 = PrimarySeeds.velocity := archived_initial
    rw [initial, sub_self]
    have zero : Residual.diagonal (1 / 20) fixtureLengths 0 = 0 := by ext l i; simp [Residual.diagonal]
    norm_num [zero]
  rw [formula]
  exact first_one_finite.add convOrder

private theorem list_covers {N : ℕ} {entries : List PriceWord} (keys : entries.map Prod.fst = positiveKeys N) :
    rawModes N = entries.toFinset.image (fun entry => entry.1.mode) := by
  classical
  ext m
  constructor
  · intro hm
    let k : RawIndex := (m 0, m 1, m 2)
    have eq : k.mode = m := by funext i; fin_cases i <;> rfl
    have base : k ∈ positiveKeys N := mem_positiveKeys.mpr (eq.symm ▸ hm)
    rw [← keys] at base
    obtain ⟨entry, inside, keyed⟩ := List.mem_map.mp base
    exact Finset.mem_image.mpr ⟨entry, List.mem_toFinset.mpr inside, keyed ▸ eq⟩
  · intro hm
    obtain ⟨entry, inside, rfl⟩ := Finset.mem_image.mp hm
    apply mem_positiveKeys.mp
    rw [← keys]
    exact List.mem_map.mpr ⟨entry, List.mem_toFinset.mp inside, rfl⟩

private theorem price_index_inj {entries : List PriceWord} (unique : (entries.map Prod.fst).Nodup)
    {a b : PriceWord} (ha : a ∈ entries.toFinset) (hb : b ∈ entries.toFinset)
    (equal : a.1.mode = b.1.mode) : a = b := by
  have keys : a.1 = b.1 := Prod.ext (congrFun equal 0)
    (Prod.ext (congrFun equal 1) (congrFun equal 2))
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique
    a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) keys

private theorem even_norm {z : Coeff} (real : IsReal z) (l : Mode) : ‖z (-l)‖ = ‖z l‖ := by
  have conj : z (-l) = WithLp.toLp 2 (fun i => starRingEnd ℂ (z l i)) := by
    ext i
    exact real l i
  rw [conj]
  exact norm_conjugate (fun i => z l i)

private theorem signed_sum_le {N : ℕ} {z : Coeff} {S : Finset Mode} {entries : List PriceWord}
    (keys : entries.map Prod.fst = positiveKeys N) (unique : (entries.map Prod.fst).Nodup)
    (full : OnCarrier S z) (support : OnCarrier (carrier fixtureK N) z) (real : IsReal z)
    (priced : ∀ entry ∈ entries.toFinset, ‖z (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ)) :
    (∑ l ∈ S, ‖z l‖) ≤ 2 * (q80 (entries.map Prod.snd).sum : ℝ) := by
  classical
  rw [← DegreeTwoFixtureExistence.normRho_zero_eq_sum full,
    DegreeTwoFixtureExistence.normRho_zero_eq_sum support,
    SignedBounds.sum_carrier_eq_twice determinant (even_norm real)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [list_covers keys, Finset.sum_image (fun a ha b hb same => price_index_inj unique ha hb same)]
  have cost : (∑ entry ∈ entries.toFinset, (q80 entry.2 : ℝ)) = (q80 (entries.map Prod.snd).sum : ℝ) := by
    simp only [q80, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [← Finset.sum_div, ← Nat.cast_sum, List.sum_toFinset _ (List.Nodup.of_map Prod.fst unique)]
  exact (Finset.sum_le_sum priced).trans_eq cost

private theorem price_row {entry : PriceWord} (member : entry ∈ firstZeroPriceWords.toFinset) :
    ‖firstZeroResidual (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  rw [firstZeroResidual, first_at, norm_smul, norm_character, one_mul]
  exact checked_price first_nodup_keys (fun _ => true) zero_tables_sound rfl
    (List.all_eq_true.mp price_checks entry (List.mem_toFinset.mp member))

/-- All first-slab degree-zero residual modes are priced, including both signs and padded zeros. -/
theorem first_zero_cap :
    (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 0 l‖) ≤
        first.defectCap 0 := by
  have full : OnCarrier (first.residualCarrier (carrier fixtureK 1)) firstZeroResidual := first_supported 0
  have bound := signed_sum_le price_keys price_nodup full first_zero_finite (first_real 0) (fun _ => price_row)
  rw [price_total] at bound
  refine bound.trans ?_
  change 2 * (q80 10290831794 : ℝ) ≤ (1 : ℝ) / 10 ^ 9
  norm_num [q80]

private def oneTables (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 1 then firstOneBuckets01
  else if p = 1 ∧ q = 0 then firstOneBuckets10
  else grouped firstRows p q fun _ => true

private theorem first_one_01 : grouped firstRows 0 1 (fun _ => true) = firstOneBuckets01 := by
  with_unfolding_all decide

private theorem first_one_10 : grouped firstRows 1 0 (fun _ => true) = firstOneBuckets10 := by
  with_unfolding_all decide

private theorem one_tables_sound (p q : Fin 4) : oneTables p q = grouped firstRows p q (fun _ => true) := by
  by_cases firstPair : p = 0 ∧ q = 1
  · obtain ⟨rfl,rfl⟩ := firstPair
    simp [oneTables, first_one_01]
  · by_cases secondPair : p = 1 ∧ q = 0
    · obtain ⟨rfl,rfl⟩ := secondPair
      simp [oneTables, first_one_10]
    · simp [oneTables, firstPair, secondPair]

private def chunkA := firstOnePriceWords.take 8
private def chunkB := (firstOnePriceWords.drop 8).take 8
private def chunkC := (firstOnePriceWords.drop 16).take 8
private def chunkD := firstOnePriceWords.drop 24

private theorem one_chunkA : chunkA.all (priceChecks firstRows oneTables 1) = true := by with_unfolding_all decide
private theorem one_chunkB : chunkB.all (priceChecks firstRows oneTables 1) = true := by with_unfolding_all decide
private theorem one_chunkC : chunkC.all (priceChecks firstRows oneTables 1) = true := by with_unfolding_all decide
private theorem one_chunkD : chunkD.all (priceChecks firstRows oneTables 1) = true := by with_unfolding_all decide

private theorem one_checks : firstOnePriceWords.all (priceChecks firstRows oneTables 1) = true := by
  have partition : firstOnePriceWords = chunkA ++ chunkB ++ chunkC ++ chunkD := by decide
  rw [partition]
  simp [List.all_append, one_chunkA, one_chunkB, one_chunkC, one_chunkD]

private theorem one_keys : firstOnePriceWords.map Prod.fst = positiveKeys 3 := by with_unfolding_all decide
private theorem one_nodup : (firstOnePriceWords.map Prod.fst).Nodup := by decide
private theorem one_total : (firstOnePriceWords.map Prod.snd).sum = 84964417575 := by decide

private theorem B_on_order_sum {a b : Coeff} {N M : ℕ}
    (left : OnCarrier (carrier fixtureK N) a) (right : OnCarrier (carrier fixtureK M) b) :
    OnCarrier (carrier fixtureK (N + M)) (B fixtureLengths a b) := by
  classical
  apply (onCarrier_erase_zero (Residual.B_onCarrier left right fixtureLengths) (B_meanZero _ _ _)).mono
  intro l inside
  obtain ⟨nonzero, sum⟩ := Finset.mem_erase.mp inside
  obtain ⟨pair, pairIn, rfl⟩ := Finset.mem_image.mp sum
  obtain ⟨m, left_eq, mBound⟩ := carrier_raw (Finset.mem_product.mp pairIn).1
  obtain ⟨n, right_eq, nBound⟩ := carrier_raw (Finset.mem_product.mp pairIn).2
  rw [← left_eq, ← right_eq, ← frequency_add]
  apply frequency_mem_carrier_of_bound
  · rwa [frequency_add, left_eq, right_eq]
  · simpa only [Nat.cast_add] using (indexNorm_add_le m n).trans (add_le_add mBound nBound)

private noncomputable def firstOneResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 1

private theorem first_one_residual_finite : OnCarrier (carrier fixtureK 3) firstOneResidual := by
  have formula : firstOneResidual = (2 : ℝ) • first.coeff 2 +
      Residual.diagonal (1 / 20) fixtureLengths (first.coeff 1) +
      (B fixtureLengths PrimarySeeds.velocity (first.coeff 1) +
        B fixtureLengths (first.coeff 1) PrimarySeeds.velocity) := by
    change (4 / (2 : ℝ)) • first.coeff 2 + _ +
      (B fixtureLengths (first.coeff 0) (first.coeff 1) + B fixtureLengths (first.coeff 1) (first.coeff 0)) = _
    have initial : first.coeff 0 = PrimarySeeds.velocity := archived_initial
    rw [initial]
    norm_num
  rw [formula]
  refine ((Residual.real_smul_onCarrier (first_finite 2) 2).add
    (Residual.diagonal_onCarrier (first_finite 1) _ _)).add ?_
  have left := B_on_order_sum (N := 1) (M := 2) PrimarySeeds.velocity_onCarrier first_one_finite
  have right := B_on_order_sum (N := 2) (M := 1) first_one_finite PrimarySeeds.velocity_onCarrier
  change OnCarrier (carrier fixtureK 3) _ at left right
  exact left.add right

private theorem one_price_row {entry : PriceWord} (member : entry ∈ firstOnePriceWords.toFinset) :
    ‖firstOneResidual (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  rw [firstOneResidual, first_at, norm_smul, norm_character, one_mul]
  exact checked_price first_nodup_keys (fun _ => true) one_tables_sound rfl
    (List.all_eq_true.mp one_checks entry (List.mem_toFinset.mp member))

/-- The complete first-slab degree-one cap preserves both ordered time-pair tables. -/
theorem first_one_cap :
    (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 1 l‖) ≤
        first.defectCap 1 := by
  have full : OnCarrier (first.residualCarrier (carrier fixtureK 1)) firstOneResidual := first_supported 1
  have bound := signed_sum_le one_keys one_nodup full first_one_residual_finite (first_real 1) (fun _ => one_price_row)
  rw [one_total] at bound
  refine bound.trans ?_
  change 2 * (q80 84964417575 : ℝ) ≤ (1 : ℝ) / 10 ^ 9
  norm_num [q80]

/-- Only the price sums from degrees two through four remain. -/
theorem first_caps_of_remaining_prices
    (middle : ∀ d : Fin 7, 2 ≤ d.val → d.val ≤ 4 →
      (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff d l‖) ≤
          first.defectCap d) :
    first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply ArchivedCaps.first_caps
  intro d
  fin_cases d
  · exact first_zero_cap
  · exact first_one_cap
  · exact middle 2 (by decide) (by decide)
  · exact middle 3 (by decide) (by decide)
  · exact middle 4 (by decide) (by decide)
  · change (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 5 l‖) ≤ (0 : ℝ)
    rw [first_tail_zero.1]
    simp
  · change (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 6 l‖) ≤ (0 : ℝ)
    rw [first_tail_zero.2]
    simp

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_zero_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_zero_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_remaining_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_remaining_prices

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_one_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_one_cap

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedCorrection (archived_initial first_cubic_zero)
open ArchivedContinuation (first)

private noncomputable def firstTwoResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 2

private theorem first_two_finite : OnCarrier (carrier fixtureK 4) firstTwoResidual := by
  have formula : firstTwoResidual = Residual.diagonal (1 / 20) fixtureLengths (first.coeff 2) +
      (B fixtureLengths PrimarySeeds.velocity (first.coeff 2) +
        B fixtureLengths (first.coeff 1) (first.coeff 1) +
        B fixtureLengths (first.coeff 2) PrimarySeeds.velocity) := by
    change (6 / (2 : ℝ)) • first.coeff 3 + _ +
      (B fixtureLengths (first.coeff 0) (first.coeff 2) +
        B fixtureLengths (first.coeff 1) (first.coeff 1) +
        B fixtureLengths (first.coeff 2) (first.coeff 0)) = _
    have initial : first.coeff 0 = PrimarySeeds.velocity := archived_initial
    have cubic : first.coeff 3 = 0 := first_cubic_zero
    rw [initial, cubic, smul_zero, zero_add]
  rw [formula]
  have quadratic := ArchivedCaps.first_finite 2
  have wide : OnCarrier (carrier fixtureK 4) (first.coeff 2) := quadratic.mono fun l inside => by
    obtain ⟨m, equal, bound⟩ := carrier_raw inside
    rw [← equal]
    exact frequency_mem_carrier_of_bound fixtureK m
      (by rw [equal]; exact fun zero => zero_not_carrier determinant (zero ▸ inside))
      (bound.trans (by norm_num))
  have left := B_on_order_sum (N := 1) (M := 3) PrimarySeeds.velocity_onCarrier quadratic
  have middle := B_on_order_sum (N := 2) (M := 2) first_one_finite first_one_finite
  have right := B_on_order_sum (N := 3) (M := 1) quadratic PrimarySeeds.velocity_onCarrier
  change OnCarrier (carrier fixtureK 4) _ at left middle right
  exact (Residual.diagonal_onCarrier wide _ _).add ((left.add middle).add right)

/-- Degree two uses all three time-pair orders and zero padding outside order four. -/
theorem first_two_cap :
    (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 2 l‖) ≤
        first.defectCap 2 := by
  have full : OnCarrier (first.residualCarrier (carrier fixtureK 1)) firstTwoResidual := first_supported 2
  have bound := signed_sum_le two_prices_keys two_prices_nodup full first_two_finite (first_real 2)
    (fun _ => two_prices_row)
  rw [two_prices_total] at bound
  refine bound.trans ?_
  change 2 * (q80 2842881806675521039938189 : ℝ) ≤ (4704 / 1000 : ℝ)
  norm_num [q80]

/-- Only the first-slab residual prices for degrees three and four remain. -/
theorem first_caps_of_high_prices
    (high : ∀ d : Fin 7, 3 ≤ d.val → d.val ≤ 4 →
      (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff d l‖) ≤
          first.defectCap d) :
    first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply first_caps_of_remaining_prices
  intro d low upper
  by_cases equal : d = 2
  · rw [equal]
    exact first_two_cap
  · apply high d _ upper
    have distinct : d.val ≠ 2 := fun h => equal (Fin.ext h)
    omega

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_two_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_two_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_high_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_high_prices

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedCorrection (first_cubic_zero)
open ArchivedContinuation (first)

private noncomputable def firstThreeResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 3

private theorem first_three_finite : OnCarrier (carrier fixtureK 5) firstThreeResidual := by
  have formula : firstThreeResidual =
      B fixtureLengths (first.coeff 1) (first.coeff 2) +
        B fixtureLengths (first.coeff 2) (first.coeff 1) := by
    have cubic : first.coeff 3 = 0 := first_cubic_zero
    funext l
    change Residual.diagonal (1 / 20) fixtureLengths (first.coeff 3) l +
      (B fixtureLengths (first.coeff 0) (first.coeff 3) l +
        B fixtureLengths (first.coeff 1) (first.coeff 2) l +
        B fixtureLengths (first.coeff 2) (first.coeff 1) l +
        B fixtureLengths (first.coeff 3) (first.coeff 0) l) = _
    simp [cubic, Residual.diagonal, Local.B_zero_left, Local.B_zero_right]
  rw [formula]
  have quadratic := ArchivedCaps.first_finite 2
  have left := B_on_order_sum (N := 2) (M := 3) first_one_finite quadratic
  have right := B_on_order_sum (N := 3) (M := 2) quadratic first_one_finite
  change OnCarrier (carrier fixtureK 5) _ at left right
  exact left.add right

/-- Degree three retains both mixed orders and vanishes outside the order-five carrier. -/
theorem first_three_cap :
    (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 3 l‖) ≤
        first.defectCap 3 := by
  have full : OnCarrier (first.residualCarrier (carrier fixtureK 1)) firstThreeResidual := first_supported 3
  have bound := signed_sum_le first_three_keys first_three_nodup full first_three_finite (first_real 3)
    (fun _ => first_three_row)
  rw [first_three_total] at bound
  refine bound.trans ?_
  change 2 * (q80 330769235480560537791989 : ℝ) ≤ (548 / 1000 : ℝ)
  norm_num [q80]

/-- The exact first-slab fourth-degree residual cap completes the first slab. -/
theorem first_caps_of_degree_four
    (fourth : (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 4 l‖) ≤
          first.defectCap 4) :
    first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply first_caps_of_high_prices
  intro d lower upper
  have possible : d.val = 3 ∨ d.val = 4 := by omega
  rcases possible with three | four
  · have equal : d = 3 := Fin.ext three
    rw [equal]
    exact first_three_cap
  · have equal : d = 4 := Fin.ext four
    rw [equal]
    exact fourth

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_three_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_three_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_degree_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_degree_four

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedCorrection (first_cubic_zero)
open ArchivedContinuation (first)

private noncomputable def firstFourResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 4

private theorem first_four_finite : OnCarrier (carrier fixtureK 6) firstFourResidual := by
  have formula : firstFourResidual = B fixtureLengths (first.coeff 2) (first.coeff 2) := by
    have cubic : first.coeff 3 = 0 := first_cubic_zero
    funext l
    change (0 : Coeff) l +
      (B fixtureLengths (first.coeff 1) (first.coeff 3) l +
        B fixtureLengths (first.coeff 2) (first.coeff 2) l +
        B fixtureLengths (first.coeff 3) (first.coeff 1) l) = _
    simp [cubic, Local.B_zero_left, Local.B_zero_right]
  rw [formula]
  have quadratic := ArchivedCaps.first_finite 2
  have convolution := B_on_order_sum (N := 3) (M := 3) quadratic quadratic
  change OnCarrier (carrier fixtureK 6) _ at convolution
  exact convolution

/-- The terminal convolution power uses every ordered pair of signed quadratic modes. -/
theorem first_four_cap :
    (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 4 l‖) ≤
        first.defectCap 4 := by
  have full : OnCarrier (first.residualCarrier (carrier fixtureK 1)) firstFourResidual := first_supported 4
  have bound := signed_sum_le FirstFour.keys FirstFour.unique full first_four_finite (first_real 4)
    (fun _ => FirstFour.row)
  rw [FirstFour.total] at bound
  refine bound.trans ?_
  change 2 * (q80 298528959631390099949676 : ℝ) ≤ (494 / 1000 : ℝ)
  norm_num [q80]

/-- The original first archived slab supplies all of its continuation cap fields. -/
theorem first_caps_verified : first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  first_caps_of_degree_four first_four_cap

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_four_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_four_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_verified

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedContinuation (second)

private theorem fixture_carrier_mono {M N : ℕ} (width : M ≤ N) :
    carrier fixtureK M ⊆ carrier fixtureK N := by
  intro l inside
  obtain ⟨m, equal, bound⟩ := carrier_raw inside
  rw [← equal]
  exact frequency_mem_carrier_of_bound fixtureK m
    (by rw [equal]; exact fun zero => zero_not_carrier determinant (zero ▸ inside))
    (bound.trans (by exact_mod_cast width))

private noncomputable def secondZeroResidual : Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 0

private theorem degree_zero_finite {c : Fin 4 → Coeff}
    (finite : ∀ q, OnCarrier (carrier fixtureK 3) (c q)) :
    OnCarrier (carrier fixtureK 6)
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 0) := by
  change OnCarrier (carrier fixtureK 6)
    (((2 / (2 : ℝ)) • c 1 + Residual.diagonal (1 / 20) fixtureLengths (c 0 - PrimarySeeds.velocity)) +
      B fixtureLengths (c 0) (c 0))
  have rate := Residual.real_smul_onCarrier (finite 1) ((2 : ℝ) / 2)
  have force := PrimarySeeds.velocity_onCarrier.mono (fixture_carrier_mono (M := 1) (N := 3) (by decide))
  have viscous := Residual.diagonal_onCarrier ((finite 0).sub force) (1 / 20) fixtureLengths
  have linear := (rate.add viscous).mono (fixture_carrier_mono (M := 3) (N := 6) (by decide))
  have convection := B_on_order_sum (N := 3) (M := 3) (finite 0) (finite 0)
  change OnCarrier (carrier fixtureK 6) _ at convection
  exact linear.add convection

/-- Degree zero uses the exact second anchor, its derivative and the unchanged original force. -/
theorem second_zero_cap :
    (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 0 l‖) ≤
        second.defectCap 0 := by
  have full : OnCarrier (second.residualCarrier (carrier fixtureK 1)) secondZeroResidual := second_supported 0
  have support : OnCarrier (carrier fixtureK 6) secondZeroResidual :=
    degree_zero_finite ArchivedCaps.second_finite
  have bound := signed_sum_le SecondZero.keys SecondZero.unique full support (second_real 0)
    (fun _ => SecondZero.row)
  rw [SecondZero.total] at bound
  refine bound.trans ?_
  change 2 * (q80 339264065133060314520 : ℝ) ≤ (562 / 10 ^ 6 : ℝ)
  norm_num [q80]

/-- The only remaining second-slab caps are the positive convolution powers through four. -/
theorem second_caps_of_remaining_prices
    (remaining : ∀ d : Fin 7, 1 ≤ d.val → d.val ≤ 4 →
      (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff d l‖) ≤
          second.defectCap d) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply ArchivedCaps.second_caps
  intro d
  fin_cases d
  · exact second_zero_cap
  · exact remaining 1 (by decide) (by decide)
  · exact remaining 2 (by decide) (by decide)
  · exact remaining 3 (by decide) (by decide)
  · exact remaining 4 (by decide) (by decide)
  · change (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 5 l‖) ≤ (0 : ℝ)
    rw [second_tail_zero.1]
    simp
  · change (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 6 l‖) ≤ (0 : ℝ)
    rw [second_tail_zero.2]
    simp

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_zero_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_zero_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_remaining_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_remaining_prices

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedContinuation (second)

private theorem degree_one_finite {c : Fin 4 → Coeff}
    (finite : ∀ q, OnCarrier (carrier fixtureK 3) (c q)) :
    OnCarrier (carrier fixtureK 6)
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 1) := by
  change OnCarrier (carrier fixtureK 6)
    (((4 / (2 : ℝ)) • c 2 + Residual.diagonal (1 / 20) fixtureLengths (c 1)) +
      (B fixtureLengths (c 0) (c 1) + B fixtureLengths (c 1) (c 0)))
  have rate := Residual.real_smul_onCarrier (finite 2) ((4 : ℝ) / 2)
  have viscous := Residual.diagonal_onCarrier (finite 1) (1 / 20) fixtureLengths
  have linear := (rate.add viscous).mono (fixture_carrier_mono (M := 3) (N := 6) (by decide))
  have left := B_on_order_sum (N := 3) (M := 3) (finite 0) (finite 1)
  have right := B_on_order_sum (N := 3) (M := 3) (finite 1) (finite 0)
  change OnCarrier (carrier fixtureK 6) _ at left right
  exact linear.add (left.add right)

/-- The second-slab linear power combines both ordered convection pairs with the signed rate and diagonal. -/
theorem second_one_cap :
    (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 1 l‖) ≤
        second.defectCap 1 := by
  have support := degree_one_finite ArchivedCaps.second_finite
  have bound := signed_sum_le SecondOne.keys SecondOne.unique (second_supported 1) support (second_real 1)
    (fun _ => SecondOne.row)
  rw [SecondOne.total] at bound
  refine bound.trans ?_
  change 2 * (q80 19044901059836910356329 : ℝ) ≤ (31508 / 10 ^ 6 : ℝ)
  norm_num [q80]

/-- Only degrees two through four remain in the second archived residual. -/
theorem second_caps_of_high_prices
    (high : ∀ d : Fin 7, 2 ≤ d.val → d.val ≤ 4 →
      (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff d l‖) ≤
          second.defectCap d) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply second_caps_of_remaining_prices
  intro d lower upper
  by_cases equal : d = 1
  · rw [equal]
    exact second_one_cap
  · apply high d _ upper
    have distinct : d.val ≠ 1 := fun h => equal (Fin.ext h)
    omega

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_one_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_one_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_high_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_high_prices

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedContinuation (second)

private theorem degree_two_finite {c : Fin 4 → Coeff}
    (finite : ∀ q, OnCarrier (carrier fixtureK 3) (c q)) :
    OnCarrier (carrier fixtureK 6)
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 2) := by
  change OnCarrier (carrier fixtureK 6)
    (((6 / (2 : ℝ)) • c 3 + Residual.diagonal (1 / 20) fixtureLengths (c 2)) +
      (B fixtureLengths (c 0) (c 2) + B fixtureLengths (c 1) (c 1) + B fixtureLengths (c 2) (c 0)))
  have rate := Residual.real_smul_onCarrier (finite 3) ((6 : ℝ) / 2)
  have viscous := Residual.diagonal_onCarrier (finite 2) (1 / 20) fixtureLengths
  have linear := (rate.add viscous).mono (fixture_carrier_mono (M := 3) (N := 6) (by decide))
  have left := B_on_order_sum (N := 3) (M := 3) (finite 0) (finite 2)
  have middle := B_on_order_sum (N := 3) (M := 3) (finite 1) (finite 1)
  have right := B_on_order_sum (N := 3) (M := 3) (finite 2) (finite 0)
  change OnCarrier (carrier fixtureK 6) _ at left middle right
  exact linear.add ((left.add middle).add right)

/-- The second quadratic power keeps all three original ordered sums and the signed diagonal. -/
theorem second_two_cap :
    (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 2 l‖) ≤
        second.defectCap 2 := by
  have support := degree_two_finite ArchivedCaps.second_finite
  have bound := signed_sum_le SecondTwo.keys SecondTwo.unique (second_supported 2) support (second_real 2)
    (fun _ => SecondTwo.row)
  rw [SecondTwo.total] at bound
  refine bound.trans ?_
  change 2 * (q80 2386019149236332775637664 : ℝ) ≤ (3948 / 1000 : ℝ)
  norm_num [q80]

/-- The two highest nonzero powers remain in the second archived residual. -/
theorem second_caps_of_tail_prices
    (tail : ∀ d : Fin 7, 3 ≤ d.val → d.val ≤ 4 →
      (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff d l‖) ≤
          second.defectCap d) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply second_caps_of_high_prices
  intro d lower upper
  by_cases equal : d = 2
  · rw [equal]
    exact second_two_cap
  · apply tail d _ upper
    have distinct : d.val ≠ 2 := fun h => equal (Fin.ext h)
    omega

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_two_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_two_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_tail_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_tail_prices

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedContinuation (second)

private theorem degree_three_finite {c : Fin 4 → Coeff}
    (finite : ∀ q, OnCarrier (carrier fixtureK 3) (c q)) (zeroCubic : c 3 = 0) :
    OnCarrier (carrier fixtureK 6)
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 3) := by
  have formula : Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 3 =
      B fixtureLengths (c 1) (c 2) + B fixtureLengths (c 2) (c 1) := by
    funext l
    change Residual.diagonal (1 / 20) fixtureLengths (c 3) l +
      (B fixtureLengths (c 0) (c 3) l + B fixtureLengths (c 1) (c 2) l +
        B fixtureLengths (c 2) (c 1) l + B fixtureLengths (c 3) (c 0) l) = _
    simp [zeroCubic, Residual.diagonal, Local.B_zero_left, Local.B_zero_right]
  rw [formula]
  have left := B_on_order_sum (N := 3) (M := 3) (finite 1) (finite 2)
  have right := B_on_order_sum (N := 3) (M := 3) (finite 2) (finite 1)
  change OnCarrier (carrier fixtureK 6) _ at left right
  exact left.add right

/-- The third power keeps both original signed mixed convection orders. -/
theorem second_three_cap :
    (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 3 l‖) ≤
        second.defectCap 3 := by
  have cubic : second.coeff 3 = 0 := ArchivedCorrection.second_cubic_zero
  have support := degree_three_finite ArchivedCaps.second_finite cubic
  have bound := signed_sum_le SecondThree.keys SecondThree.unique (second_supported 3) support (second_real 3)
    (fun _ => SecondThree.row)
  rw [SecondThree.total] at bound
  refine bound.trans ?_
  change 2 * (q80 274195030532395620145011 : ℝ) ≤ (454 / 1000 : ℝ)
  norm_num [q80]

/-- The fourth-degree inequality is the only remaining cap for the second slab. -/
theorem second_caps_of_degree_four
    (fourth : (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
        ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 4 l‖) ≤
          second.defectCap 4) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) := by
  apply second_caps_of_tail_prices
  intro d lower upper
  have possible : d.val = 3 ∨ d.val = 4 := by omega
  rcases possible with three | four
  · have equal : d = 3 := Fin.ext three
    rw [equal]
    exact second_three_cap
  · have equal : d = 4 := Fin.ext four
    rw [equal]
    exact fourth

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_three_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_three_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_degree_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_degree_four

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open ArchivedContinuation (second)

private theorem degree_four_finite {c : Fin 4 → Coeff}
    (finite : ∀ q, OnCarrier (carrier fixtureK 3) (c q)) (zeroCubic : c 3 = 0) :
    OnCarrier (carrier fixtureK 6)
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 4) := by
  have formula : Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity c 4 =
      B fixtureLengths (c 2) (c 2) := by
    funext l
    change (0 : Coeff) l +
      (B fixtureLengths (c 1) (c 3) l + B fixtureLengths (c 2) (c 2) l +
        B fixtureLengths (c 3) (c 1) l) = _
    simp [zeroCubic, Local.B_zero_left, Local.B_zero_right]
  rw [formula]
  have convolution := B_on_order_sum (N := 3) (M := 3) (finite 2) (finite 2)
  change OnCarrier (carrier fixtureK 6) _ at convolution
  exact convolution

/-- The last nonzero residual degree is the original ordered quadratic self-convolution. -/
theorem second_four_cap :
    (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 4 l‖) ≤
        second.defectCap 4 := by
  have cubic : second.coeff 3 = 0 := ArchivedCorrection.second_cubic_zero
  have support := degree_four_finite ArchivedCaps.second_finite cubic
  have bound := signed_sum_le SecondFour.keys SecondFour.unique (second_supported 4) support (second_real 4)
    (fun _ => SecondFour.row)
  rw [SecondFour.total] at bound
  refine bound.trans ?_
  change 2 * (q80 232670916783834480494217 : ℝ) ≤ (385 / 1000 : ℝ)
  norm_num [q80]

/-- All continuation caps for the exact second archive polynomial are verified. -/
theorem second_caps_verified : second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  second_caps_of_degree_four second_four_cap

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_four_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_four_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_verified
