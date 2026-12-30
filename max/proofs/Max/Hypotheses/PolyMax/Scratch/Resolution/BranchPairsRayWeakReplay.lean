import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakOutside

/-! # A complete two-price replay on one linear sample

Fix the size and an arbitrary positive test tolerance ε. Choose the
weakness depth and site separation before prescribing the relative
depth d or the angular budget L. The same array and the same 2m
named starts then have the following two accounts.

* At ε no start survives and at least m/2 terminal area is unpaid.
* At a single explicit τ with 500τ < ε every start survives. All
  regular paths and finite limits outside one horizontal band have
  checked models from one menu. Both total entry exposure and unpaid
  terminal area are at most 2m / 2^(L+3). The original strip loses
  no terminal at all.

This sample has n−2 names with n=2m+2. Even including every root in
the local ball yields only n−1, so the cardinality hypothesis of
DeleteWitness.Hard fails at fixed rate and large n, as proved in
BranchPairsRayWeakDebit.insufficient. No claim about charge-reversal
companions or global maximality is needed for this replay.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakReplay

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayRoute
open BranchPairsRayWeakFloor BranchPairsRayWeakFlows BranchPairsRayWeakOutside
open BranchPairsRayWeakWide BranchPairsRayWeakLast BranchPairsRayWeakLevel
open PolyMax.Diagonal RayTrace RayAngle RayIntegral RaySurface RayPartition
open PolyMax.Diagonal JointWeakFloor JointWeakUse JointWeakDebit
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m e d L : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s R h δ τ ε : ℝ} {M : Menu (N m)}

def width (L : ℕ) := ((2:ℝ)^(L+3))⁻¹

theorem size (L : ℕ) : 0 < width L ∧ width L ≤ 1/2 := by
  unfold width
  refine ⟨by positivity,?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num)
    (by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ L+3 by omega)))

theorem price (L : ℕ) : ENNReal.ofReal (width L) = ((2:ℝ≥0∞)^(L+3))⁻¹ := by
  rw [width,ENNReal.ofReal_inv_of_pos (show (0:ℝ) < 2^(L+3) by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]

theorem pay (L : ℕ) : 2^L * ENNReal.ofReal (width L) ≤ 1 := by
  rw [price]
  refine le_trans (mul_le_mul_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) (show L ≤ L+3 by omega)) _) ?_
  exact (ENNReal.mul_inv_cancel (by positivity) (by finiteness)).le

structure Record (a : Data (N m)) (z : Fin (2*m) → Space) (ε s : ℝ) (d L : ℕ)
    (M : Menu (N m)) (R h δ : ℝ) (b : Basin a z (bill (N m) s d) R h δ) : Prop where
  floor : Floor a.1 a.2 (priceAt a.2 s)
  smaller : 500 * priceAt a.2 s < ε
  menu : Valid a.1 a.2 d M
  count : (rows z).card = 2*m
  high : starts a.1 a.2 ε d (rows z) = ∅
  high_unpaid : ∀ M', unpaid b ε d M' = last b
  many : ∀ v ∈ strip, (m : ℝ≥0∞) ≤ number (last b) (bearing a.1 a.2) v
  high_mass : (m : ℝ≥0∞) / 2 ≤ mass a (last b)
  low : keep a.1 a.2 (priceAt a.2 s) d L (rows z) = rows z
  joint : volume (omitted a.1 a.2 (priceAt a.2 s) d (rows z)) ≤ ((2:ℝ≥0∞)^(L+3))⁻¹
  debit : ∑ j, volume (JointWeakEntry.exposed a.1 a.2 (priceAt a.2 s) d (z j)) ≤
    ((2*m:ℕ):ℝ≥0∞) / 2^(L+3)
  covers : ∀ v ∈ window (width L), ∀ j, Protected a.1 a.2 (priceAt a.2 s) d M v (z j)
  low_unpaid : unpaid b (priceAt a.2 s) d M = ∅
  residual : BranchPairsRayWeakBand.charge a.1 a.2 (remaining b (priceAt a.2 s) d M) ≤
    ((2*m:ℕ):ℝ≥0∞) / 2^(L+3)

theorem certify (sp : 0 < s) (hp : 0 < h) (hi : 250 ≤ 2^e * ε)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (stay : Stays a z h (width L))
    (models : Valid a.1 a.2 d M) :
    Record a z ε s d L M R h δ b := by
  have floor := BranchPairsRayWeakLevel.actual sp hp test
  have loc : (0:Space) ∈ zone m h := Metric.mem_closedBall_self (by positivity)
  have tiny := compare (test.2 0 loc).1 (b.low _ loc).off floor hi
  obtain ⟨card,empty,_⟩ := initial hp hi sp test b floor
  refine ⟨floor,tiny,models,card,empty,refuse hi test b d,fun _ h => many b h,charge b,
    retain sp hp test b floor stay (pay L),(shared sp test floor stay).trans_eq (price L),
    ?_,fun _ h => certified sp test floor stay models h,paid sp test b floor models,?_⟩
  · rw [div_eq_mul_inv,← price]
    exact total sp test floor stay
  rw [div_eq_mul_inv,← price]
  exact left sp test b floor stay models

theorem actual (m : ℕ) (mp : 0 < m) (ep : 0 < ε) :
    ∃ (e : ℕ) (s : ℝ), 250 ≤ 2^e * ε ∧ 0 < s ∧ s ≤ 1 ∧ ∀ d L,
      ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ) (M : Menu (N m)),
        0 < R ∧ 0 < h ∧ 0 < δ ∧ (∑ i, a.2 i) ≠ 0 ∧
        Replay (layout e s) a (bill (N m) s d) R h δ ∧
        ∃ b : Basin a z (bill (N m) s d) R h δ, Record a z ε s d L M R h δ b := by
  obtain ⟨e,big⟩ := pow_unbounded_of_one_lt (250/ε) (by norm_num : (1:ℝ) < 2)
  have hi := ((div_lt_iff₀ ep).mp big).le
  obtain ⟨s,sp,le,pick⟩ := BranchPairsRayWeakRealize.actual m e mp
  refine ⟨e,s,hi,sp,le,fun d L => ?_⟩
  obtain ⟨a,z,R,h,δ,rp,hp,dp,test,b,stay⟩ :=
    pick (bill (N m) s d) (width L) (size L).1 (size L).2
  obtain ⟨M,models⟩ := menu a.1 a.2 d
  exact ⟨a,z,R,h,δ,M,rp,hp,dp,net test,test,b,certify sp hp hi test b stay models⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakReplay
