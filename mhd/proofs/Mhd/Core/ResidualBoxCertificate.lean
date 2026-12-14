import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Signed residual information for one connected component -/

namespace Mhd.ResidualBoxCertificate

open scoped BigOperators

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Coordinate radii enclose the actual incidence, which balances on each component. -/
def BalancedBox (radius b : V → ℝ) : Prop :=
  (∑ v, b v) = 0 ∧ ∀ v, |b v| ≤ radius v

def pairing (a b : V → ℝ) : ℝ := ∑ v, a v * b v

noncomputable def centeredBound (radius a : V → ℝ) (γ : ℝ) : ℝ :=
  ∑ v, radius v * |a v - γ|

/-- A supplied center needs no optimality proof to bound a balanced response. -/
theorem abs_pairing_le_centeredBound (radius a b : V → ℝ) (γ : ℝ)
    (h : BalancedBox radius b) : |pairing a b| ≤ centeredBound radius a γ := by
  have shift : (∑ v, (a v - γ) * b v) = pairing a b := by
    simp only [pairing, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h.1,
      mul_zero, sub_zero]
  rw [← shift]
  calc
    |∑ v, (a v - γ) * b v| ≤ ∑ v, |(a v - γ) * b v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ centeredBound radius a γ := Finset.sum_le_sum fun v _ => by
      rw [abs_mul, mul_comm (radius v)]
      exact mul_le_mul_of_nonneg_left (h.2 v) (abs_nonneg _)

/-- Each signed cut multiplier pays for its worse endpoint. Rows can overlap. -/
theorem pairing_le_cutBound (radius a b : V → ℝ) (γ : ℝ) (cut : K → V → ℝ)
    (lo hi multiplier : K → ℝ) (h : BalancedBox radius b)
    (readings : ∀ k, lo k ≤ pairing (cut k) b ∧ pairing (cut k) b ≤ hi k) :
    pairing a b ≤ centeredBound radius (fun v => a v - ∑ k, multiplier k * cut k v) γ +
      ∑ k, max (multiplier k * lo k) (multiplier k * hi k) := by
  have transpose : pairing (fun v => ∑ k, multiplier k * cut k v) b =
      ∑ k, multiplier k * pairing (cut k) b := by
    simp only [pairing, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have split : pairing a b = pairing (fun v => a v - ∑ k, multiplier k * cut k v) b +
      ∑ k, multiplier k * pairing (cut k) b := by
    rw [← transpose]
    simp only [pairing, sub_mul, Finset.sum_sub_distrib, sub_add_cancel]
  rw [split]
  refine add_le_add ((le_abs_self _).trans (abs_pairing_le_centeredBound _ _ _ γ h)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  obtain hk | hk := le_total 0 (multiplier k)
  · exact (mul_le_mul_of_nonneg_left (readings k).2 hk).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (readings k).1 hk).trans (le_max_left _ _)

/-- Total radius strictly below the proposed center. -/
noncomputable def weightBelow (radius a : V → ℝ) (γ : ℝ) : ℝ :=
  ∑ v, if a v < γ then radius v else 0

/-- Total radius strictly above the proposed center. -/
noncomputable def weightAbove (radius a : V → ℝ) (γ : ℝ) : ℝ :=
  ∑ v, if γ < a v then radius v else 0

private noncomputable def tied (radius a : V → ℝ) (γ : ℝ) : ℝ :=
  ∑ v, if a v = γ then radius v else 0

def IsWeightedMedian (radius a : V → ℝ) (γ : ℝ) : Prop :=
  weightBelow radius a γ ≤ (∑ v, radius v) / 2 ∧ weightAbove radius a γ ≤ (∑ v, radius v) / 2

theorem exists_weightedMedian (radius a : V → ℝ) (nonneg : ∀ v, 0 ≤ radius v) :
    ∃ γ, IsWeightedMedian radius a γ := by
  classical
  by_cases hv : Nonempty V
  · let mass := ∑ v, radius v
    let through (x : ℝ) := ∑ v, if a v ≤ x then radius v else 0
    let eligible := Finset.univ.filter fun v => mass / 2 ≤ through (a v)
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun v _ => nonneg v
    obtain ⟨u, _, high⟩ := Finset.exists_max_image Finset.univ a
      (Finset.univ_nonempty_iff.mpr hv)
    have hu : u ∈ eligible := by
      have full : through (a u) = mass := by
        apply Finset.sum_congr rfl
        intro v _
        rw [if_pos (high v (Finset.mem_univ v))]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [full]; linarith⟩
    obtain ⟨m, hm, minimal⟩ := Finset.exists_min_image eligible a ⟨u, hu⟩
    have hm' : mass / 2 ≤ through (a m) := (Finset.mem_filter.mp hm).2
    refine ⟨a m, ?_, ?_⟩
    · let lower := Finset.univ.filter fun v => a v < a m
      by_cases hlow : lower.Nonempty
      · obtain ⟨l, hl, highest⟩ := Finset.exists_max_image lower a hlow
        have hlt : a l < a m := (Finset.mem_filter.mp hl).2
        have same : weightBelow radius a (a m) = through (a l) := by
          apply Finset.sum_congr rfl
          intro v _
          have incl : a v < a m ↔ a v ≤ a l :=
            ⟨fun h => highest v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩),
              fun h => h.trans_lt hlt⟩
          simp only [incl]
        rw [same]
        exact le_of_not_ge fun h => (not_le_of_gt hlt)
          (minimal l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
      · have empty : lower = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlow
        change weightBelow radius a (a m) ≤ mass / 2
        rw [weightBelow, ← Finset.sum_filter, show Finset.univ.filter (fun v => a v < a m) = ∅
          from empty, Finset.sum_empty]
        linarith
    · have partition : through (a m) + weightAbove radius a (a m) = mass := by
        dsimp only [through, weightAbove, mass]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : a v ≤ a m
        · simp [h, not_lt_of_ge h]
        · simp [h, lt_of_not_ge h]
      change weightAbove radius a (a m) ≤ mass / 2
      linarith
  · haveI : IsEmpty V := not_nonempty_iff.mp hv
    exact ⟨0, by simp [IsWeightedMedian, weightBelow, weightAbove]⟩

/-- At a weighted median, saturate both sides and use ties to balance. -/
theorem exists_balance_at_weightedMedian (radius a : V → ℝ) (γ : ℝ)
    (nonneg : ∀ v, 0 ≤ radius v) (median : IsWeightedMedian radius a γ) :
    ∃ b, BalancedBox radius b ∧ pairing a b = centeredBound radius a γ := by
  let lower := weightBelow radius a γ
  let upper := weightAbove radius a γ
  let tie := tied radius a γ
  let adjust := (lower - upper) / tie
  have hsplit : lower + upper + tie = ∑ v, radius v := by
    dsimp only [lower, upper, tie, weightBelow, weightAbove, tied]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rcases lt_trichotomy (a v) γ with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have htie : 0 ≤ tie := Finset.sum_nonneg fun v _ => by split <;> simp [nonneg v]
  have hd : |lower - upper| ≤ tie := by
    obtain ⟨hl, hu⟩ := median
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hscale : |adjust| ≤ 1 := by
    by_cases ht : tie = 0
    · simp [adjust, ht]
    · rw [show adjust = (lower - upper) / tie from rfl, abs_div, abs_of_nonneg htie,
        div_le_iff₀ (lt_of_le_of_ne htie (Ne.symm ht)), one_mul]
      exact hd
  have hfill : adjust * tie = lower - upper := by
    by_cases ht : tie = 0
    · have hz : |lower - upper| ≤ 0 := ht ▸ hd
      rw [ht, mul_zero, abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))]
    · exact div_mul_cancel₀ _ ht
  let b (v : V) := (if γ < a v then radius v else 0) - (if a v < γ then radius v else 0) +
    adjust * (if a v = γ then radius v else 0)
  have balance : ∑ v, b v = 0 := by
    dsimp only [b]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change upper - lower + adjust * tie = 0
    rw [hfill]
    ring
  have bounded (v : V) : |b v| ≤ radius v := by
    rcases lt_trichotomy (a v) γ with h | h | h
    · simp [b, h, h.ne, not_lt_of_ge h.le, abs_of_nonneg (nonneg v)]
    · simp only [b, h, lt_self_iff_false, if_false, sub_self, if_true, zero_add, abs_mul,
        abs_of_nonneg (nonneg v)]
      simpa using mul_le_mul_of_nonneg_right hscale (nonneg v)
    · simp [b, h, h.ne', not_lt_of_ge h.le, abs_of_nonneg (nonneg v)]
  have equality (v : V) : (a v - γ) * b v = radius v * |a v - γ| := by
    rcases lt_trichotomy (a v) γ with h | h | h
    · simp [b, h, h.ne, not_lt_of_ge h.le, abs_of_nonpos (sub_nonpos.mpr h.le)]
      ring
    · simp [h]
    · simp [b, h, h.ne', not_lt_of_ge h.le, abs_of_nonneg (sub_nonneg.mpr h.le)]
      ring
  refine ⟨b, ⟨balance, bounded⟩, ?_⟩
  calc
    pairing a b = ∑ v, (a v - γ) * b v := by
      simp only [pairing, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, balance,
        mul_zero, sub_zero]
    _ = centeredBound radius a γ := Finset.sum_congr rfl fun v _ => equality v

/-- The best centered bound is the attained support of the balanced box. -/
theorem exact_box_support (radius a : V → ℝ) (nonneg : ∀ v, 0 ≤ radius v) :
    ∃ γ b, BalancedBox radius b ∧ pairing a b = centeredBound radius a γ ∧
      (∀ x, BalancedBox radius x → |pairing a x| ≤ pairing a b) ∧
      (∀ c, centeredBound radius a γ ≤ centeredBound radius a c) := by
  obtain ⟨γ, median⟩ := exists_weightedMedian radius a nonneg
  obtain ⟨b, hb, equal⟩ := exists_balance_at_weightedMedian radius a γ nonneg median
  refine ⟨γ, b, hb, equal, fun x hx => ?_, fun c => ?_⟩
  · rw [equal]
    exact abs_pairing_le_centeredBound radius a x γ hx
  · rw [← equal]
    exact (le_abs_self _).trans (abs_pairing_le_centeredBound radius a b c hb)

def componentSum (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v, x v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

section ExactReadouts

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

def DeterminesOnBox (radius : V → ℝ) (readout : (V → ℝ) →ₗ[ℝ] Y)
    (output : (V → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y, BalancedBox radius x → BalancedBox radius y → readout x = readout y →
    output x = output y

private theorem exists_small_scale (radius z : V → ℝ) (interior : ∀ v, 0 < radius v) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, |t * z v| ≤ radius v := by
  by_cases hv : Nonempty V
  · let scale (v : V) := radius v / (1 + |z v|)
    have denominator (v : V) : 0 < 1 + |z v| := by linarith [abs_nonneg (z v)]
    have positive (v : V) : 0 < scale v := div_pos (interior v) (denominator v)
    obtain ⟨i, _, minimum⟩ := Finset.exists_min_image Finset.univ scale
      (Finset.univ_nonempty_iff.mpr hv)
    refine ⟨scale i, positive i, fun v => ?_⟩
    rw [abs_mul, abs_of_pos (positive i)]
    calc
      scale i * |z v| ≤ scale v * |z v| :=
        mul_le_mul_of_nonneg_right (minimum v (Finset.mem_univ v)) (abs_nonneg _)
      _ ≤ scale v * (1 + |z v|) :=
        mul_le_mul_of_nonneg_left (by linarith) (positive v).le
      _ = radius v := div_mul_cancel₀ _ (denominator v).ne'
  · exact ⟨1, zero_lt_one, fun v => (hv ⟨v⟩).elim⟩

/-- Positive radii leave room for any missing signed direction, scaled into the box. -/
theorem determinesOnBox_iff (radius : V → ℝ) (interior : ∀ v, 0 < radius v)
    (readout : (V → ℝ) →ₗ[ℝ] Y) (output : (V → ℝ) →ₗ[ℝ] ℝ) :
    DeterminesOnBox radius readout output ↔
      ((componentSum V).prod readout).ker ≤ output.ker := by
  constructor
  · intro determines z hz
    have visible : ((componentSum V) z, readout z) = (0, 0) := LinearMap.mem_ker.mp hz
    have sumZero : (componentSum V) z = 0 := congrArg Prod.fst visible
    have readZero : readout z = 0 := congrArg Prod.snd visible
    obtain ⟨t, ht, bounds⟩ := exists_small_scale radius z interior
    have small : BalancedBox radius (t • z) := by
      refine ⟨?_, bounds⟩
      change (componentSum V) (t • z) = 0
      rw [map_smul, sumZero, smul_zero]
    have origin : BalancedBox radius (0 : V → ℝ) := by
      simp [BalancedBox, fun v => (interior v).le]
    have equal := determines (t • z) 0 small origin (by rw [map_smul, readZero, smul_zero, map_zero])
    rw [map_smul, map_zero, smul_eq_mul] at equal
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp equal).resolve_left ht.ne')
  · intro kernel x y hx hy same
    have hidden : x - y ∈ ((componentSum V).prod readout).ker := by
      rw [LinearMap.mem_ker]
      change ((componentSum V) (x-y), readout (x-y)) = (0, 0)
      simp only [map_sub, show (componentSum V) x = 0 from hx.1,
        show (componentSum V) y = 0 from hy.1, same, sub_self]
    apply sub_eq_zero.mp
    simpa only [map_sub] using LinearMap.mem_ker.mp (kernel hidden)

end ExactReadouts

namespace UnitCycle8

abbrev Current := Fin 8 → ℝ

private def cyclicPred : Fin 8 → Fin 8 := ![7, 0, 1, 2, 3, 4, 5, 6]

private theorem cyclicPred_eq (v : Fin 8) : cyclicPred v = v - 1 := by
  fin_cases v <;> rfl

def incidence (j : Current) : Current := fun v => j (cyclicPred v) - j v

theorem incidence_apply (j : Current) (v : Fin 8) : incidence j v = j (v - 1) - j v := by
  rw [incidence, cyclicPred_eq]

noncomputable def mean (j : Current) : ℝ := (∑ v, j v) / 8

noncomputable def ownerHeat (j : Current) (v : Fin 8) : ℝ := (j (cyclicPred v)^2 + j v^2) / 2

noncomputable def projected (j : Current) : Current := fun _ => mean j

private def pulsePair (s : ℝ) : Current := ![0, 0, 4, 0, 0, s * 4, 0, 0]

private theorem pulseIncidence (s : ℝ) : incidence (pulsePair s) =
    ![0, 0, -4, 4, 0, -(s * 4), s * 4, 0] := by
  funext v
  fin_cases v
  · change (0 : ℝ) - 0 = 0
    ring
  · change (0 : ℝ) - 0 = 0
    ring
  · change (0 : ℝ) - 4 = -4
    ring
  · change (4 : ℝ) - 0 = 4
    ring
  · change (0 : ℝ) - 0 = 0
    ring
  · change 0 - s * 4 = -(s * 4)
    ring
  · change s * 4 - 0 = s * 4
    ring
  · change (0 : ℝ) - 0 = 0
    ring

def retainedCut : Fin 3 → Current :=
  ![![1,1,0,0,1,0,0,1], ![0,0,1,1,0,0,0,0], ![0,0,0,0,0,1,1,0]]

private theorem constant_of_conserved (x : Current) (h : ∀ v, incidence x v = 0) :
    ∀ v, x v = x 0 := by
  have step (v : Fin 8) : x v = x (v - 1) := by
    exact (sub_eq_zero.mp (incidence_apply x v ▸ h v)).symm
  intro v
  induction v using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have pred : i.succ - 1 = i.castSucc := by
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero i.succ_ne_zero]
      simp
    exact (pred ▸ step i.succ).trans ih

/-- The constant mean is conserved, and any other constant costs excess correction energy. -/
theorem projected_minimizes_correction (j : Current) :
    (∀ v, incidence (projected j) v = 0) ∧
    (∀ x : Current, (∀ v, incidence x v = 0) →
      (∑ v, (j v - x v)^2) = (∑ v, (j v - projected j v)^2) + 8 * (x 0 - mean j)^2) := by
  refine ⟨fun v => sub_self _, fun x hx => ?_⟩
  have meanZero : (∑ v, (j v - mean j)) = 0 := by
    simp [mean, Finset.sum_sub_distrib]
    ring
  have each (v : Fin 8) : (j v - x v)^2 = (j v - projected j v)^2 +
      2 * (mean j - x 0) * (j v - mean j) + (x 0 - mean j)^2 := by
    rw [constant_of_conserved x hx v]
    unfold projected
    ring
  simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum, meanZero, mul_zero, add_zero]
  norm_num

/-- Identical unsigned data everywhere and signed data near owner zero do not determine its heat. -/
theorem remote_pulses_hide_projected_heat :
    ∃ j₁ j₂ : Current,
      (∀ v, |j₁ v| = |j₂ v| ∧ |incidence j₁ v| = |incidence j₂ v| ∧
        ownerHeat j₁ v = ownerHeat j₂ v) ∧
      (∀ v ∈ ({0,1,7} : Finset (Fin 8)), j₁ v = j₂ v ∧ incidence j₁ v = incidence j₂ v) ∧
      (∀ k, pairing (retainedCut k) (incidence j₁) = 0 ∧ pairing (retainedCut k) (incidence j₂) = 0) ∧
      ownerHeat (projected j₁) 0 = 1 ∧ ownerHeat (projected j₂) 0 = 0 := by
  have sameMagnitude (v : Fin 8) : |pulsePair 1 v| = |pulsePair (-1) v| := by
    fin_cases v <;> norm_num [pulsePair, Matrix.cons_val]
  have sameSquare (v : Fin 8) : (pulsePair 1 v)^2 = (pulsePair (-1) v)^2 := by
    rw [← sq_abs (pulsePair 1 v), ← sq_abs (pulsePair (-1) v), sameMagnitude v]
  refine ⟨pulsePair 1, pulsePair (-1), ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨sameMagnitude v, ?_, by simp only [ownerHeat, sameSquare]⟩
    rw [pulseIncidence, pulseIncidence]
    fin_cases v <;> norm_num [Matrix.cons_val]
  · intro v hv
    rw [pulseIncidence, pulseIncidence]
    fin_cases v <;> simp_all [pulsePair, Matrix.cons_val]
  · intro k
    fin_cases k <;> norm_num [pairing, retainedCut, pulseIncidence, Fin.sum_univ_succ, Matrix.cons_val]
  · norm_num [ownerHeat, projected, mean, pulsePair, Fin.sum_univ_succ, Matrix.cons_val]
  · norm_num [ownerHeat, projected, mean, pulsePair, Fin.sum_univ_succ, Matrix.cons_val]

noncomputable def responseAtZero : Current := ![0, 7/8, 6/8, 5/8, 4/8, 3/8, 2/8, 1/8]

theorem correction_at_zero (j : Current) :
    j 0 - projected j 0 = pairing responseAtZero (incidence j) := by
  norm_num [projected, mean, pairing, responseAtZero, incidence, cyclicPred,
    Fin.sum_univ_succ, Matrix.cons_val]
  simp only [show (2 : Fin 7).succ = (3 : Fin 8) from rfl,
    show (2 : Fin 6).succ.succ = (4 : Fin 8) from rfl,
    show (2 : Fin 5).succ.succ.succ = (5 : Fin 8) from rfl,
    show (2 : Fin 4).succ.succ.succ.succ = (6 : Fin 8) from rfl,
    show (2 : Fin 3).succ.succ.succ.succ.succ = (7 : Fin 8) from rfl]
  ring

def pulseRadii : Current := ![0, 0, 4, 4, 0, 4, 4, 0]

/-- The signed upper endpoint without retained cuts is attained. -/
theorem pulse_box_support :
    (∀ b, BalancedBox pulseRadii b → |pairing responseAtZero b| ≤ 3) ∧
    ∃ b, BalancedBox pulseRadii b ∧ pairing responseAtZero b = 3 := by
  constructor
  · intro b hb
    exact (abs_pairing_le_centeredBound _ _ _ (1/2) hb).trans_eq (by
      norm_num [centeredBound, pulseRadii, responseAtZero, Fin.sum_univ_succ, Matrix.cons_val])
  · refine ⟨![0,0,4,4,0,-4,-4,0], ⟨?_, ?_⟩, ?_⟩
    · norm_num [Fin.sum_univ_succ, Matrix.cons_val]
    · intro v
      fin_cases v <;> norm_num [pulseRadii, Matrix.cons_val]
    · norm_num [pairing, responseAtZero, Fin.sum_univ_succ, Matrix.cons_val]

/-- The retained cuts reduce the attained upper endpoint from three to one. -/
theorem pulse_cut_support :
    (∀ b, BalancedBox pulseRadii b → (∀ k, pairing (retainedCut k) b = 0) →
      pairing responseAtZero b ≤ 1) ∧
    ∃ b, BalancedBox pulseRadii b ∧ (∀ k, pairing (retainedCut k) b = 0) ∧
      pairing responseAtZero b = 1 := by
  constructor
  · intro b hb exactCuts
    have upper := pairing_le_cutBound pulseRadii responseAtZero b 0 retainedCut
      (fun _ => 0) (fun _ => 0) ![0, 11/16, 5/16] hb (by simp [exactCuts])
    refine upper.trans_eq ?_
    norm_num [centeredBound, pulseRadii, responseAtZero, retainedCut, Fin.sum_univ_succ,
      Matrix.cons_val]
  · refine ⟨![0,0,4,-4,0,4,-4,0], ⟨?_, ?_⟩, ?_, ?_⟩
    · norm_num [Fin.sum_univ_succ, Matrix.cons_val]
    · intro v
      fin_cases v <;> norm_num [pulseRadii, Matrix.cons_val]
    · intro k
      fin_cases k <;> norm_num [pairing, retainedCut, Fin.sum_univ_succ, Matrix.cons_val]
    · norm_num [pairing, responseAtZero, Fin.sum_univ_succ, Matrix.cons_val]

end UnitCycle8

/-- info: 'Mhd.ResidualBoxCertificate.exact_box_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_box_support

/-- info: 'Mhd.ResidualBoxCertificate.pairing_le_cutBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairing_le_cutBound

/-- info: 'Mhd.ResidualBoxCertificate.determinesOnBox_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms determinesOnBox_iff

/-- info: 'Mhd.ResidualBoxCertificate.UnitCycle8.projected_minimizes_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitCycle8.projected_minimizes_correction

/-- info: 'Mhd.ResidualBoxCertificate.UnitCycle8.remote_pulses_hide_projected_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitCycle8.remote_pulses_hide_projected_heat

/-- info: 'Mhd.ResidualBoxCertificate.UnitCycle8.correction_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitCycle8.correction_at_zero

/-- info: 'Mhd.ResidualBoxCertificate.UnitCycle8.pulse_box_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitCycle8.pulse_box_support

/-- info: 'Mhd.ResidualBoxCertificate.UnitCycle8.pulse_cut_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitCycle8.pulse_cut_support

end Mhd.ResidualBoxCertificate
