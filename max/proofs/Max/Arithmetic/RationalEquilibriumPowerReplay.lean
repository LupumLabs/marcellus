import Max.Arithmetic.RationalEquilibriumCoprime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Rat.Lemmas

/-! Exact replay of a supplied power basis without integer factorization. -/

namespace Max.RationalEquilibrium

open Finset
open scoped BigOperators

private theorem exponent_le_log2 {a d m : ℕ} (ha : 1 < a) (hm : 0 < m) (hle : a ^ d ≤ m) :
    d ≤ m.log2 :=
  (Nat.le_log2 hm.ne').mpr ((Nat.pow_le_pow_left ha d).trans hle)

private def rootSeed (a d : ℕ) : ℕ :=
  2 ^ (a.log2 / d + 1)

private theorem rootSeed_bounds (a d : ℕ) (hd : 0 < d) :
    a < rootSeed a d ^ d ∧ rootSeed a d ^ d ≤ 2 ^ (a.log2 + d) := by
  rw [rootSeed, ← pow_mul, Nat.add_mul, Nat.one_mul]
  have hmod := Nat.mod_lt a.log2 hd
  have hdiv := Nat.div_add_mod' a.log2 d
  constructor
  · exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem nthRoot_go_eq {n a fuel guess : ℕ} (hf : guess ≤ fuel)
    (hu : a < (guess + 1) ^ (n + 2)) :
    Nat.nthRoot.go n a fuel guess = Nat.nthRoot (n + 2) a := by
  induction fuel generalizing guess with
  | zero =>
    have hg : guess = 0 := by omega
    subst guess
    exact (Nat.nthRoot_eq_of_le_of_lt (by simp) hu).symm
  | succ fuel ih =>
    rw [Nat.nthRoot.go]
    split
    next h =>
      have hg : guess ≠ 0 := (Nat.zero_le _ |>.trans_lt h).ne'
      exact ih (Nat.lt_succ_iff.mp (h.trans_le hf)) (Nat.nthRoot.lt_pow_go_succ_aux hg)
    next h =>
      apply (Nat.nthRoot_eq_of_le_of_lt ?_ hu).symm
      have hm := (Nat.le_div_iff_mul_le (by omega : 0 < n + 2)).mp (Nat.le_of_not_gt h)
      change guess * ((n + 1) + 1) ≤ _ at hm
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm guess (n + 1)] at hm
      have hl : guess ≤ a / guess ^ (n + 1) := by omega
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ hl

/-- Start Newton's method at a power of two just above the root. Since guesses only
decrease, every power computed for degree `d` is at most `2 ^ (a.log2 + d)`. -/
private def boundedRoot (d a : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => a
  | n + 2 =>
    let guess := rootSeed a (n + 2)
    Nat.nthRoot.go n a guess guess

private theorem boundedRoot_eq_nthRoot (d a : ℕ) : boundedRoot d a = Nat.nthRoot d a := by
  match d with
  | 0 | 1 => rfl
  | n + 2 =>
    exact nthRoot_go_eq le_rfl
      ((rootSeed_bounds a (n + 2) (by omega)).1.trans_le
        (Nat.pow_le_pow_left (Nat.le_succ _) _))

/-- Test roots only at exponents that can occur in a nontrivial power equal to `a`. -/
def checkPowerPrimitive (a : ℕ) : Bool :=
  decide (1 < a) && (List.range (a.log2 + 1)).all
    (fun d => decide (d ≤ 1) || decide ((boundedRoot d a) ^ d ≠ a))

theorem checkPowerPrimitive_correct (a : ℕ) :
    checkPowerPrimitive a = true ↔ PowerPrimitive a := by
  simp only [checkPowerPrimitive, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, PowerPrimitive, boundedRoot_eq_nthRoot]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨ha, ?_⟩
    intro d hd he
    obtain ⟨r, hr⟩ := he
    have hr₂ : 1 < r := by
      by_contra! h
      have hz : r = 0 ∨ r = 1 := by omega
      rcases hz with rfl | rfl
      · simp [Nat.zero_pow (by omega : 0 < d)] at hr
        omega
      · simp at hr
        omega
    have hcap := exponent_le_log2 hr₂ (by omega : 0 < a) hr.le
    have hroot := (Nat.exists_pow_eq_iff' (by omega : d ≠ 0)).mp ⟨r, hr⟩
    rcases hc d (Nat.lt_succ_of_le hcap) with hsmall | hne
    · omega
    · exact hne hroot
  · rintro ⟨ha, hp⟩
    refine ⟨ha, fun d _ => ?_⟩
    by_cases hd : d ≤ 1
    · exact .inl hd
    · exact .inr fun h => hp d (by omega) ⟨Nat.nthRoot d a, h⟩

private def dividePower (a : ℕ) : ℕ → ℕ → Option ℕ
  | 0, m => some m
  | d + 1, m => if m % a = 0 then dividePower a d (m / a) else none

private theorem dividePower_some {a d m r : ℕ} (ha : 0 < a) :
    dividePower a d m = some r ↔ m = a ^ d * r := by
  induction d generalizing m with
  | zero => simp [dividePower]
  | succ d ih =>
    by_cases hdvd : a ∣ m
    · rw [dividePower, if_pos (Nat.mod_eq_zero_of_dvd hdvd), ih]
      constructor
      · intro h
        calc
          m = (m / a) * a := (Nat.div_mul_cancel hdvd).symm
          _ = a ^ (d + 1) * r := by rw [h, pow_succ]; ac_rfl
      · intro h
        apply Nat.div_eq_of_eq_mul_right ha
        rw [h, pow_succ]
        ac_rfl
    · rw [dividePower, if_neg (hdvd ∘ Nat.dvd_of_mod_eq_zero)]
      constructor
      · intro h
        contradiction
      · intro h
        exact (hdvd ⟨a ^ d * r, by rw [h, pow_succ]; ac_rfl⟩).elim

/-- Reject an overlarge claimed exponent before doing any divisions. -/
private def peelPower (a d m : ℕ) : Option ℕ :=
  if d ≤ m.log2 then dividePower a d m else none

private theorem peelPower_some {a d m r : ℕ} (ha : 1 < a) (hm : 0 < m) :
    peelPower a d m = some r ↔ m = a ^ d * r := by
  constructor
  · intro h
    unfold peelPower at h
    split at h
    · exact (dividePower_some (by omega : 0 < a)).mp h
    · contradiction
  · intro h
    have hr : r ≠ 0 := by
      intro he
      rw [he, mul_zero] at h
      omega
    have hcap : d ≤ m.log2 := exponent_le_log2 ha hm
      (h ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr))
    simpa only [peelPower, if_pos hcap] using (dividePower_some (by omega : 0 < a)).mpr h

private def peelFactors {n : ℕ} (atom expo : Fin n → ℕ) (m : ℕ) : Option ℕ :=
  Fin.foldlM n (fun r i => peelPower (atom i) (expo i) r) m

private theorem peelFactors_some {n : ℕ} (atom expo : Fin n → ℕ) {m r : ℕ}
    (ha : ∀ i, 1 < atom i) (hm : 0 < m) :
    peelFactors atom expo m = some r ↔ m = (∏ i, atom i ^ expo i) * r := by
  induction n generalizing m with
  | zero => simp [peelFactors]
  | succ n ih =>
    rw [peelFactors, Fin.foldlM_succ, Fin.prod_univ_succ, mul_assoc]
    change (peelPower (atom 0) (expo 0) m).bind
      (peelFactors (fun i : Fin n => atom i.succ) (fun i => expo i.succ)) = some r ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w, hfirst, hrest⟩
      have hw := (peelPower_some (ha 0) hm).mp hfirst
      have hwpos : 0 < w := by
        by_contra! h
        have hz : w = 0 := by omega
        rw [hz, mul_zero] at hw
        omega
      rw [hw, (ih _ _ (fun i => ha i.succ) hwpos).mp hrest]
    · intro h
      let w := (∏ i : Fin n, atom i.succ ^ expo i.succ) * r
      have hwpos : 0 < w := by
        by_contra! h'
        have hz : w = 0 := by omega
        change m = atom 0 ^ expo 0 * w at h
        rw [hz, mul_zero] at h
        omega
      exact ⟨w, (peelPower_some (ha 0) hm).mpr h,
        (ih _ _ (fun i => ha i.succ) hwpos).mpr rfl⟩

private theorem signedPower (a : ℚ) (e : ℤ) :
    a ^ e = a ^ e.toNat / a ^ (-e).toNat := by
  cases e with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, one_div]

private theorem signedProduct {n : ℕ} (atom : Fin n → ℕ) (expo : Fin n → ℤ) :
    (∏ i, (atom i : ℚ) ^ expo i) =
      ((∏ i, atom i ^ (expo i).toNat : ℕ) : ℚ) / ((∏ i, atom i ^ (-expo i).toNat : ℕ) : ℚ) := by
  simp only [signedPower, prod_div_distrib, Nat.cast_prod, Nat.cast_pow]

private theorem signedProduct_coprime {n : ℕ} (atom : Fin n → ℕ) (expo : Fin n → ℤ)
    (hc : Pairwise fun i j => Nat.Coprime (atom i) (atom j)) :
    Nat.Coprime (∏ i, atom i ^ (expo i).toNat) (∏ i, atom i ^ (-expo i).toNat) := by
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro i
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  by_cases h : i = j
  · subst j
    rcases le_total 0 (expo i) with hn | hn
    · simp [Int.toNat_of_nonpos (neg_nonpos.mpr hn)]
    · simp [Int.toNat_of_nonpos hn]
  · exact (hc h).pow _ _

private theorem canonicalRatio {m d : ℕ} (hd : 0 < d) (hc : Nat.Coprime m d) (k : ℚ) :
    (m : ℚ) / (d : ℚ) = k ↔ (m : ℤ) = k.num ∧ d = k.den := by
  let q : ℚ := ⟨(m : ℤ), d, hd.ne', by simpa using hc⟩
  have hq : (m : ℚ) / (d : ℚ) = q := by
    simpa [q] using q.num_div_den
  rw [hq]
  constructor
  · intro h
    exact ⟨congrArg Rat.num h, congrArg Rat.den h⟩
  · rintro ⟨hn, hd⟩
    exact Rat.ext hn hd

/-- Bind one signed power row to a positive rational by exact division of its reduced
numerator and denominator. No power from the receipt is expanded.
Correctness assumes pairwise coprime atoms greater than one. -/
def checkConstant {n : ℕ} (atom : Fin n → ℕ) (expo : Fin n → ℤ) (k : ℚ) : Bool :=
  if 0 < k then
    decide (peelFactors atom (fun i => (expo i).toNat) k.num.natAbs = some 1) &&
      decide (peelFactors atom (fun i => (-expo i).toNat) k.den = some 1)
  else false

theorem checkConstant_correct {n : ℕ} (atom : Fin n → ℕ) (expo : Fin n → ℤ) (k : ℚ)
    (ha : ∀ i, 1 < atom i) (hc : Pairwise fun i j => Nat.Coprime (atom i) (atom j)) :
    checkConstant atom expo k = true ↔ (∏ i, (atom i : ℚ) ^ expo i) = k := by
  by_cases hk : 0 < k
  · have hn := Rat.num_pos.mpr hk
    have hnpos : 0 < k.num.natAbs := by omega
    have hdpos : 0 < ∏ i, atom i ^ (-expo i).toNat :=
      prod_pos fun i _ => Nat.pow_pos (by have := ha i; omega)
    simp only [checkConstant, hk, if_true, Bool.and_eq_true, decide_eq_true_eq,
      peelFactors_some atom _ ha hnpos, peelFactors_some atom _ ha k.den_pos, mul_one,
      signedProduct, canonicalRatio hdpos (signedProduct_coprime atom expo hc) k]
    have hcast : (k.num.natAbs : ℤ) = k.num := Int.natAbs_of_nonneg hn.le
    omega
  · have hpos : 0 < ∏ i, (atom i : ℚ) ^ expo i :=
      prod_pos fun i _ => zpow_pos (Nat.cast_pos.mpr (by have := ha i; omega)) _
    simp only [checkConstant, hk, if_false, Bool.false_eq_true, false_iff]
    intro h
    exact hk (h ▸ hpos)

end Max.RationalEquilibrium
