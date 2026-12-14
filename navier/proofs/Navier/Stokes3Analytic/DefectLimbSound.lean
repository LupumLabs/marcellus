import Navier.Stokes3Analytic.DefectLimb
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exactness of the radix-`2^24` limb arithmetic of `DefectLimb.lean`.

A word `w` represents the integer `S` when `w.toNat ≡ S [ZMOD 2^64]` (`Cong`). Wrapping addition
and multiplication respect it (`cong_zero`, `mac_congr`, from core's `UInt64.toNat_add` and
`toNat_mul`), and the signed reading recovers `S` once `|S| < 2^63` (`sval_exact`). A low limb is
below `2^24` (`limb24_lt`, core's `toNat_and`); `sar24` is the floor quotient (`sar24_spec`, core's
`toNat_shiftRight`); `split3` and `dot4` are exact (`split3_val`, `dot4_val`) with small limbs
(`split3_small`, `dot4_small`); `rdI64` is `readI64` (`sval_rdI64`). -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-! ### Signed reading and congruence -/

/-- `w` represents `S` modulo `2^64`. -/
def Cong (w : UInt64) (S : ℤ) : Prop := (w.toNat : ℤ) ≡ S [ZMOD 18446744073709551616]

/-- Every limb has absolute value at most `2^24`. -/
def L3.Small (y : L3) : Prop := |sval y.l0| ≤ 16777216 ∧ |sval y.l1| ≤ 16777216 ∧ |sval y.l2| ≤ 16777216

/-- Every limb has absolute value at most `2^24`. -/
def D4.Small (d : D4) : Prop :=
  |sval d.l0| ≤ 16777216 ∧ |sval d.l1| ≤ 16777216 ∧ |sval d.l2| ≤ 16777216 ∧ |sval d.l3| ≤ 16777216

theorem toNat_lt64 (w : UInt64) : w.toNat < 18446744073709551616 := UInt64.toNat_lt w

theorem sval_cases (w : UInt64) :
    (w.toNat < 9223372036854775808 ∧ sval w = w.toNat) ∨
      (9223372036854775808 ≤ w.toNat ∧ sval w = (w.toNat : ℤ) - 18446744073709551616) := by
  unfold sval
  by_cases h : w < 9223372036854775808
  · left; rw [if_pos h]; exact ⟨UInt64.lt_iff_toNat_lt.1 h, rfl⟩
  · right; rw [if_neg h]
    exact ⟨by have := mt UInt64.lt_iff_toNat_lt.2 h; simpa using this, rfl⟩

theorem sval_range (w : UInt64) : -9223372036854775808 ≤ sval w ∧ sval w < 9223372036854775808 := by
  have := toNat_lt64 w
  rcases sval_cases w with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

theorem cong_sval (w : UInt64) : Cong w (sval w) := by
  have := toNat_lt64 w
  unfold Cong Int.ModEq
  rcases sval_cases w with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

theorem cong_zero : Cong 0 0 := by unfold Cong; simp

theorem cong_toNat (w : UInt64) : Cong w w.toNat := Int.ModEq.refl _

/-- A column word: wrapping multiply-accumulate keeps the congruence with the signed sum. -/
theorem mac_congr {c a b : UInt64} {S : ℤ} (h : Cong c S) : Cong (c + a * b) (S + sval a * sval b) := by
  have e : (((c + a * b).toNat : ℕ) : ℤ) ≡ (c.toNat : ℤ) + (a.toNat : ℤ) * b.toNat
      [ZMOD 18446744073709551616] := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    unfold Int.ModEq
    push_cast
    simp [Int.add_emod, Int.emod_emod_of_dvd]
  exact e.trans (h.add ((cong_sval a).mul (cong_sval b)))

theorem cong_add {a b : UInt64} {S T : ℤ} (ha : Cong a S) (hb : Cong b T) : Cong (a + b) (S + T) := by
  have e : (((a + b).toNat : ℕ) : ℤ) ≡ (a.toNat : ℤ) + b.toNat [ZMOD 18446744073709551616] := by
    rw [UInt64.toNat_add]; unfold Int.ModEq; push_cast; simp [Int.add_emod]
  exact e.trans (ha.add hb)

theorem cong_mul {a b : UInt64} {S T : ℤ} (ha : Cong a S) (hb : Cong b T) : Cong (a * b) (S * T) := by
  have e : (((a * b).toNat : ℕ) : ℤ) ≡ (a.toNat : ℤ) * b.toNat [ZMOD 18446744073709551616] := by
    rw [UInt64.toNat_mul]; unfold Int.ModEq; push_cast; simp [Int.mul_emod]
  exact e.trans (ha.mul hb)

/-- The signed reading is the represented integer once it lies in `[-2^63, 2^63)`. -/
theorem sval_exact {w : UInt64} {S : ℤ} (h : Cong w S) (h0 : -9223372036854775808 ≤ S)
    (h1 : S < 9223372036854775808) : sval w = S := by
  have hs := (cong_sval w).symm.trans h
  have := sval_range w
  unfold Int.ModEq at hs
  omega

/-! ### Limbs -/

/-- A masked limb is below `2^24`. -/
theorem limb24_eq (w : UInt64) : (w &&& mask24).toNat = w.toNat % 16777216 := by
  rw [UInt64.toNat_and]
  have : mask24.toNat = 2 ^ 24 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem limb24_lt (w : UInt64) : (w &&& mask24).toNat < 16777216 := by
  rw [limb24_eq]; omega

theorem sval_limb24 (w : UInt64) : sval (w &&& mask24) = (w.toNat % 16777216 : ℕ) := by
  have := limb24_lt w
  rcases sval_cases (w &&& mask24) with ⟨_, e⟩ | ⟨h, _⟩
  · rw [e, limb24_eq]
  · omega

/-- `sar24` is the floor quotient by `2^24`: `sval w = 2^24 sval (sar24 w) + (w mod 2^24)`. -/
theorem sar24_spec (w : UInt64) :
    sval w = 16777216 * sval (sar24 w) + (w.toNat % 16777216 : ℕ) := by
  have hw := toNat_lt64 w
  have hM : (w + 9223372036854775808).toNat = (w.toNat + 9223372036854775808) % 18446744073709551616 := by
    rw [UInt64.toNat_add]; rfl
  have hQ : ((w + 9223372036854775808) >>> 24).toNat =
      (w.toNat + 9223372036854775808) % 18446744073709551616 / 16777216 := by
    rw [UInt64.toNat_shiftRight, hM]
    show _ >>> 24 = _
    rw [Nat.shiftRight_eq_div_pow]
  have hS : (sar24 w).toNat = (18446744073709551616 - 549755813888 +
      (w.toNat + 9223372036854775808) % 18446744073709551616 / 16777216) % 18446744073709551616 := by
    unfold sar24
    rw [UInt64.toNat_sub, hQ]; rfl
  have hs := sval_cases (sar24 w)
  rcases sval_cases w with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hs with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
    rw [e, e'] <;> omega

theorem sval_sar24_range (w : UInt64) :
    -549755813888 ≤ sval (sar24 w) ∧ sval (sar24 w) < 549755813888 := by
  have := sar24_spec w
  have := sval_range w
  omega

theorem wrap_cong (x : ℤ) : Cong (wrap x) x := by
  unfold Cong wrap Int.ModEq
  rw [UInt64.toNat_ofNat']
  have h0 : 0 ≤ x % 18446744073709551616 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]
  exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem sval_wrap {x : ℤ} (h0 : -9223372036854775808 ≤ x) (h1 : x < 9223372036854775808) :
    sval (wrap x) = x := sval_exact (wrap_cong x) h0 h1

/-- Decomposition: the limbs of `split3 x` sum to `x`, for `|x| < 2^110`. -/
theorem split3_val {x : ℤ} (h : |x| < 1298074214633706907132624082305024) : (split3 x).val = x := by
  rw [abs_lt] at h
  unfold split3 L3.val
  simp only
  rw [sval_wrap (by omega) (by omega), sval_wrap (by omega) (by omega),
    sval_wrap (by omega) (by omega)]
  omega

/-- For `|x| <= 2^72` every limb of `split3 x` is at most `2^24`. -/
theorem split3_small {x : ℤ} (h : |x| ≤ 4722366482869645213696) : (split3 x).Small := by
  rw [abs_le] at h
  unfold split3 L3.Small
  simp only
  rw [sval_wrap (by omega) (by omega), sval_wrap (by omega) (by omega),
    sval_wrap (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

/-- Limb products are at most `2^48`. -/
theorem limb_mul_le {a b : ℤ} (ha : |a| ≤ 16777216) (hb : |b| ≤ 16777216) :
    |a * b| ≤ 281474976710656 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 16777216 * 16777216 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    _ = 281474976710656 := by norm_num

theorem mul_le_of {a b : ℤ} {A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The renormalised dot product: `dot4 n y0 y1 y2` has value `sum_b n_b val y_b` when each
`|n_b| <= 2^28` and each `y_b` has small limbs. -/
theorem dot4_val {n : W3} {y0 y1 y2 : L3} (hn0 : |sval n.n0| ≤ 268435456)
    (hn1 : |sval n.n1| ≤ 268435456) (hn2 : |sval n.n2| ≤ 268435456) (h0 : y0.Small) (h1 : y1.Small)
    (h2 : y2.Small) :
    (dot4 n y0 y1 y2).val = sval n.n0 * y0.val + sval n.n1 * y1.val + sval n.n2 * y2.val := by
  obtain ⟨a0, a1, a2⟩ := h0
  obtain ⟨b0, b1, b2⟩ := h1
  obtain ⟨c0, c1, c2⟩ := h2
  -- the three unnormalised columns
  have col : ∀ x0 x1 x2 : UInt64, |sval x0| ≤ 16777216 → |sval x1| ≤ 16777216 →
      |sval x2| ≤ 16777216 → sval (n.n0 * x0 + n.n1 * x1 + n.n2 * x2) =
        sval n.n0 * sval x0 + sval n.n1 * sval x1 + sval n.n2 * sval x2 ∧
        |sval n.n0 * sval x0 + sval n.n1 * sval x1 + sval n.n2 * sval x2| ≤ 13510798882111488 := by
    intro x0 x1 x2 e0 e1 e2
    have m0 := mul_le_of hn0 e0
    have m1 := mul_le_of hn1 e1
    have m2 := mul_le_of hn2 e2
    have hb : |sval n.n0 * sval x0 + sval n.n1 * sval x1 + sval n.n2 * sval x2| ≤
        13510798882111488 := by
      have t1 := abs_add_le (sval n.n0 * sval x0 + sval n.n1 * sval x1) (sval n.n2 * sval x2)
      have t2 := abs_add_le (sval n.n0 * sval x0) (sval n.n1 * sval x1)
      linarith
    refine ⟨sval_exact (cong_add (cong_add (cong_mul (cong_sval _) (cong_sval _))
      (cong_mul (cong_sval _) (cong_sval _))) (cong_mul (cong_sval _) (cong_sval _)))
      (by rw [abs_le] at hb; linarith) (by rw [abs_le] at hb; linarith), hb⟩
  unfold dot4 D4.val L3.val
  simp only
  rw [sval_limb24, sval_limb24, sval_limb24]
  obtain ⟨u0, bu0⟩ := col _ _ _ a0 b0 c0
  obtain ⟨u1, bu1⟩ := col _ _ _ a1 b1 c1
  obtain ⟨u2, bu2⟩ := col _ _ _ a2 b2 c2
  set U0 := n.n0 * y0.l0 + n.n1 * y1.l0 + n.n2 * y2.l0
  set U1 := n.n0 * y0.l1 + n.n1 * y1.l1 + n.n2 * y2.l1
  set U2 := n.n0 * y0.l2 + n.n1 * y1.l2 + n.n2 * y2.l2
  have s0 := sval_sar24_range U0
  have r0 := sar24_spec U0
  rw [← u1] at bu1
  rw [← u2] at bu2
  rw [abs_le] at bu1 bu2
  have v1 : sval (U1 + sar24 U0) = sval U1 + sval (sar24 U0) :=
    sval_exact (cong_add (cong_sval _) (cong_sval _)) (by linarith) (by linarith)
  have s1 := sval_sar24_range (U1 + sar24 U0)
  have r1 := sar24_spec (U1 + sar24 U0)
  have v2 : sval (U2 + sar24 (U1 + sar24 U0)) = sval U2 + sval (sar24 (U1 + sar24 U0)) :=
    sval_exact (cong_add (cong_sval _) (cong_sval _)) (by linarith) (by linarith)
  have r2 := sar24_spec (U2 + sar24 (U1 + sar24 U0))
  rw [v1] at r1
  rw [v2] at r2
  linear_combination -r0 - 16777216 * r1 - 281474976710656 * r2 + u0 + 16777216 * u1 +
    281474976710656 * u2

/-- The limbs of `dot4` are small when its value is at most `2^96`. -/
theorem dot4_small {n : W3} {y0 y1 y2 : L3}
    (h : |(dot4 n y0 y1 y2).val| ≤ 79228162514264337593543950336) : (dot4 n y0 y1 y2).Small := by
  unfold dot4 at h ⊢
  unfold D4.val at h
  unfold D4.Small
  simp only at h ⊢
  rw [sval_limb24, sval_limb24, sval_limb24] at h ⊢
  rw [abs_le] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega

/-! ### Bytes -/

theorem byte64_toNat (B : ByteArray) (o : ℕ) : (byte64 B o).toNat = (B.get! o).toNat :=
  UInt8.toNat_toUInt64 _

theorem horner_step {a x : UInt64} {n m : ℕ} (ha : a.toNat < 256) (hx : x.toNat = n) (hn : n < m)
    (hm : m ≤ 72057594037927936) :
    (a + 256 * x).toNat = a.toNat + 256 * n ∧ a.toNat + 256 * n < 256 * m := by
  subst hx
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  have : (256 : UInt64).toNat = 256 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem rdI64_toNat (B : ByteArray) (o : ℕ) : (rdI64 B o).toNat = leNat B o 8 := by
  have hb : ∀ i, (byte64 B (o + i)).toNat < 256 := fun i => by
    rw [byte64_toNat]; exact UInt8.toNat_lt_size _
  have h0 : (byte64 B o).toNat < 256 := hb 0
  obtain ⟨e6, k6⟩ := horner_step (hb 6) rfl (hb 7) (by norm_num)
  obtain ⟨e5, k5⟩ := horner_step (hb 5) e6 k6 (by norm_num)
  obtain ⟨e4, k4⟩ := horner_step (hb 4) e5 k5 (by norm_num)
  obtain ⟨e3, k3⟩ := horner_step (hb 3) e4 k4 (by norm_num)
  obtain ⟨e2, k2⟩ := horner_step (hb 2) e3 k3 (by norm_num)
  obtain ⟨e1, k1⟩ := horner_step (hb 1) e2 k2 (by norm_num)
  obtain ⟨e0, -⟩ := horner_step h0 e1 k1 (by norm_num)
  unfold rdI64
  rw [e0]
  simp only [leNat, byte64_toNat, Nat.add_assoc]
  rfl

/-- The word reader is the record's `i64` reader. -/
theorem sval_rdI64 (B : ByteArray) (o : ℕ) : sval (rdI64 B o) = readI64 B o := by
  unfold readI64 signed
  rw [← rdI64_toNat]
  rcases sval_cases (rdI64 B o) with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, if_pos (by norm_num; omega)]
  · rw [e, if_neg (by norm_num; omega)]; norm_num

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.mac_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.mac_congr

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sval_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sval_exact

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.limb24_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.limb24_lt

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sar24_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sar24_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.split3_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.split3_val

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.split3_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.split3_small

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.dot4_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.dot4_val

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.dot4_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.dot4_small

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sval_rdI64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sval_rdI64
