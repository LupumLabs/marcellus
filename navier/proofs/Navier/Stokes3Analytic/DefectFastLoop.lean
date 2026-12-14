import Navier.Stokes3Analytic.DefectFast
import Navier.Stokes3Analytic.DefectLimbSound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The slot loop of `DefectFast.lean` is exact.

Six column words represent `V` after `m` limb steps (`Grp`) when each is congruent modulo `2^64` to
an integer column `S_k` with `|S_k| <= 3 2^48 m` and `V = sum_k 2^(24 k) S_k`. A step adds `val d *
val y` and raises `m` by one (`grp_mac`); a flush within `m <= 7 K` reads `V` back (`grp_flush`,
as `3 2^48 7 K < 2^63`). `slotLoop_eq` is the loop invariant: from pair `t`, limb `i`, with `w`
pairs in the window and `7 w + (i - lo)` steps on the columns, the loop returns `z + V` plus the
rest of the sum (`restS`). `slotZ_eq`: for `j <= 12` and small limbs `slotZ` is, per component,
`sum_t sum_(j - 6 <= i <= min j 6) val D_(7 t + i) val Y_(7 q_t + j - i)`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset

/-! ### Column groups -/

/-- Six column words represent `V` after at most `m` limb steps. -/
def Grp (c0 c1 c2 c3 c4 c5 : UInt64) (V : ℤ) (m : ℕ) : Prop :=
  ∃ S0 S1 S2 S3 S4 S5 : ℤ, Cong c0 S0 ∧ Cong c1 S1 ∧ Cong c2 S2 ∧ Cong c3 S3 ∧ Cong c4 S4 ∧
    Cong c5 S5 ∧ |S0| ≤ 844424930131968 * m ∧ |S1| ≤ 844424930131968 * m ∧
    |S2| ≤ 844424930131968 * m ∧ |S3| ≤ 844424930131968 * m ∧ |S4| ≤ 844424930131968 * m ∧
    |S5| ≤ 844424930131968 * m ∧
    V = S0 + 16777216 * S1 + 281474976710656 * S2 + 4722366482869645213696 * S3 +
      79228162514264337593543950336 * S4 + 1329227995784915872903807060280344576 * S5

theorem grp_zero : Grp 0 0 0 0 0 0 0 0 :=
  ⟨0, 0, 0, 0, 0, 0, cong_zero, cong_zero, cong_zero, cong_zero, cong_zero, cong_zero,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem grp_mono {c0 c1 c2 c3 c4 c5 : UInt64} {V : ℤ} {m m' : ℕ} (h : Grp c0 c1 c2 c3 c4 c5 V m)
    (hm : m ≤ m') : Grp c0 c1 c2 c3 c4 c5 V m' := by
  obtain ⟨S0, S1, S2, S3, S4, S5, e0, e1, e2, e3, e4, e5, b0, b1, b2, b3, b4, b5, hV⟩ := h
  have : (844424930131968 : ℤ) * m ≤ 844424930131968 * m' := by
    have : (m : ℤ) ≤ m' := by exact_mod_cast hm
    linarith
  exact ⟨S0, S1, S2, S3, S4, S5, e0, e1, e2, e3, e4, e5, b0.trans this, b1.trans this,
    b2.trans this, b3.trans this, b4.trans this, b5.trans this, hV⟩

theorem abs_add3_le (a b c : ℤ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (by linarith [abs_add_le a b])

/-- One limb step: the columns gain `val d * val y`. -/
theorem grp_mac {c0 c1 c2 c3 c4 c5 : UInt64} {V : ℤ} {m : ℕ} {d : D4} {y : L3} (hd : d.Small)
    (hy : y.Small) (h : Grp c0 c1 c2 c3 c4 c5 V m) :
    Grp (c0 + d.l0 * y.l0) (c1 + d.l0 * y.l1 + d.l1 * y.l0)
      (c2 + d.l0 * y.l2 + d.l1 * y.l1 + d.l2 * y.l0) (c3 + d.l1 * y.l2 + d.l2 * y.l1 + d.l3 * y.l0)
      (c4 + d.l2 * y.l2 + d.l3 * y.l1) (c5 + d.l3 * y.l2) (V + d.val * y.val) (m + 1) := by
  obtain ⟨S0, S1, S2, S3, S4, S5, e0, e1, e2, e3, e4, e5, b0, b1, b2, b3, b4, b5, hV⟩ := h
  obtain ⟨d0, d1, d2, d3⟩ := hd
  obtain ⟨y0, y1, y2⟩ := hy
  have p := fun {a b : ℤ} (ha : |a| ≤ 16777216) (hb : |b| ≤ 16777216) => limb_mul_le ha hb
  have q00 := p d0 y0
  have q01 := p d0 y1
  have q02 := p d0 y2
  have q10 := p d1 y0
  have q11 := p d1 y1
  have q12 := p d1 y2
  have q20 := p d2 y0
  have q21 := p d2 y1
  have q22 := p d2 y2
  have q30 := p d3 y0
  have q31 := p d3 y1
  have q32 := p d3 y2
  have hm : (844424930131968 : ℤ) * ((m + 1 : ℕ) : ℤ) = 844424930131968 * m + 844424930131968 := by
    push_cast; ring
  refine ⟨S0 + sval d.l0 * sval y.l0, S1 + sval d.l0 * sval y.l1 + sval d.l1 * sval y.l0,
    S2 + sval d.l0 * sval y.l2 + sval d.l1 * sval y.l1 + sval d.l2 * sval y.l0,
    S3 + sval d.l1 * sval y.l2 + sval d.l2 * sval y.l1 + sval d.l3 * sval y.l0,
    S4 + sval d.l2 * sval y.l2 + sval d.l3 * sval y.l1, S5 + sval d.l3 * sval y.l2,
    mac_congr e0, mac_congr (mac_congr e1), mac_congr (mac_congr (mac_congr e2)),
    mac_congr (mac_congr (mac_congr e3)), mac_congr (mac_congr e4), mac_congr e5, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hm]; linarith [abs_add_le S0 (sval d.l0 * sval y.l0)]
  · rw [hm]; linarith [abs_add3_le S1 (sval d.l0 * sval y.l1) (sval d.l1 * sval y.l0)]
  · rw [hm]
    linarith [abs_add_le (S2 + sval d.l0 * sval y.l2 + sval d.l1 * sval y.l1) (sval d.l2 * sval y.l0),
      abs_add3_le S2 (sval d.l0 * sval y.l2) (sval d.l1 * sval y.l1)]
  · rw [hm]
    linarith [abs_add_le (S3 + sval d.l1 * sval y.l2 + sval d.l2 * sval y.l1) (sval d.l3 * sval y.l0),
      abs_add3_le S3 (sval d.l1 * sval y.l2) (sval d.l2 * sval y.l1)]
  · rw [hm]; linarith [abs_add3_le S4 (sval d.l2 * sval y.l2) (sval d.l3 * sval y.l1)]
  · rw [hm]; linarith [abs_add_le S5 (sval d.l3 * sval y.l2)]
  · rw [hV]; unfold D4.val L3.val; ring

/-- A flush within `7 K` steps reads the represented value. -/
theorem grp_flush {c0 c1 c2 c3 c4 c5 : UInt64} {V : ℤ} {m : ℕ} (h : Grp c0 c1 c2 c3 c4 c5 V m)
    (hm : m ≤ 7 * K) : fold6 c0 c1 c2 c3 c4 c5 = V := by
  obtain ⟨S0, S1, S2, S3, S4, S5, e0, e1, e2, e3, e4, e5, b0, b1, b2, b3, b4, b5, hV⟩ := h
  have hK : (844424930131968 : ℤ) * m ≤ 9221120237041090560 := by
    have : (m : ℤ) ≤ 10920 := by unfold K at hm; exact_mod_cast hm
    linarith
  have ex : ∀ {w : UInt64} {S : ℤ}, Cong w S → |S| ≤ 844424930131968 * m → sval w = S :=
    fun hc hb => sval_exact hc (by rw [abs_le] at hb; linarith) (by rw [abs_le] at hb; linarith)
  unfold fold6
  rw [ex e0 b0, ex e1 b1, ex e2 b2, ex e3 b3, ex e4 b4, ex e5 b5, hV]

/-! ### The slot loop -/

variable (D : Array D4) (P : Array PairE) (j : ℕ)

/-- `q` of pair `t`. -/
def qq (t : ℕ) : ℕ := (P.getD t default).q.toNat

/-- The limb step of pair `t`, limb `i`, component limbs `Y`. -/
def term (Y : Array L3) (t i : ℕ) : ℤ :=
  (D.getD (7 * t + i) default).val * (Y.getD (7 * qq P t + j - i) default).val

/-- Pair `t`'s part of the sum. -/
def rowS (Y : Array L3) (lo hi t : ℕ) : ℤ := ∑ i ∈ Ico lo (hi + 1), term D P j Y t i

/-- The rest of the sum from pair `t`, limb `i`. -/
def restS (Y : Array L3) (lo hi t i : ℕ) : ℤ :=
  ∑ i' ∈ Ico i (hi + 1), term D P j Y t i' + ∑ t' ∈ Ico (t + 1) P.size, rowS D P j Y lo hi t'

/-- The limbs a loop step reads are small. -/
def LoopSmall (Y0 Y1 Y2 : Array L3) (lo hi : ℕ) : Prop :=
  ∀ t < P.size, ∀ i, lo ≤ i → i ≤ hi → (D.getD (7 * t + i) default).Small ∧
    (Y0.getD (7 * qq P t + j - i) default).Small ∧ (Y1.getD (7 * qq P t + j - i) default).Small ∧
    (Y2.getD (7 * qq P t + j - i) default).Small

theorem restS_step (Y : Array L3) {lo hi t i : ℕ} (h : i ≤ hi) :
    restS D P j Y lo hi t i = term D P j Y t i + restS D P j Y lo hi t (i + 1) := by
  unfold restS
  rw [sum_eq_sum_Ico_succ_bot (by omega)]
  ring

theorem restS_next (Y : Array L3) {lo hi t : ℕ} (h : t + 1 < P.size) :
    restS D P j Y lo hi t (hi + 1) = restS D P j Y lo hi (t + 1) lo := by
  unfold restS
  rw [Ico_self, sum_empty, zero_add, sum_eq_sum_Ico_succ_bot h]
  rfl

theorem restS_last (Y : Array L3) {lo hi t : ℕ} (h : ¬ t + 1 < P.size) :
    restS D P j Y lo hi t (hi + 1) = 0 := by
  unfold restS
  rw [Ico_self, sum_empty, zero_add, Ico_eq_empty (by omega), sum_empty]

theorem K_pos : 0 < K := by decide

/-- The loop invariant. -/
theorem slotLoop_eq (Y0 Y1 Y2 : Array L3) {lo hi : ℕ} (HS : LoopSmall D P j Y0 Y1 Y2 lo hi)
    (hlh : lo ≤ hi + 1) (h7 : hi + 1 ≤ lo + 7) :
    ∀ (n t i di de yi w : ℕ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : UInt64)
      (z0 z1 z2 VA VB VC : ℤ), 8 * (P.size - t) + (hi + 1 - i) = n → t < P.size →
      di = 7 * t + i → lo ≤ i → i ≤ hi + 1 → de = 7 * t + hi + 1 → yi = 7 * qq P t + j - i →
      w < K → Grp a0 a1 a2 a3 a4 a5 VA (7 * w + (i - lo)) →
      Grp b0 b1 b2 b3 b4 b5 VB (7 * w + (i - lo)) → Grp c0 c1 c2 c3 c4 c5 VC (7 * w + (i - lo)) →
      slotLoop D Y0 Y1 Y2 P j lo hi t di de yi w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5
        z0 z1 z2 = (z0 + VA + restS D P j Y0 lo hi t i, z1 + VB + restS D P j Y1 lo hi t i,
          z2 + VC + restS D P j Y2 lo hi t i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t i di de yi w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 z0 z1 z2 VA VB VC hn ht
    hdi hlo hi1 hde hyi hw gA gB gC
  subst hdi hde hyi
  rw [slotLoop]
  by_cases hd : 7 * t + i < 7 * t + hi + 1
  · rw [if_pos hd]
    have hih : i ≤ hi := by omega
    obtain ⟨sD, s0, s1, s2⟩ := HS t ht i hlo hih
    dsimp only
    refine (ih (8 * (P.size - t) + (hi + 1 - (i + 1))) (by omega) t (i + 1) (7 * t + i + 1)
      (7 * t + hi + 1) (7 * qq P t + j - i - 1) w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z0 z1 z2 _ _ _
      rfl ht (by omega) (by omega) (by omega) rfl (by omega) hw
      (grp_mono (grp_mac sD s0 gA) (by omega)) (grp_mono (grp_mac sD s1 gB) (by omega))
      (grp_mono (grp_mac sD s2 gC) (by omega))).trans ?_
    rw [restS_step D P j Y0 hih, restS_step D P j Y1 hih, restS_step D P j Y2 hih]
    simp only [term, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rw [if_neg hd]
    have hie : i = hi + 1 := by omega
    subst hie
    have hm7 : 7 * w + (hi + 1 - lo) ≤ 7 * K := by have := hw; omega
    by_cases hT : t + 1 < P.size
    · rw [if_pos hT]
      dsimp only
      rw [restS_next D P j Y0 hT, restS_next D P j Y1 hT, restS_next D P j Y2 hT]
      by_cases hW : w + 1 < K
      · rw [if_pos hW]
        exact ih _ (by omega) (t + 1) lo (7 * (t + 1) + lo) (7 * (t + 1) + hi + 1)
          (7 * qq P (t + 1) + j - lo) (w + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z0 z1 z2 VA VB VC rfl
          hT rfl le_rfl hlh rfl rfl hW (grp_mono gA (by omega)) (grp_mono gB (by omega))
          (grp_mono gC (by omega))
      · rw [if_neg hW]
        refine (ih _ (by omega) (t + 1) lo (7 * (t + 1) + lo) (7 * (t + 1) + hi + 1)
          (7 * qq P (t + 1) + j - lo) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
          (z0 + fold6 a0 a1 a2 a3 a4 a5) (z1 + fold6 b0 b1 b2 b3 b4 b5) (z2 + fold6 c0 c1 c2 c3 c4 c5)
          0 0 0 rfl hT rfl le_rfl hlh rfl rfl K_pos (by simpa using grp_zero)
          (by simpa using grp_zero) (by simpa using grp_zero)).trans ?_
        rw [grp_flush gA hm7, grp_flush gB hm7, grp_flush gC hm7]
        simp
    · rw [if_neg hT, restS_last D P j Y0 hT, restS_last D P j Y1 hT, restS_last D P j Y2 hT,
        grp_flush gA hm7, grp_flush gB hm7, grp_flush gC hm7]
      simp

/-- `slotZ` is the window sum, per component. -/
theorem slotZ_eq (C : Cell) {j : ℕ} (hj : j ≤ 12) (HS : LoopSmall D P j C.y0 C.y1 C.y2 (j - 6) (min j 6)) :
    slotZ D C P j = (∑ t ∈ range P.size, rowS D P j C.y0 (j - 6) (min j 6) t,
      ∑ t ∈ range P.size, rowS D P j C.y1 (j - 6) (min j 6) t,
      ∑ t ∈ range P.size, rowS D P j C.y2 (j - 6) (min j 6) t) := by
  unfold slotZ
  by_cases hP : 0 < P.size
  · rw [if_pos hP]
    refine (slotLoop_eq D P j C.y0 C.y1 C.y2 HS (by omega) (by omega) _ 0 (j - 6) (j - 6)
      (min j 6 + 1) (7 * qq P 0 + j - (j - 6)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl
      hP (by omega) le_rfl (by omega) (by omega) rfl K_pos (by simpa using grp_zero)
      (by simpa using grp_zero) (by simpa using grp_zero)).trans ?_
    simp only [restS, range_eq_Ico, zero_add]
    rw [sum_eq_sum_Ico_succ_bot hP (rowS D P j C.y0 _ _), sum_eq_sum_Ico_succ_bot hP (rowS D P j C.y1 _ _),
      sum_eq_sum_Ico_succ_bot hP (rowS D P j C.y2 _ _)]
    rfl
  · rw [if_neg hP]
    have : P.size = 0 := by omega
    simp [this]

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.slotLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.slotLoop_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.slotZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.slotZ_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.grp_mac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.grp_mac

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.grp_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.grp_flush
