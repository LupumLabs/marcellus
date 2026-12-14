import Navier.Semantics.NearestRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact phase and signed source arithmetic for the flat dyadic replay. -/

namespace Navier.FlatDyadicPhase

open Semantics.NearestRounding

/-- Round the magnitude using the shared nearest-even rule and restore the sign. -/
def roundEven (n : ℤ) (d : ℕ) : ℤ :=
  let magnitude := quotient (n.natAbs / d) (n.natAbs % d) d
  if n < 0 then -(magnitude : ℤ) else (magnitude : ℤ)

/-- Unit-circle representative of the period-two phase for a positive denominator. -/
def phase (n : ℤ) (d : ℕ) : ℚ :=
  ((n % (2 * (d : ℤ)) : ℤ) : ℚ) / (2 * (d : ℚ))

private def phaseOffset (t : ℚ) : ℤ :=
  (if 1 / 4 < t then 1 else 0) + (if 3 / 4 ≤ t then 1 else 0)

/-- The strict first threshold and weak second threshold retain the tie parity. -/
def residual (t : ℚ) : ℚ := -2 * t + (phaseOffset t : ℚ)

theorem phase_range (n : ℤ) {d : ℕ} (hd : 0 < d) :
    0 ≤ phase n d ∧ phase n d < 1 := by
  have hden : 0 < 2 * (d : ℤ) := by positivity
  have hn := Int.emod_nonneg n (ne_of_gt hden)
  have ht := Int.emod_lt_of_pos n hden
  have hdenQ : 0 < 2 * (d : ℚ) := by positivity
  exact ⟨div_nonneg (by exact_mod_cast hn) hdenQ.le,
    (div_lt_one hdenQ).mpr (by exact_mod_cast ht)⟩

theorem phase_period (n k : ℤ) (d : ℕ) :
    phase (n + (2 * (d : ℤ)) * k) d = phase n d := by
  simp [phase]

theorem residual_lowerTie : residual (1 / 4) = -(1 / 2) := by
  norm_num [residual, phaseOffset]

theorem residual_upperTie : residual (3 / 4) = 1 / 2 := by
  norm_num [residual, phaseOffset]

theorem residual_abs_le {t : ℚ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    |residual t| ≤ 1 / 2 := by
  rw [abs_le]
  unfold residual phaseOffset
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem residual_abs_eq_half {t : ℚ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (h : |residual t| = 1 / 2) : t = 1 / 4 ∨ t = 3 / 4 := by
  rw [abs_eq (by norm_num : (0 : ℚ) ≤ 1 / 2)] at h
  unfold residual phaseOffset at h
  split_ifs at h <;> push_cast at h <;> rcases h with h | h <;>
    first | (left; linarith) | (right; linarith)

private def SignedNearestEven (n : ℤ) (d : ℕ) (k : ℤ) : Prop :=
  |(k : ℚ) - (n : ℚ) / (d : ℚ)| ≤ 1 / 2 ∧
    (|(k : ℚ) - (n : ℚ) / (d : ℚ)| = 1 / 2 → k % 2 = 0)

private theorem signedNearestEven_of_nat {n d k : ℕ} (hd : 0 < d)
    (h : NearestEven n d k) : SignedNearestEven n d k := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hdist : |((k * d : ℕ) : ℚ) - (n : ℚ)| = (Nat.dist n (k * d) : ℚ) := by
    rcases le_total n (k * d) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    · rw [Nat.dist_comm n (k * d), Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle,
        abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (by exact_mod_cast hle)
  have herr : |(k : ℚ) - (n : ℚ) / (d : ℚ)| = (Nat.dist n (k * d) : ℚ) / d := by
    calc
      _ = |((k * d : ℕ) : ℚ) / d - (n : ℚ) / d| := by
        rw [Nat.cast_mul, mul_div_cancel_right₀ _ (ne_of_gt hdQ)]
      _ = _ := by rw [← sub_div, abs_div, abs_of_pos hdQ, hdist]
  unfold SignedNearestEven
  push_cast
  rw [herr]
  refine ⟨(div_le_iff₀ hdQ).mpr ?_, ?_⟩
  · have hh : 2 * (Nat.dist n (k * d) : ℚ) ≤ d := by exact_mod_cast h.1
    linarith
  · intro heq
    have hh := (div_eq_iff (ne_of_gt hdQ)).mp heq
    have hmid : 2 * (Nat.dist n (k * d) : ℚ) = d := by linarith
    exact_mod_cast h.2 (by exact_mod_cast hmid)

private theorem SignedNearestEven.neg {n k : ℤ} {d : ℕ}
    (h : SignedNearestEven n d k) : SignedNearestEven (-n) d (-k) := by
  have herr : |((-k : ℤ) : ℚ) - ((-n : ℤ) : ℚ) / d| = |(k : ℚ) - (n : ℚ) / d| := by
    push_cast
    rw [neg_div, show -(k : ℚ) - -((n : ℚ) / d) = -((k : ℚ) - (n : ℚ) / d) by ring,
      abs_neg]
  exact ⟨by simpa only [herr] using h.1, fun heq => by have := h.2 (herr ▸ heq); omega⟩

private theorem roundEven_spec (n : ℤ) {d : ℕ} (hd : 0 < d) :
    SignedNearestEven n d (roundEven n d) := by
  have hdecomp : n.natAbs = n.natAbs / d * d + n.natAbs % d := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n.natAbs d).symm
  have h := signedNearestEven_of_nat hd (quotient_spec hdecomp (Nat.mod_lt _ hd))
  unfold roundEven
  split_ifs with hn
  · have hs := h.neg
    rwa [show -(n.natAbs : ℤ) = n by rw [Int.ofNat_natAbs_of_nonpos hn.le, neg_neg]] at hs
  · rwa [Int.natAbs_of_nonneg (le_of_not_gt hn)] at h

/-- The signed word lies in its nearest-even rounding cell for a positive denominator. -/
theorem roundEven_cell (n : ℤ) {d : ℕ} (hd : 0 < d) :
    |(roundEven n d : ℚ) - (n : ℚ) / d| ≤ 1 / 2 ∧
      (|(roundEven n d : ℚ) - (n : ℚ) / d| = 1 / 2 → roundEven n d % 2 = 0) :=
  roundEven_spec n hd

private theorem SignedNearestEven.unique {n k l : ℤ} {d : ℕ}
    (hk : SignedNearestEven n d k) (hl : SignedNearestEven n d l) : k = l := by
  by_contra hne
  have htriangle := abs_sub_le (k : ℚ) ((n : ℚ) / d) (l : ℚ)
  rw [abs_sub_comm ((n : ℚ) / d) (l : ℚ)] at htriangle
  have hcloseQ : |(k : ℚ) - (l : ℚ)| ≤ 1 := by linarith [hk.1, hl.1]
  have hclose : |k - l| ≤ 1 := by exact_mod_cast hcloseQ
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hclose
  have hadj : |k - l| = 1 := by
    apply (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mpr
    omega
  have hadjQ : |(k : ℚ) - (l : ℚ)| = 1 := by exact_mod_cast hadj
  have hkeven := hk.2 (by linarith only [hadjQ, htriangle, hk.1, hl.1])
  have hleven := hl.2 (by linarith only [hadjQ, htriangle, hk.1, hl.1])
  omega

private def phaseWord (n : ℤ) (d : ℕ) : ℤ :=
  2 * (n / (2 * (d : ℤ))) + phaseOffset (phase n d)

private theorem phaseWord_sub_operand (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (phaseWord n d : ℚ) - (n : ℚ) / d = residual (phase n d) := by
  have hdQ : (d : ℚ) ≠ 0 := by positivity
  have hcarry : ((n % (2 * (d : ℤ)) : ℤ) : ℚ) +
      ((n / (2 * (d : ℤ)) : ℤ) : ℚ) * (2 * (d : ℚ)) = (n : ℚ) := by
    exact_mod_cast Int.emod_add_ediv_mul n (2 * (d : ℤ))
  have hoperand : (n : ℚ) / d = 2 * ((n / (2 * (d : ℤ)) : ℤ) : ℚ) + 2 * phase n d := by
    rw [← hcarry]
    unfold phase
    field_simp
    ring
  unfold phaseWord residual
  push_cast
  linarith

/-- The signed, magnitude-rounded word has the period-two residual at every operand. -/
theorem roundEven_sub_operand (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (roundEven n d : ℚ) - (n : ℚ) / d = residual (phase n d) := by
  have herror := phaseWord_sub_operand n hd
  obtain ⟨ht₀, ht₁⟩ := phase_range n hd
  have hw : SignedNearestEven n d (phaseWord n d) := by
    unfold SignedNearestEven
    rw [herror]
    refine ⟨residual_abs_le ht₀ ht₁, ?_⟩
    intro hmid
    rcases residual_abs_eq_half ht₀ ht₁ hmid with h | h
    · rw [phaseWord, h]
      norm_num [phaseOffset]
    · rw [phaseWord, h]
      norm_num [phaseOffset]
  rw [(roundEven_spec n hd).unique hw, herror]

/-- The quarter atom is reached by an exact integer equality, with a negative residual. -/
theorem phase_lowerTie_iff (n : ℤ) {d : ℕ} (hd : 0 < d) :
    phase n d = 1 / 4 ↔ 2 * (n % (2 * (d : ℤ))) = (d : ℤ) := by
  have hdQ : 0 < 2 * (d : ℚ) := by positivity
  rw [phase, div_eq_iff (ne_of_gt hdQ)]
  constructor
  · intro h
    have heq : 2 * ((n % (2 * (d : ℤ)) : ℤ) : ℚ) = (d : ℚ) := by linarith
    exact_mod_cast heq
  · intro h
    have heq : 2 * ((n % (2 * (d : ℤ)) : ℤ) : ℚ) = (d : ℚ) := by exact_mod_cast h
    linarith

/-- The three-quarter atom is reached by an exact integer equality, with a positive residual. -/
theorem phase_upperTie_iff (n : ℤ) {d : ℕ} (hd : 0 < d) :
    phase n d = 3 / 4 ↔ 2 * (n % (2 * (d : ℤ))) = 3 * (d : ℤ) := by
  have hdQ : 0 < 2 * (d : ℚ) := by positivity
  rw [phase, div_eq_iff (ne_of_gt hdQ)]
  constructor
  · intro h
    have heq : 2 * ((n % (2 * (d : ℤ)) : ℤ) : ℚ) = 3 * (d : ℚ) := by linarith
    exact_mod_cast heq
  · intro h
    have heq : 2 * ((n % (2 * (d : ℤ)) : ℤ) : ℚ) = 3 * (d : ℚ) := by exact_mod_cast h
    linarith

theorem roundEven_even_at_tie (n : ℤ) {d : ℕ} (hd : 0 < d)
    (htie : phase n d = 1 / 4 ∨ phase n d = 3 / 4) : roundEven n d % 2 = 0 := by
  apply (roundEven_spec n hd).2
  rw [roundEven_sub_operand n hd]
  rcases htie with htie | htie
  · rw [htie, residual_lowerTie, abs_neg, abs_of_nonneg (by norm_num)]
  · rw [htie, residual_upperTie, abs_of_nonneg (by norm_num)]

/-- The two closed layers. Widths strictly below a quarter keep them disjoint. -/
def InLayer (eta t : ℚ) : Prop :=
  |t - 1 / 4| ≤ eta ∨ |t - 3 / 4| ≤ eta

instance (eta t : ℚ) : Decidable (InLayer eta t) := inferInstanceAs (Decidable (_ ∨ _))

private def affineRamp (eta displacement : ℚ) : ℚ :=
  displacement / eta / 2 - 2 * displacement

/-- Replace the residual by its linear interpolation across each closed layer. -/
def ramp (eta t : ℚ) : ℚ :=
  if |t - 1 / 4| ≤ eta then affineRamp eta (t - 1 / 4)
  else if |t - 3 / 4| ≤ eta then affineRamp eta (t - 3 / 4)
  else residual t

private def triangle (eta x : ℚ) : ℚ :=
  if |x| ≤ eta then
    if x < 0 then -(1 - |x| / eta) / 2
    else if 0 < x then (1 - |x| / eta) / 2
    else 0
  else 0

/-- Signed triangular contributions on the two layers, with the exact tie atoms. -/
def jump (eta t : ℚ) : ℚ :=
  if t = 1 / 4 then -(1 / 2)
  else if t = 3 / 4 then 1 / 2
  else triangle eta (t - 1 / 4) + triangle eta (t - 3 / 4)

private theorem layers_disjoint {eta t : ℚ} (hwidth : eta < 1 / 4)
    (ha : |t - 1 / 4| ≤ eta) (hb : |t - 3 / 4| ≤ eta) : False := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]

theorem jump_lowerTie (eta : ℚ) : jump eta (1 / 4) = -(1 / 2) := by
  simp [jump]

theorem jump_upperTie (eta : ℚ) : jump eta (3 / 4) = 1 / 2 := by
  norm_num [jump]

private theorem ramp_lowerTie {eta : ℚ} (heta : 0 ≤ eta) : ramp eta (1 / 4) = 0 := by
  simp [ramp, heta, affineRamp]

private theorem ramp_upperTie {eta : ℚ} (heta : 0 ≤ eta) (hwidth : eta < 1 / 4) :
    ramp eta (3 / 4) = 0 := by
  have hfar : ¬ |(3 / 4 : ℚ) - 1 / 4| ≤ eta := by
    intro h
    linarith [(abs_le.mp h).2]
  rw [ramp, if_neg hfar]
  simp [heta, affineRamp]

theorem jump_eq_zero_outside {eta t : ℚ} (heta : 0 ≤ eta) (hout : ¬ InLayer eta t) :
    jump eta t = 0 := by
  have ha : ¬ |t - 1 / 4| ≤ eta := fun h => hout (Or.inl h)
  have hb : ¬ |t - 3 / 4| ≤ eta := fun h => hout (Or.inr h)
  have hta : t ≠ 1 / 4 := by
    intro h
    exact ha (by simp [h, heta])
  have htb : t ≠ 3 / 4 := by
    intro h
    exact hb (by simp [h, heta])
  simp only [jump, if_neg hta, if_neg htb, triangle, if_neg ha, if_neg hb, add_zero]

/-- The exact residual is the ramp plus the signed correction, including both ties. -/
theorem residual_eq_ramp_add_jump {eta : ℚ} (heta : 0 < eta) (hwidth : eta < 1 / 4)
    (t : ℚ) : residual t = ramp eta t + jump eta t := by
  by_cases ha : |t - 1 / 4| ≤ eta
  · have hb : ¬ |t - 3 / 4| ≤ eta := layers_disjoint hwidth ha
    have hfar : t < 3 / 4 := by linarith [(abs_le.mp ha).2]
    rcases lt_trichotomy t (1 / 4) with ht | rfl | ht
    · have hx := sub_neg.mpr ht
      simp only [residual, phaseOffset, if_neg ht.not_gt, if_neg hfar.not_ge, ramp, jump,
        if_pos ha, if_neg hb, if_neg ht.ne, if_neg hfar.ne, affineRamp, triangle,
        if_pos hx]
      rw [abs_of_neg hx]
      push_cast
      ring
    · rw [residual_lowerTie, ramp_lowerTie heta.le, jump_lowerTie, zero_add]
    · have hx := sub_pos.mpr ht
      simp only [residual, phaseOffset, if_pos ht, if_neg hfar.not_ge, ramp, jump,
        if_pos ha, if_neg hb, if_neg ht.ne', if_neg hfar.ne, affineRamp, triangle,
        if_neg hx.not_gt, if_pos hx]
      rw [abs_of_pos hx]
      push_cast
      ring
  · by_cases hb : |t - 3 / 4| ≤ eta
    · have hfar : 1 / 4 < t := by linarith [(abs_le.mp hb).1]
      rcases lt_trichotomy t (3 / 4) with ht | rfl | ht
      · have hx := sub_neg.mpr ht
        simp only [residual, phaseOffset, if_pos hfar, if_neg ht.not_ge, ramp, jump,
          if_neg ha, if_pos hb, if_neg ht.ne, if_neg hfar.ne', affineRamp, triangle,
          if_pos hx]
        rw [abs_of_neg hx]
        push_cast
        ring
      · rw [residual_upperTie, ramp_upperTie heta.le hwidth, jump_upperTie, zero_add]
      · have hx := sub_pos.mpr ht
        simp only [residual, phaseOffset, if_pos hfar, if_pos ht.le, ramp, jump,
          if_neg ha, if_pos hb, if_neg ht.ne', if_neg hfar.ne', affineRamp, triangle,
          if_neg hx.not_gt, if_pos hx]
        rw [abs_of_pos hx]
        push_cast
        ring
    · rw [ramp, if_neg ha, if_neg hb, jump_eq_zero_outside heta.le (by exact not_or.mpr ⟨ha, hb⟩),
        add_zero]

private theorem triangle_eq_zero_of_edge {eta x : ℚ} (heta : 0 < eta) (hx : |x| = eta) :
    triangle eta x = 0 := by
  simp [triangle, hx, ne_of_gt heta]

/-- All four endpoints count as layer points and their jump contribution is zero. -/
theorem jump_eq_zero_of_edge {eta t : ℚ} (heta : 0 < eta) (hwidth : eta < 1 / 4)
    (hedge : |t - 1 / 4| = eta ∨ |t - 3 / 4| = eta) :
    InLayer eta t ∧ jump eta t = 0 := by
  rcases hedge with ha | hb
  · have hb : ¬ |t - 3 / 4| ≤ eta := layers_disjoint hwidth ha.le
    have hta : t ≠ 1 / 4 := by
      intro h
      simp [h, ne_of_lt heta] at ha
    have htb : t ≠ 3 / 4 := by
      intro h
      exact hb (by simp [h, heta.le])
    refine ⟨Or.inl ha.le, ?_⟩
    rw [jump, if_neg hta, if_neg htb, triangle_eq_zero_of_edge heta ha,
      show triangle eta (t - 3 / 4) = 0 from if_neg hb, add_zero]
  · have ha : ¬ |t - 1 / 4| ≤ eta := fun h => layers_disjoint hwidth h hb.le
    have hta : t ≠ 1 / 4 := by
      intro h
      exact ha (by simp [h, heta.le])
    have htb : t ≠ 3 / 4 := by
      intro h
      simp [h, ne_of_lt heta] at hb
    refine ⟨Or.inr hb.le, ?_⟩
    rw [jump, if_neg hta, if_neg htb, triangle_eq_zero_of_edge heta hb,
      show triangle eta (t - 1 / 4) = 0 from if_neg ha, add_zero]

private theorem triangle_abs_le {eta x : ℚ} (heta : 0 < eta) :
    |triangle eta x| ≤ 1 / 2 := by
  have hnonneg : 0 ≤ |x| / eta := div_nonneg (abs_nonneg _) heta.le
  unfold triangle
  split_ifs with hl
  all_goals rw [abs_le]
  · have hone : |x| / eta ≤ 1 := (div_le_one heta).mpr hl
    constructor <;> linarith
  · have hone : |x| / eta ≤ 1 := (div_le_one heta).mpr hl
    constructor <;> linarith
  · norm_num
  · norm_num

theorem jump_abs_le {eta : ℚ} (heta : 0 < eta) (hwidth : eta < 1 / 4) (t : ℚ) :
    |jump eta t| ≤ 1 / 2 := by
  by_cases ha : t = 1 / 4
  · norm_num [ha, jump_lowerTie]
  by_cases hb : t = 3 / 4
  · norm_num [hb, jump_upperTie]
  rw [jump, if_neg ha, if_neg hb]
  by_cases hla : |t - 1 / 4| ≤ eta
  · have hlb : ¬ |t - 3 / 4| ≤ eta := layers_disjoint hwidth hla
    rw [show triangle eta (t - 3 / 4) = 0 from if_neg hlb, add_zero]
    exact triangle_abs_le heta
  · rw [show triangle eta (t - 1 / 4) = 0 from if_neg hla, zero_add]
    exact triangle_abs_le heta

theorem residual_reflect (t : ℚ) : residual (1 - t) = -residual t := by
  unfold residual phaseOffset
  split_ifs <;> push_cast <;> linarith

theorem ramp_reflect {eta : ℚ} (hwidth : eta < 1 / 4) (t : ℚ) :
    ramp eta (1 - t) = -ramp eta t := by
  unfold ramp
  rw [show 1 - t - 1 / 4 = -(t - 3 / 4) by ring,
    show 1 - t - 3 / 4 = -(t - 1 / 4) by ring, abs_neg, abs_neg]
  by_cases ha : |t - 1 / 4| ≤ eta
  · have hb := layers_disjoint hwidth ha
    rw [if_neg hb, if_pos ha, if_pos ha, affineRamp, affineRamp]
    ring
  · by_cases hb : |t - 3 / 4| ≤ eta
    · rw [if_pos hb, if_neg ha, if_pos hb, affineRamp, affineRamp]
      ring
    · simp only [if_neg ha, if_neg hb, residual_reflect]

theorem residual_half_period_off_tie {t : ℚ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2)
    (htie : t ≠ 1 / 4) : residual (t + 1 / 2) = residual t := by
  unfold residual phaseOffset
  split_ifs <;> push_cast <;> (first | linarith | grind)

/-- On the first half of the unit interval, shifting by a half takes the ramp
to the identical second half. Reflection exchanges the two endpoints. -/
theorem ramp_half_period {eta t : ℚ} (heta : 0 ≤ eta) (hwidth : eta < 1 / 4)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) : ramp eta (t + 1 / 2) = ramp eta t := by
  have hfarA : ¬ |t + 1 / 2 - 1 / 4| ≤ eta := by
    intro h
    linarith [(abs_le.mp h).2]
  have hfarB : ¬ |t - 3 / 4| ≤ eta := by
    intro h
    linarith [(abs_le.mp h).1]
  unfold ramp
  rw [if_neg hfarA, if_neg hfarB, show t + 1 / 2 - 3 / 4 = t - 1 / 4 by ring]
  by_cases ha : |t - 1 / 4| ≤ eta
  · simp only [if_pos ha]
  · have htie : t ≠ 1 / 4 := by
      intro h
      exact ha (by simp [h, heta])
    simp only [if_neg ha, residual_half_period_off_tie ht₀ ht₁ htie]

section FinitePhaseCharges

variable {ι : Type*}

/-- A finite signed phase pairing. Each weight may include its elapsed duration. -/
def phaseCharge (s : Finset ι) (theta weight : ι → ℚ) (test : ℚ → ℚ) : ℚ :=
  ∑ i ∈ s, weight i * test (theta i)

def positiveLayerMass (s : Finset ι) (theta comparison : ι → ℚ) (eta : ℚ) : ℚ :=
  ∑ i ∈ s, if InLayer eta (theta i) then comparison i else 0

theorem phaseCharge_decompose (s : Finset ι) (theta weight : ι → ℚ)
    {eta : ℚ} (heta : 0 < eta) (hwidth : eta < 1 / 4) :
    phaseCharge s theta weight residual =
      phaseCharge s theta weight (ramp eta) + phaseCharge s theta weight (jump eta) := by
  unfold phaseCharge
  simp only [residual_eq_ramp_add_jump heta hwidth, mul_add, Finset.sum_add_distrib]

/-- The area of the centered CDF, summed atom by atom on the unit interval. -/
def discrepancyArea (s : Finset ι) (theta weight : ι → ℚ) : ℚ :=
  ∑ i ∈ s, weight i * (1 / 2 - theta i)

/-- At `strict = true` use the CDF left limit. -/
def discrepancyAt (s : Finset ι) (theta weight : ι → ℚ) (t : ℚ) (strict : Bool) : ℚ :=
  ∑ i ∈ s, weight i * ((if (if strict then theta i < t else theta i ≤ t) then 1 else 0) - t)

/-- The first threshold uses the CDF value, and the second uses its left limit. -/
theorem phaseCharge_eq_discrepancy (s : Finset ι) (theta weight : ι → ℚ) :
    phaseCharge s theta weight residual =
      2 * discrepancyArea s theta weight -
        discrepancyAt s theta weight (1 / 4) false - discrepancyAt s theta weight (3 / 4) true := by
  unfold phaseCharge discrepancyArea discrepancyAt
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change weight i * residual (theta i) =
    2 * (weight i * (1 / 2 - theta i)) -
      weight i * ((if theta i ≤ 1 / 4 then 1 else 0) - 1 / 4) -
      weight i * ((if theta i < 3 / 4 then 1 else 0) - 3 / 4)
  unfold residual phaseOffset
  by_cases ha : theta i ≤ 1 / 4
  · have hb : theta i < 3 / 4 := ha.trans_lt (by norm_num)
    simp only [if_neg (not_lt.mpr ha), if_neg hb.not_ge, if_pos ha, if_pos hb]
    push_cast
    ring
  · by_cases hb : theta i < 3 / 4
    · simp only [if_pos (lt_of_not_ge ha), if_neg hb.not_ge, if_neg ha, if_pos hb]
      push_cast
      ring
    · simp only [if_pos (lt_of_not_ge ha), if_pos (le_of_not_gt hb), if_neg ha, if_neg hb]
      push_cast
      ring

/-- The absolute value is taken after summing the signed layer correction. -/
theorem abs_phaseCharge_jump_le (s : Finset ι) (theta weight comparison : ι → ℚ)
    {eta : ℚ} (heta : 0 < eta) (hwidth : eta < 1 / 4)
    (hdom : ∀ i ∈ s, |weight i| ≤ comparison i) :
    |phaseCharge s theta weight (jump eta)| ≤ (1 / 2) * positiveLayerMass s theta comparison eta := by
  unfold phaseCharge positiveLayerMass
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  by_cases hl : InLayer eta (theta i)
  · rw [if_pos hl, abs_mul]
    calc
      _ ≤ |weight i| * (1 / 2) :=
        mul_le_mul_of_nonneg_left (jump_abs_le heta hwidth _) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (1 / 2)]
        exact mul_le_mul_of_nonneg_right (hdom i hi) (by norm_num)
  · simp [if_neg hl, jump_eq_zero_outside heta.le hl]

end FinitePhaseCharges

/-- Zero total signed mass and zero residual and jump charges are compatible with
positive comparison mass at the exact ties, uniformly for every admissible layer. -/
theorem signedJump_zero_with_positiveLayerMass :
    ∃ (theta weight : Fin 3 → ℚ),
      (∀ i, 0 ≤ theta i ∧ theta i < 1) ∧
      (∑ i, weight i) = 0 ∧ phaseCharge Finset.univ theta weight residual = 0 ∧
      ∀ eta : ℚ, 0 < eta → eta < 1 / 4 →
        phaseCharge Finset.univ theta weight (jump eta) = 0 ∧
        positiveLayerMass Finset.univ theta (fun i => |weight i|) eta = 1 / 32 := by
  let theta : Fin 3 → ℚ := ![0, 1 / 4, 3 / 4]
  let weight : Fin 3 → ℚ := ![-(1 / 32), 1 / 64, 1 / 64]
  refine ⟨theta, weight, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [theta]
  · rw [Fin.sum_univ_three]
    change -(1 / 32 : ℚ) + 1 / 64 + 1 / 64 = 0
    norm_num
  · have hzero : residual 0 = 0 := by norm_num [residual, phaseOffset]
    simp only [phaseCharge, Fin.sum_univ_three]
    change -(1 / 32) * residual 0 + (1 / 64) * residual (1 / 4) +
      (1 / 64) * residual (3 / 4) = 0
    rw [hzero, residual_lowerTie, residual_upperTie]
    norm_num
  · intro eta heta hwidth
    have hzero : ¬ InLayer eta 0 := by
      intro hl
      rcases hl with hl | hl <;> linarith [(abs_le.mp hl).1]
    have ha : InLayer eta (1 / 4) := Or.inl (by simp [heta.le])
    have hb : InLayer eta (3 / 4) := Or.inr (by simp [heta.le])
    constructor
    · simp only [phaseCharge, Fin.sum_univ_three]
      change -(1 / 32) * jump eta 0 + (1 / 64) * jump eta (1 / 4) +
        (1 / 64) * jump eta (3 / 4) = 0
      rw [jump_eq_zero_outside heta.le hzero, jump_lowerTie, jump_upperTie]
      norm_num
    · simp only [positiveLayerMass, Fin.sum_univ_three]
      change (if InLayer eta 0 then |-(1 / 32)| else 0) +
        (if InLayer eta (1 / 4) then |(1 / 64 : ℚ)| else 0) +
        (if InLayer eta (3 / 4) then |(1 / 64 : ℚ)| else 0) = 1 / 32
      rw [if_neg hzero, if_pos ha, if_pos hb]
      norm_num

inductive CutTrace where
  | incoming
  | outgoing
  deriving DecidableEq

structure CutQuery where
  width : ℕ
  cut : ℕ
  trace : CutTrace

/-- An incoming trace includes the last evolution. Its outgoing trace also includes
the following overlap. Stages alternate evolution and overlap, starting at zero. -/
def CutQuery.stageCount (q : CutQuery) : ℕ :=
  match q.trace with
  | .incoming => 2 * q.cut - 1
  | .outgoing => 2 * q.cut

/-- The chronological stages applied after a source is injected by its evolution. -/
def CutQuery.suffix {P : Type*} (q : CutQuery) (stages : List P) (window : Fin q.cut) : List P :=
  (stages.take q.stageCount).drop (2 * window.val + 1)

theorem suffix_outgoing {P : Type*} (stages : List P) {width cut : ℕ} (window : Fin cut)
    (hcomplete : 2 * cut ≤ stages.length) :
    (CutQuery.mk width cut .outgoing).suffix stages window =
      (CutQuery.mk width cut .incoming).suffix stages window ++
        [stages[2 * cut - 1]'(by have := window.isLt; omega)] := by
  change (stages.take (2 * cut)).drop (2 * window.val + 1) =
    (stages.take (2 * cut - 1)).drop (2 * window.val + 1) ++ _
  have hw := window.isLt
  have hlast : 2 * cut - 1 < stages.length := by omega
  have hnext : 2 * cut - 1 + 1 = 2 * cut := by omega
  have hprefix := List.take_succ_eq_append_getElem hlast
  rw [hnext] at hprefix
  rw [hprefix, List.drop_append_of_le_length]
  rw [List.length_take]
  omega

/-- A source charge before multiplying by `-1/4`. The caller supplies the elapsed
residual vector, the paired chronological operators, and this query's signed row. -/
def CutQuery.sourceCharge {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (q : CutQuery) (stages : List (V →ₗ[ℚ] V)) (row : V →ₗ[ℚ] ℚ)
    (window : Fin q.cut) (elapsedResidual : V) : ℚ :=
  row ((q.suffix stages window).foldl (fun v stage => stage v) elapsedResidual)

section SignedVerdict

variable {ι : Type*} [DecidableEq ι]

/-- The observation associated with one signed source ledger and `rho = 1/4`. -/
def observation (whole : Finset ι) (charge : ι → ℚ) : ℚ :=
  -(1 / 4) * ∑ i ∈ whole, charge i

/-- Propagate independent enclosures for the selected part and its disjoint complement. -/
theorem observation_interval {whole selected : Finset ι} (charge : ι → ℚ)
    (hsubset : selected ⊆ whole) {loA hiA loC hiC : ℚ}
    (ha : loA ≤ (∑ i ∈ selected, charge i) ∧ (∑ i ∈ selected, charge i) ≤ hiA)
    (hc : loC ≤ (∑ i ∈ whole \ selected, charge i) ∧ (∑ i ∈ whole \ selected, charge i) ≤ hiC) :
    -(hiA + hiC) / 4 ≤ observation whole charge ∧
      observation whole charge ≤ -(loA + loC) / 4 := by
  unfold observation
  rw [← Finset.sum_sdiff (f := charge) hsubset]
  constructor <;> linarith [ha.1, ha.2, hc.1, hc.2]

/-- The oriented source margin yields an observation of the opposite sign. -/
theorem observation_signed_margin {whole selected : Finset ι} (charge : ι → ℚ)
    (hsubset : selected ⊆ whole) {sigma a c : ℚ} (hSign : sigma = -1 ∨ sigma = 1)
    (ha : a ≤ sigma * (∑ i ∈ selected, charge i))
    (hc : -c ≤ sigma * (∑ i ∈ whole \ selected, charge i)) :
    (a - c) / 4 ≤ -sigma * observation whole charge := by
  unfold observation
  rw [← Finset.sum_sdiff (f := charge) hsubset]
  rcases hSign with rfl | rfl <;> linarith

theorem abs_observation_ge_signed_margin {whole selected : Finset ι} (charge : ι → ℚ)
    (hsubset : selected ⊆ whole) {sigma a c : ℚ} (hSign : sigma = -1 ∨ sigma = 1)
    (ha : a ≤ sigma * (∑ i ∈ selected, charge i))
    (hc : -c ≤ sigma * (∑ i ∈ whole \ selected, charge i)) :
    (a - c) / 4 ≤ |observation whole charge| := by
  have h := observation_signed_margin charge hsubset hSign ha hc
  rcases hSign with rfl | rfl <;>
    linarith [le_abs_self (observation whole charge), neg_le_abs (observation whole charge)]

end SignedVerdict

/-- Both archived witnesses select all shifted windows starting on or after time
`1/4` in the same prefix. `Fin q.cut` includes the window ending at the cut. -/
def shiftedPostQuarter (q : CutQuery) {ι : Type*} (whole : Finset (Fin q.cut × ι)) :
    Finset (Fin q.cut × ι) :=
  whole.filter (fun i => i.1.val % 2 = 1 ∧ q.width ≤ 4 * i.1.val)

def terminal4096 : CutQuery := ⟨4096, 2560, .outgoing⟩

def overtake4096 : CutQuery := ⟨4096, 1782, .outgoing⟩

/-- Arithmetic implication of the conservative bounds in the terminal
compensation witness at the outgoing `5/8` trace. The source bounds are hypotheses. -/
theorem terminal4096_margin
    (charge : Fin terminal4096.cut × Fin 4095 → ℚ)
    (ha : (150 : ℚ) / 1000000 ≤ -(∑ i ∈ shiftedPostQuarter terminal4096 Finset.univ, charge i))
    (hc : (∑ i ∈ Finset.univ \ shiftedPostQuarter terminal4096 Finset.univ, charge i) ≤
      (118 : ℚ) / 1000000) :
    (8 : ℚ) / 1000000 ≤ observation Finset.univ charge := by
  have h := observation_signed_margin (whole := Finset.univ)
    (selected := shiftedPostQuarter terminal4096 Finset.univ) charge
    (Finset.filter_subset _ _) (Or.inl (rfl : (-1 : ℚ) = -1))
    (a := 150 / 1000000) (c := 118 / 1000000)
    (by simpa only [neg_one_mul] using ha) (by simpa only [neg_one_mul, neg_le_neg_iff] using hc)
  linarith

/-- Arithmetic implication of outward-rounded charge bounds in the earlier
overtake witness at the outgoing `1782/4096` trace. -/
theorem overtake4096_margin
    (charge : Fin overtake4096.cut × Fin 4095 → ℚ)
    (ha : (102357 : ℚ) / 1000000000 ≤ -(∑ i ∈ shiftedPostQuarter overtake4096 Finset.univ, charge i))
    (hc : (∑ i ∈ Finset.univ \ shiftedPostQuarter overtake4096 Finset.univ, charge i) ≤
      (98569 : ℚ) / 1000000000) :
    (947 : ℚ) / 1000000000 ≤ observation Finset.univ charge := by
  have h := observation_signed_margin (whole := Finset.univ)
    (selected := shiftedPostQuarter overtake4096 Finset.univ) charge
    (Finset.filter_subset _ _) (Or.inl (rfl : (-1 : ℚ) = -1))
    (a := 102357 / 1000000000) (c := 98569 / 1000000000)
    (by simpa only [neg_one_mul] using ha) (by simpa only [neg_one_mul, neg_le_neg_iff] using hc)
  linarith

end Navier.FlatDyadicPhase
