import Navier.Semantics.UnitSign.DepthLower.Basic

/-! Leaf laws for the dip family `X^m + (A X - 1)^2`, whose value at `1/A` is `A^(-m)`.

A passing leaf whose closed interval holds `1/A` at relative position `t ∈ [1/A, 1 - 1/A]`
is short: the endpoint floor gives `2 w^2 A^m ≤ 2^m` at the native degree, and a step of
relative length `min(t, 1 - t) / R` gives `w^2 A^m ≤ 3 R^2` at any formal degree `R ≥ m`.
On a dyadic leaf, odd `A > 1` puts `1/A` at such a position. At the native degree, cells
whose interiors miss `1/A` pass, and so do cells holding `1/A` once they are short enough. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace DepthLower

/-- The real dip polynomial. -/
abbrev dipR (m A : ℕ) : ℝ[X] := X ^ m + (C (A : ℝ) * X - 1) ^ 2

theorem dipR_eval (m A : ℕ) (u : ℝ) : (dipR m A).eval u = u ^ m + (A * u - 1) ^ 2 := by
  simp

theorem dipR_degree {m : ℕ} (hm : 2 ≤ m) (A : ℕ) : (dipR m A).natDegree ≤ m := by
  have h2 : ((C (A : ℝ) * X - 1) ^ 2).natDegree ≤ 2 := by compute_degree
  exact natDegree_add_le_of_degree_le (natDegree_X_pow_le m) (h2.trans hm)

theorem dipR_pos (m A : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < (dipR m A).eval u := by
  rw [dipR_eval]
  rcases eq_or_lt_of_le hu with rfl | hu
  · have : (0 : ℝ) ≤ 0 ^ m := pow_nonneg le_rfl m
    simp only [mul_zero, zero_sub, even_two, Even.neg_pow, one_pow]
    linarith
  · have := pow_pos hu m
    positivity

theorem restricted_dipR {m : ℕ} (hm : 2 ≤ m) (A : ℕ) (low width : ℝ) (k : Fin (m + 1)) :
    restricted m (dipR m A) low width k =
      restricted m (X ^ m) low width k +
        ((A * low - 1) ^ 2 + 2 * (A * low - 1) * (A * width) * k / m +
          (A * width) ^ 2 * (k * (k - 1)) / (m * (m - 1))) := by
  rw [dipR, restricted_add, restricted_square hm]

/-- At the native degree a cell `[low, low + w]` with `low ≥ 0` on one side of `1/A`, in the
product form `(A low - 1)(A (low + w) - 1) ≥ 0`, passes. -/
theorem dipR_far {m : ℕ} (hm : 2 ≤ m) (A : ℕ) {low width : ℝ} (hlow : 0 ≤ low)
    (hw : 0 ≤ width) (h : 0 ≤ (A * low - 1) * (A * (low + width) - 1)) :
    Passes m (dipR m A) low width := by
  have hdeg := dipR_degree hm A
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [restricted_dipR hm]
    refine add_nonneg (restricted_nonneg_of_coeff (coeff_X_pow_nonneg m) hlow hw k)
      (square_coeff_nonneg hm ?_ k)
    have e : A * (low + width) - 1 = (A * low - 1) + A * width := by ring
    rwa [e] at h
  · rw [restricted_first hdeg]
    exact dipR_pos m A hlow
  · rw [restricted_last hdeg]
    exact dipR_pos m A (by linarith)

/-- At the native degree a cell `[low, low + w]` with `low ≥ 0` reaching `1/A` passes once
`A^(m+2) w^2 ≤ 1` and `2 A m w ≤ 1`. -/
theorem dipR_near {m A : ℕ} (hm : 2 ≤ m) (hA : 0 < A) {low width : ℝ} (hlow : 0 ≤ low)
    (hw : 0 ≤ width) (hx : 1 / (A : ℝ) ≤ low + width)
    (h1 : (A : ℝ) ^ (m + 2) * width ^ 2 ≤ 1) (h2 : 2 * A * m * width ≤ 1) :
    Passes m (dipR m A) low width := by
  have hdeg := dipR_degree hm A
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := (A : ℝ) with ha_def
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [restricted_dipR hm, ← ha_def]
    -- the monomial part is at least `low^m ≥ a^(-m) / 2`
    have hmono := restricted_ge_first (N := m) (natDegree_X_pow_le m) (coeff_X_pow_nonneg m)
      hlow hw k
    rw [eval_pow, eval_X] at hmono
    have haw : a * width * m ≤ 1 / 2 := by nlinarith
    have hbase : (1 - a * width) / a ≤ low := by
      rw [div_le_iff₀ ha]
      have : 1 ≤ a * (low + width) := by rwa [div_le_iff₀ ha, mul_comm] at hx
      linarith
    have hpos : 0 ≤ 1 - a * width := by
      have : a * width ≤ a * width * m := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have hbern : 1 / 2 ≤ (1 - a * width) ^ m := by
      have := one_add_mul_le_pow (a := -(a * width)) (by nlinarith) m
      have e : 1 + -(a * width) = 1 - a * width := by ring
      rw [e] at this
      nlinarith
    have hlowm : (1 / 2) / a ^ m ≤ low ^ m := by
      calc
        (1 / 2) / a ^ m ≤ (1 - a * width) ^ m / a ^ m := by gcongr
        _ = ((1 - a * width) / a) ^ m := by rw [div_pow]
        _ ≤ low ^ m := pow_le_pow_left₀ (div_nonneg hpos ha.le) hbase m
    -- the square part loses at most `(a w)^2 / (4 (m - 1)) ≤ a^(-m) / 4`
    have hsq := square_coeff_floor hm (a * low - 1) (a * width) k
    have hloss : (a * width) ^ 2 / (4 * (m - 1)) ≤ (1 / 4) / a ^ m := by
      have ham : 0 < a ^ m := by positivity
      have e1 : (a * width) ^ 2 * a ^ m ≤ 1 := by
        have : a ^ (m + 2) * width ^ 2 = (a * width) ^ 2 * a ^ m := by ring
        linarith
      rw [div_le_div_iff₀ (by nlinarith) ham]
      nlinarith
    have ham : 0 < 1 / a ^ m := by positivity
    have e1 : (1 / 2) / a ^ m = (1 / 2) * (1 / a ^ m) := by ring
    have e2 : (1 / 4) / a ^ m = (1 / 4) * (1 / a ^ m) := by ring
    rw [e1] at hlowm
    rw [e2] at hloss
    linarith
  · rw [restricted_first hdeg]
    exact dipR_pos m A hlow
  · rw [restricted_last hdeg]
    exact dipR_pos m A (by linarith)

/-- Odd `A ≥ 3` sits strictly inside every dyadic leaf whose closed interval holds `1/A`, at
offset `r / A` with `1 ≤ r ≤ A - 1`. -/
theorem odd_offset {A : ℕ} (hA : 3 ≤ A) (hodd : Odd A) (l : Leaf)
    (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high) :
    ∃ r : ℕ, 1 ≤ r ∧ r + 1 ≤ A ∧ 2 ^ l.depth = A * l.index + r := by
  have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
  have ha : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  rw [Leaf.high_eq] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only [Leaf.low] at h1
  rw [div_le_div_iff₀ hp ha, one_mul] at h1
  rw [div_le_div_iff₀ ha hp, one_mul] at h2
  have n1 : A * l.index ≤ 2 ^ l.depth := by
    have : ((A * l.index : ℕ) : ℝ) ≤ ((2 ^ l.depth : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n2 : 2 ^ l.depth ≤ A * l.index + A := by
    have : ((2 ^ l.depth : ℕ) : ℝ) ≤ ((A * l.index + A : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hndvd : ¬ A ∣ 2 ^ l.depth := by
    intro hd
    have hcop : Nat.Coprime A (2 ^ l.depth) :=
      ((Nat.coprime_two_left.mpr hodd).pow_left l.depth).symm
    have := hcop.eq_one_of_dvd hd
    omega
  have e1 : A * l.index ≠ 2 ^ l.depth := fun e => hndvd ⟨l.index, e.symm⟩
  have e2 : 2 ^ l.depth ≠ A * l.index + A := fun e => hndvd ⟨l.index + 1, by rw [e]; ring⟩
  exact ⟨2 ^ l.depth - A * l.index, by omega, by omega, by omega⟩

/-- The relative position of `1/A` in such a leaf. -/
theorem odd_position {A : ℕ} (hA : 3 ≤ A) (hodd : Odd A) (l : Leaf)
    (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high) :
    ∃ t : ℝ, (1 : ℝ) / A = l.low + l.width * t ∧ 1 / (A : ℝ) ≤ t ∧
      t ≤ 1 - 1 / A := by
  obtain ⟨r, hr1, hr2, he⟩ := odd_offset hA hodd l hx
  have ha : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) + 1 ≤ A := by exact_mod_cast hr2
  have he' : (2 : ℝ) ^ l.depth = A * l.index + r := by exact_mod_cast he
  refine ⟨r / A, ?_, ?_, ?_⟩
  · simp only [Leaf.low, Leaf.width]
    have e : (l.index : ℝ) / 2 ^ l.depth + 1 / 2 ^ l.depth * (r / A) =
        (A * l.index + r) / (A * 2 ^ l.depth) := by
      field_simp
    rw [e, ← he']
    field_simp
  · exact div_le_div_of_nonneg_right hr1' ha.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one ha]
    exact hr2'

end DepthLower

open DepthLower

/-- Native degree: a passing interval `[low, low + w]`, `low ≥ 0`, holding `1/A` at relative
position `t ∈ [1/A, 1 - 1/A]` has `2 w^2 A^m ≤ 2^m`. -/
theorem dip_passes_native {m A : ℕ} (hm : 2 ≤ m) (hA : 0 < A) {low width t : ℝ}
    (h : Passes m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) low width) (hlow : 0 ≤ low)
    (hw : 0 ≤ width) (hx : (1 : ℝ) / A = low + width * t) (ht0 : 1 / (A : ℝ) ≤ t)
    (ht1 : t ≤ 1 - 1 / A) :
    2 * width ^ 2 * A ^ m ≤ 2 ^ m := by
  have hdeg := dipR_degree hm A
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  set a : ℝ := (A : ℝ) with ha_def
  have hinv : 0 < 1 / a := by positivity
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hat : 1 ≤ a * t := by rwa [div_le_iff₀ ha, mul_comm] at ht0
  have hat' : 1 ≤ a * (1 - t) := by
    have : 1 / a ≤ 1 - t := by linarith
    rwa [div_le_iff₀ ha, mul_comm] at this
  have hfloor := endpoint_floor (by omega) hdeg h.1 ht
  simp only [dipR_eval, ← ha_def] at hfloor
  rw [← hx] at hfloor
  have hmid : a * (1 / a) - 1 = 0 := by field_simp; ring
  rw [hmid] at hfloor
  have hl : width ^ 2 ≤ low ^ m + (a * low - 1) ^ 2 := by
    have e : a * low - 1 = -(a * t) * width := by
      have : low = 1 / a - width * t := by linarith
      rw [this]
      field_simp
      ring
    have h1 : 1 ≤ (a * t) ^ 2 := by nlinarith
    have h2 : width ^ 2 ≤ (a * t) ^ 2 * width ^ 2 := by nlinarith [sq_nonneg width]
    have := pow_nonneg hlow m
    rw [e]
    nlinarith
  have hr : width ^ 2 ≤ (low + width) ^ m + (a * (low + width) - 1) ^ 2 := by
    have e : a * (low + width) - 1 = a * (1 - t) * width := by
      have : low = 1 / a - width * t := by linarith
      rw [this]
      field_simp
      ring
    have h1 : 1 ≤ (a * (1 - t)) ^ 2 := by nlinarith
    have h2 : width ^ 2 ≤ (a * (1 - t)) ^ 2 * width ^ 2 := by nlinarith [sq_nonneg width]
    have := pow_nonneg (by linarith : 0 ≤ low + width) m
    rw [e]
    nlinarith
  have hconv := half_pow_le m ht
  have h1t : 0 ≤ (1 - t) ^ m := pow_nonneg (by linarith) m
  have htm : 0 ≤ t ^ m := pow_nonneg ht.1 m
  have key : width ^ 2 * (2 * (1 / 2) ^ m) ≤ (1 / a) ^ m := by
    calc
      width ^ 2 * (2 * (1 / 2) ^ m) ≤ width ^ 2 * ((1 - t) ^ m + t ^ m) := by gcongr
      _ ≤ (low ^ m + (a * low - 1) ^ 2) * (1 - t) ^ m +
          ((low + width) ^ m + (a * (low + width) - 1) ^ 2) * t ^ m := by nlinarith
      _ ≤ (1 / a) ^ m + 0 ^ 2 := hfloor
      _ = (1 / a) ^ m := by ring
  have h2a : (0 : ℝ) < 2 ^ m * a ^ m := by positivity
  have := mul_le_mul_of_nonneg_right key h2a.le
  have e1 : width ^ 2 * (2 * (1 / 2) ^ m) * (2 ^ m * a ^ m) = 2 * width ^ 2 * a ^ m := by
    rw [one_div_pow]
    field_simp
  have e2 : (1 / a) ^ m * (2 ^ m * a ^ m) = 2 ^ m := by
    rw [one_div_pow]
    field_simp
  linarith

/-- Any formal degree `R ≥ m`: such an interval has `w^2 A^m ≤ 3 R^2`. -/
theorem dip_passes_elevated {m A R : ℕ} (hm : 2 ≤ m) (hmR : m ≤ R) (hA : 0 < A)
    {low width t : ℝ} (h : Passes R (X ^ m + (C (A : ℝ) * X - 1) ^ 2) low width)
    (hlow : 0 ≤ low) (hw : 0 ≤ width) (hx : (1 : ℝ) / A = low + width * t)
    (ht0 : 1 / (A : ℝ) ≤ t) (ht1 : t ≤ 1 - 1 / A) :
    width ^ 2 * A ^ m ≤ 3 * R ^ 2 := by
  have hdeg := (dipR_degree hm A).trans hmR
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  set a : ℝ := (A : ℝ) with ha_def
  have hR : (2 : ℝ) ≤ R := by exact_mod_cast hm.trans hmR
  have hR0 : (0 : ℝ) < R := by linarith
  have hinv : 0 < 1 / a := by positivity
  have hat : 1 ≤ a * t := by rwa [div_le_iff₀ ha, mul_comm] at ht0
  have hat' : 1 ≤ a * (1 - t) := by
    have : 1 / a ≤ 1 - t := by linarith
    rwa [div_le_iff₀ ha, mul_comm] at this
  have hRinv : 1 / (R : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR0 (by norm_num)]
    linarith
  have hRinv0 : 0 < 1 / (R : ℝ) := by positivity
  set c : ℝ := 1 + 1 / R with hc_def
  have hc3 : c ^ R ≤ 3 := (one_add_inv_pow_lt_three R).le
  have hxval : (dipR m A).eval (low + width * t) = (1 / a) ^ m := by
    rw [← hx, dipR_eval]
    have : a * (1 / a) - 1 = 0 := by field_simp; ring
    rw [this]
    ring
  -- a moved point `s` with `|s - t| = min (t, 1 - t) / R` and value at most `3 a^(-m)`
  obtain ⟨s, hs0, hs1, hsc, hsc', hgap⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s ≤ c * t ∧
      1 - s ≤ c * (1 - t) ∧ 1 / (R : ℝ) ≤ a * |s - t| := by
    rcases le_or_gt t (1 / 2) with hth | hth
    · refine ⟨t * c, by nlinarith, by nlinarith, by rw [mul_comm], by nlinarith, ?_⟩
      have e : t * c - t = t * (1 / R) := by rw [hc_def]; ring
      rw [e, abs_of_nonneg (by nlinarith), ← mul_assoc]
      nlinarith
    · refine ⟨t - (1 - t) * (1 / R), by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
      · rw [hc_def]
        nlinarith
      · have e : t - (1 - t) * (1 / R) - t = -((1 - t) * (1 / R)) := by ring
        rw [e, abs_neg, abs_of_nonneg (by nlinarith), ← mul_assoc]
        nlinarith
  have hmove := value_le_of_ratio hdeg h.1 hs0 hs1 hsc hsc'
  rw [hxval] at hmove
  have hz : 0 ≤ low + width * s := by positivity
  rw [dipR_eval] at hmove
  have hlin : a * (low + width * s) - 1 = a * width * (s - t) := by
    have : low = 1 / a - width * t := by linarith
    rw [this]
    field_simp
    ring
  rw [hlin] at hmove
  have hzm := pow_nonneg hz m
  have hsq : (width / R) ^ 2 ≤ (a * width * (s - t)) ^ 2 := by
    rw [mul_pow, mul_pow, ← sq_abs (s - t), div_pow]
    have h1 : (1 / (R : ℝ)) ^ 2 ≤ (a * |s - t|) ^ 2 := pow_le_pow_left₀ hRinv0.le hgap 2
    rw [mul_pow] at h1
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg width)
    calc
      width ^ 2 / (R : ℝ) ^ 2 = width ^ 2 * (1 / (R : ℝ)) ^ 2 := by ring
      _ ≤ width ^ 2 * (a ^ 2 * |s - t| ^ 2) := this
      _ = _ := by ring
  have hbound : (width / R) ^ 2 ≤ 3 * (1 / a) ^ m := by
    have h3 : c ^ R * (1 / a) ^ m ≤ 3 * (1 / a) ^ m :=
      mul_le_mul_of_nonneg_right hc3 (by positivity)
    linarith
  have ham : (0 : ℝ) < a ^ m := by positivity
  have := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 2 * a ^ m)
  have e1 : (width / R) ^ 2 * ((R : ℝ) ^ 2 * a ^ m) = width ^ 2 * a ^ m := by
    field_simp
  have e2 : 3 * (1 / a) ^ m * ((R : ℝ) ^ 2 * a ^ m) = 3 * R ^ 2 := by
    rw [one_div_pow]
    field_simp
  linarith

/-- Dyadic leaves at the native degree: a passing leaf whose closed interval holds
`1/A`, `A ≥ 3` odd, has `2 A^m ≤ 2^(m + 2 depth)`. -/
theorem dip_leaf_native {m A : ℕ} (hm : 2 ≤ m) (hA : 3 ≤ A) (hodd : Odd A) (l : Leaf)
    (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high)
    (h : LeafPositive m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) l) :
    2 * A ^ m ≤ 2 ^ (m + 2 * l.depth) := by
  obtain ⟨t, hxt, ht0, ht1⟩ := odd_position hA hodd l hx
  have hlow : 0 ≤ l.low := by unfold Leaf.low; positivity
  have key := dip_passes_native hm (by omega) h hlow l.width_pos.le hxt ht0 ht1
  simp only [Leaf.width] at key
  have hp : (0 : ℝ) < 4 ^ l.depth := by positivity
  have e : (1 / (2 : ℝ) ^ l.depth) ^ 2 = 1 / 4 ^ l.depth := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e] at key
  have key' : 2 * (A : ℝ) ^ m ≤ 2 ^ m * 4 ^ l.depth := by
    have := mul_le_mul_of_nonneg_right key hp.le
    field_simp at this
    linarith
  have e2 : (2 : ℝ) ^ m * 4 ^ l.depth = 2 ^ (m + 2 * l.depth) := by
    rw [pow_add, pow_mul]
    norm_num
  rw [e2] at key'
  exact_mod_cast key'

/-- Dyadic leaves at formal degree `R ≥ m`: `A^m ≤ 3 R^2 4^depth`. -/
theorem dip_leaf_elevated {m A R : ℕ} (hm : 2 ≤ m) (hmR : m ≤ R) (hA : 3 ≤ A) (hodd : Odd A)
    (l : Leaf) (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high)
    (h : LeafPositive R (X ^ m + (C (A : ℝ) * X - 1) ^ 2) l) :
    A ^ m ≤ 3 * R ^ 2 * 4 ^ l.depth := by
  obtain ⟨t, hxt, ht0, ht1⟩ := odd_position hA hodd l hx
  have hlow : 0 ≤ l.low := by unfold Leaf.low; positivity
  have key := dip_passes_elevated hm hmR (by omega) h hlow l.width_pos.le hxt ht0 ht1
  simp only [Leaf.width] at key
  have hp : (0 : ℝ) < 4 ^ l.depth := by positivity
  have e : (1 / (2 : ℝ) ^ l.depth) ^ 2 = 1 / 4 ^ l.depth := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e] at key
  have key' : (A : ℝ) ^ m ≤ 3 * R ^ 2 * 4 ^ l.depth := by
    have := mul_le_mul_of_nonneg_right key hp.le
    field_simp at this
    linarith
  exact_mod_cast key'

/-- The first cleared integer: on the leaf `(D, a)` the first Bernstein coefficient
`dip(a / 2^D)`, scaled by `2^(D m)`, is the integer `a^m + 2^(D (m - 2)) (A a - 2^D)^2`.
The multiplier `2^(D m)` is the convention of integer leaf arithmetic on the unreduced index
`a`; the width bounds below are for this multiplier, and a checker that reduces `a / 2^D`
first can work with smaller integers. -/
theorem dip_first_cleared {m : ℕ} (hm : 2 ≤ m) (A : ℕ) (l : Leaf) :
    (2 : ℝ) ^ (l.depth * m) *
        restricted m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) l.low l.width 0 =
      ((l.index ^ m + 2 ^ (l.depth * (m - 2)) * (A * l.index - 2 ^ l.depth) ^ 2 : ℤ) : ℝ) := by
  rw [restricted_first (dipR_degree hm A), dipR_eval]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [Leaf.low, Nat.add_sub_cancel]
  push_cast
  rw [pow_mul, pow_mul]
  have hp : (2 : ℝ) ^ l.depth ≠ 0 := by positivity
  generalize (2 : ℝ) ^ l.depth = q at hp ⊢
  rw [div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hp)]
  congr 1
  field_simp
  ring

/-- The index bound: a leaf of depth `D` with `2^D ≥ 2A` whose closed interval holds
`1/A` has `2^D ≤ 2 A a`; for `m ≥ 2` its first cleared integer with multiplier `2^(D m)`
(`dip_first_cleared`) is then at least `a^m ≥ (2^D / (2A))^m`. -/
theorem dip_index_lower {A : ℕ} (hA : 0 < A) (l : Leaf)
    (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high) (hD : 2 * A ≤ 2 ^ l.depth) :
    2 ^ l.depth ≤ 2 * A * l.index := by
  have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have h2 := hx.2
  rw [Leaf.high_eq, div_le_div_iff₀ ha hp, one_mul] at h2
  have n2 : 2 ^ l.depth ≤ A * l.index + A := by
    have : ((2 ^ l.depth : ℕ) : ℝ) ≤ ((A * l.index + A : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have e : 2 * A * l.index = 2 * (A * l.index) := by ring
  rw [e]
  omega

/-- Width: on such a leaf `2^(D m) ≤ (2A)^m a^m`, and `a^m` is at most the integer
`a^m + 2^(D (m - 2)) (A a - 2^D)^2`. For `m ≥ 2` that integer is the first coefficient
cleared with multiplier `2^(D m)` (`dip_first_cleared`), which therefore needs
`m (D - log2 (2A))` bits or more. -/
theorem dip_cleared_width {m A : ℕ} (hA : 0 < A) (l : Leaf)
    (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high) (hD : 2 * A ≤ 2 ^ l.depth) :
    (2 : ℤ) ^ (l.depth * m) ≤ (2 * A) ^ m * l.index ^ m ∧
      (l.index : ℤ) ^ m ≤
        l.index ^ m + 2 ^ (l.depth * (m - 2)) * (A * l.index - 2 ^ l.depth) ^ 2 := by
  have hi := dip_index_lower hA l hx hD
  refine ⟨?_, le_add_of_nonneg_right (by positivity)⟩
  rw [← mul_pow, pow_mul]
  have : ((2 ^ l.depth : ℕ) : ℤ) ≤ ((2 * A * l.index : ℕ) : ℤ) := by exact_mod_cast hi
  push_cast at this
  exact pow_le_pow_left₀ (by positivity) this m

/-- Counter-control: two real leaves split at `1/A` pass at the native degree. -/
theorem dip_two_leaves {m A : ℕ} (hm : 2 ≤ m) (hA : 0 < A) :
    Passes m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) 0 (1 / A) ∧
      Passes m (X ^ m + (C (A : ℝ) * X - 1) ^ 2) (1 / A) (1 - 1 / A) := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have ha0 : (0 : ℝ) < A := by linarith
  have hinv : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha
  constructor
  · refine dipR_far hm A le_rfl (by positivity) ?_
    have : (A : ℝ) * (0 + 1 / A) - 1 = 0 := by field_simp; ring
    rw [this, mul_zero]
  · refine dipR_far hm A (by positivity) (by linarith) ?_
    have : (A : ℝ) * (1 / A) - 1 = 0 := by field_simp; ring
    rw [this, zero_mul]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.dip_passes_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_passes_native

/-- info: 'Navier.Semantics.UnitSign.dip_passes_elevated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_passes_elevated

/-- info: 'Navier.Semantics.UnitSign.dip_leaf_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_leaf_native

/-- info: 'Navier.Semantics.UnitSign.dip_leaf_elevated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_leaf_elevated

/-- info: 'Navier.Semantics.UnitSign.dip_first_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_first_cleared

/-- info: 'Navier.Semantics.UnitSign.dip_index_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_index_lower

/-- info: 'Navier.Semantics.UnitSign.dip_two_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_two_leaves

/-- info: 'Navier.Semantics.UnitSign.dip_cleared_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_cleared_width
