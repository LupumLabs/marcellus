import Mhd.Frontiers.RankOneKypCollisionBase
import Mathlib.Tactic.LinearCombination

/-! The joint collision multiplier, normalized to have frequency coefficient one. -/

namespace Mhd.RankOneKypJointDualData

open RankOneKypCollisionBase
open RankOneKypLowerCertificates

noncomputable section

-- Homogeneous polynomials in (p,1). The homogenization clears the denominator
-- of the univariate root representation without introducing any divisions.
private def remainder (p l q : ℝ) := l - p - 2 * q * l
private def g (q : ℝ) := 7 - 4 * q
private def k (p l : ℝ) := 5 * l + 4 * p
private def e (p l q : ℝ) := (4 * q + 7) * p + (24 * q - 7) * l
private def j (p l q : ℝ) := (14 - 8 * q) * p + (24 * q - 7) * l

private def n2 (p l q : ℝ) := 4 * e p l q * e p l q * q * k p l
private def n1 (p l q : ℝ) := n2 p l q + 16 * e p l q * j p l q * q * p
private def n3 (p l q : ℝ) :=
  p * k p l * (-g q * (2 * q * l + remainder p l q) * (e p l q + j p l q)
    + (g q + 16 * q) * e p l q * p)
private def n4 (p q : ℝ) :=
  n3 p 1 q + 16 * q * p * k p 1 * (remainder p 1 q * (e p 1 q + j p 1 q) - e p 1 q * p)

private def off14 (p q : ℝ) :=
  -(remainder p 1 q) * (e p 1 q + j p 1 q) * q * q * p * k p 1
private def off23 (p q : ℝ) := -(e p 1 q) * p * q * q * p * k p 1

private def zResidual (p l q : ℝ) :=
  (g q * l - 4 * remainder p l q) * n1 p l q - g q * n3 p l q
    + 8 * q * p * k p l * ((g q + 8 * q) * remainder p l q * (e p l q + j p l q)
      - e p l q * e p l q)

private def pNum (q : ℝ) := 245 - 546 * q - 1776 * q ^ 2 - 224 * q ^ 3
private def pDen (q : ℝ) := 336 * q ^ 2 + 1008 * q + 147

private theorem zResidual_zero (r : Root) : zResidual r.p 1 r.q = 0 := by
  have hq : 0 < r.q := lt_trans (by norm_num) r.q_bounds.1
  have hden : pDen r.q ≠ 0 := by unfold pDen; positivity
  have hhom (p l q : ℝ) :
      zResidual (l * p) l q = l ^ 4 * zResidual p 1 q := by
    unfold zResidual n1 n2 n3 g k e j remainder
    ring
  have hfactor (q : ℝ) :
      zResidual (pNum q) (pDen q) q =
        -28 * (4 * q - 7) *
          (4014080 * q ^ 7 + 38907904 * q ^ 6 + 86234112 * q ^ 5 +
            75036416 * q ^ 4 - 45399872 * q ^ 3 - 53985456 * q ^ 2 -
            4273780 * q + 2941225) * rootPolynomial q := by
    unfold zResidual n1 n2 n3 g k e j remainder pNum pDen rootPolynomial
    ring
  specialize hhom r.p (pDen r.q) r.q
  have hs : pDen r.q * r.p = pNum r.q := r.p_relation
  rw [hs, hfactor, r.zero, mul_zero] at hhom
  exact (mul_eq_zero.mp hhom.symm).resolve_left (pow_ne_zero _ hden)

private def raw14 (r : Root) := -(512 / 75 : ℝ) * off14 r.p r.q / (r.z * -r.y)
private def raw23 (r : Root) := -(512 / 75 : ℝ) * off23 r.p r.q / (r.w * -r.y)

private def raw (r : Root) : Fin 6 → ℝ :=
  ![n1 r.p 1 r.q, n2 r.p 1 r.q, n3 r.p 1 r.q, n4 r.p r.q, raw14 r, raw23 r]

private def scale (r : Root) :=
  4 * r.z * raw r 0 - 4 * r.z * raw r 2 + 2 * r.y * raw r 4 - 2 * r.x * raw r 5

/-- Diagonal entries in matrix order followed by twice the entries at (1,4)
and (2,3). These coordinates pair directly with the six retained pencil entries. -/
def combined (r : Root) (i : Fin 6) : ℝ := raw r i / scale r

private theorem raw_stationary (r : Root) :
    let L := raw r;
    -4 * r.A * L 0 + 4 * r.A * L 1 - 2 * r.W * L 5 = 0 ∧
    (4 * r.W - 15 / 2 * r.z) * L 0 - 4 * r.W * L 2 +
      (2 * r.B - 15 / 4 * r.y) * L 4 + 2 * r.A * L 5 = 0 ∧
    -(15 / 2) * r.w * L 1 - 2 * r.A * L 4 + (-2 * r.B - 15 / 4 * r.y) * L 5 = 0 ∧
    (-4 * r.B - 15 / 2 * r.y) * L 2 + (4 * r.B - 15 / 2 * r.y) * L 3 +
      (2 * r.W - 15 / 4 * r.z) * L 4 - 15 / 4 * r.w * L 5 = 0 ∧
    -4 * r.x * L 0 + 4 * r.x * L 1 - 2 * r.w * L 4 + 2 * r.z * L 5 = 0 ∧
    -4 * r.y * L 2 + 4 * r.y * L 3 + 2 * r.z * L 4 - 2 * r.w * L 5 = 0 := by
  have hp : 0 < r.p := lt_trans (by norm_num) r.p_bounds.1
  have hq : 0 < r.q := lt_trans (by norm_num) r.q_bounds.1
  have hx : 0 < r.x := lt_trans (by norm_num) r.x_bounds.1
  have hz : 0 < r.z := lt_trans (by norm_num) r.z_bounds.1
  have hw : 0 < r.w := lt_trans (by norm_num) r.w_bounds.1
  have hy : r.y < 0 := lt_trans r.y_bounds.2 (by norm_num)
  have hA : 0 < r.A := lt_trans (by norm_num) r.A_bounds.1
  have hB : 0 < r.B := lt_trans (by norm_num) r.B_bounds.1
  let R := remainder r.p 1 r.q
  let G := g r.q
  let K := k r.p 1
  let E := e r.p 1 r.q
  let J := j r.p 1 r.q
  let U := off14 r.p r.q
  let V := off23 r.p r.q
  have hR : 0 < R := by
    dsimp [R, remainder]
    linarith only [r.p_bounds.2, r.q_bounds.2]
  have hzsq : r.z ^ 2 = 16 / 75 * R := by
    simpa [R, remainder] using r.z_sq
  have hwsq := r.w_sq
  have hysq := r.y_sq
  have hWz : r.W * r.z = G / 10 := r.W_mul_z
  have hBy : r.B * r.y = -G / 20 := by
    dsimp [G, g]
    linarith only [r.B_mul_y]
  have hAx : r.A * r.x = K / 20 := by simpa [K, k] using r.A_mul_x
  have hBy' : 64 * r.q * r.B = -15 * G * r.y := by
    apply (mul_right_cancel₀ (ne_of_lt hy))
    linear_combination (64 * r.q) * hBy + (15 * G) * hysq
  have hWz' : 32 * R * r.W = 15 * G * r.z := by
    apply (mul_right_cancel₀ hz.ne')
    linear_combination (32 * R) * hWz - (15 * G) * hzsq
  have hAw : r.A * r.w = r.B * r.z + r.W * r.y - (15 / 8) * r.z * r.y :=
    r.A_mul_w
  have hE : E = -G * R + 2 * G * r.q - 8 * r.q * R := by
    dsimp [E, G, R, e, g, remainder]
    ring
  have hJ : J = E + (G - 8 * r.q) * r.p := by
    dsimp [J, E, G, j, e, g]
    ring
  have hAw' : 64 * r.q * R * r.A * r.w = 15 * E * r.z * r.y := by
    linear_combination (64 * r.q * R) * hAw + (R * r.z) * hBy' +
      (2 * r.q * r.y) * hWz' - (15 * r.z * r.y) * hE
  have hAz' : 64 * r.q * r.p * r.A * r.z = 15 * E * r.w * r.y := by
    apply mul_right_cancel₀ (mul_ne_zero hw.ne' hz.ne')
    linear_combination (r.w ^ 2) * hAw' + (64 * r.q * r.p * r.A * r.w) * hzsq -
      (64 * r.q * R * r.A * r.w) * hwsq
  have hp23 := r.zero_entries.2.2.2.2.2
  change 2 * 1 * (r.A * r.z - r.B * r.w - r.W * r.x) -
    (15 / 4) * r.w * r.y = 0 at hp23
  have hWx' : 64 * r.q * r.p * r.W * r.x = 15 * J * r.w * r.y := by
    linear_combination -(32 * r.q * r.p) * hp23 + hAz' -
      (r.p * r.w) * hBy' - (15 * r.w * r.y) * hJ
  have h14 : r.z * r.y * raw r 4 = (512 / 75) * U := by
    change r.z * r.y * raw14 r = _
    unfold raw14
    field_simp [hz.ne', ne_of_lt hy]
    rfl
  have h23 : r.w * r.y * raw r 5 = (512 / 75) * V := by
    change r.w * r.y * raw23 r = _
    unfold raw23
    field_simp [hw.ne', ne_of_lt hy]
    rfl
  have hB4 : r.q * r.B * r.z * raw r 4 = -(8 / 5) * G * U := by
    linear_combination (r.z * raw r 4 / 64) * hBy' - (15 * G / 64) * h14
  have hB5 : r.q * r.B * r.w * raw r 5 = -(8 / 5) * G * V := by
    linear_combination (r.w * raw r 5 / 64) * hBy' - (15 * G / 64) * h23
  have hW4 : R * r.W * r.y * raw r 4 = (16 / 5) * G * U := by
    linear_combination (r.y * raw r 4 / 32) * hWz' + (15 * G / 32) * h14
  have hA4 : r.q * R * r.A * r.w * raw r 4 = (8 / 5) * E * U := by
    linear_combination (raw r 4 / 64) * hAw' + (15 * E / 64) * h14
  have hA5 : r.q * r.p * r.A * r.z * raw r 5 = (8 / 5) * E * V := by
    linear_combination (raw r 5 / 64) * hAz' + (15 * E / 64) * h23
  have hW5 : r.q * r.p * r.W * r.x * raw r 5 = (8 / 5) * J * V := by
    linear_combination (raw r 5 / 64) * hWx' + (15 * J / 64) * h23
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (show r.x * (5 * r.q * r.p) ≠ 0 by positivity)
    rw [mul_zero]
    have heq : -K * r.q * r.p * (raw r 0 - raw r 1) - 16 * J * V = 0 := by
      change -K * r.q * r.p * (n1 r.p 1 r.q - n2 r.p 1 r.q) - 16 * J * V = 0
      dsimp [K, J, V, n1, n2, off23]
      ring
    linear_combination heq - (20 * r.q * r.p * (raw r 0 - raw r 1)) * hAx - 10 * hW5
  · apply mul_left_cancel₀ (show r.z * (5 * r.q * r.p / 2) ≠ 0 by positivity)
    rw [mul_zero]
    have heq : r.q * r.p * ((G - 4 * R) * raw r 0 - G * raw r 2) -
        8 * r.p * (G + 8 * r.q) * U + 8 * E * V = 0 := by
      calc
        _ = r.q * r.p * zResidual r.p 1 r.q := by
          dsimp [R, G, E, U, V, zResidual, off14, off23, raw]
          ring
        _ = 0 := by rw [zResidual_zero, mul_zero]
    linear_combination heq + (10 * r.q * r.p * (raw r 0 - raw r 2)) * hWz -
      (75 / 4 * r.q * r.p * raw r 0) * hzsq + (5 * r.p) * hB4 -
      (75 / 8 * r.q * r.p) * h14 + 5 * hA5
  · apply mul_left_cancel₀ (show r.w * (5 * r.q * R / 8) ≠ 0 by positivity)
    rw [mul_zero]
    have heq : -(r.p * r.q * R) * raw r 1 - 2 * E * U +
        2 * R * (G - 8 * r.q) * V = 0 := by
      dsimp [R, G, E, U, V, raw, n2, off14, off23]
      linear_combination (2 * remainder r.p 1 r.q * e r.p 1 r.q * r.q ^ 2 * r.p * k r.p 1) * hJ
    linear_combination heq - (75 / 16 * r.q * R * raw r 1) * hwsq -
      (5 / 4) * hA4 - (5 / 4 * R) * hB5 - (75 / 32 * r.q * R) * h23
  · apply mul_left_cancel₀ (show r.y * (5 * R) ≠ 0 from
      mul_ne_zero (ne_of_lt hy) (by positivity))
    rw [mul_zero]
    have heq : R * (G - 8 * r.q) * raw r 2 - R * (G + 8 * r.q) * raw r 3 +
        (32 * G - 128 * R) * U - 128 * R * V = 0 := by
      dsimp [R, G, U, V, raw, n3, n4, off14, off23]
      ring
    linear_combination heq + (20 * R * (raw r 3 - raw r 2)) * hBy -
      (75 / 2 * R * (raw r 2 + raw r 3)) * hysq + 10 * hW4 -
      (75 / 4 * R) * h14 - (75 / 4 * R) * h23
  · apply mul_left_cancel₀ (show r.A * (5 * r.q * r.p * R) ≠ 0 by positivity)
    rw [mul_zero]
    have heq : -(K * r.q * r.p * R) * (raw r 0 - raw r 1) -
        16 * E * r.p * U + 16 * E * R * V = 0 := by
      dsimp [R, K, E, U, V, raw, n1, n2, off14, off23]
      ring
    linear_combination heq - (20 * r.q * r.p * R * (raw r 0 - raw r 1)) * hAx -
      (10 * r.p) * hA4 + (10 * R) * hA5
  · apply mul_left_cancel₀ (show r.B * (5 * r.q) ≠ 0 by positivity)
    rw [mul_zero]
    have heq : G * r.q * (raw r 2 - raw r 3) - 16 * G * U + 16 * G * V = 0 := by
      dsimp [G, U, V, raw, n3, n4, off14, off23]
      ring
    linear_combination heq - (20 * r.q * (raw r 2 - raw r 3)) * hBy +
      10 * hB4 - 10 * hB5

-- Outward rational bounds for the same polynomial formulas.
private structure Enclosure (x : ℝ) where
  lo : ℚ
  hi : ℚ
  lower : (lo : ℝ) ≤ x
  upper : x ≤ (hi : ℝ)

private def Enclosure.exact (c : ℚ) (x : ℝ) (hc : (c : ℝ) = x := by norm_num) :
    Enclosure x :=
  ⟨c, c, le_of_eq hc, le_of_eq hc.symm⟩

private def Enclosure.add {x y : ℝ} (a : Enclosure x) (b : Enclosure y) :
    Enclosure (x + y) :=
  ⟨a.lo + b.lo, a.hi + b.hi, by push_cast; exact add_le_add a.lower b.lower,
    by push_cast; exact add_le_add a.upper b.upper⟩

private def Enclosure.neg {x : ℝ} (a : Enclosure x) : Enclosure (-x) :=
  ⟨-a.hi, -a.lo, by push_cast; exact neg_le_neg a.upper,
    by push_cast; exact neg_le_neg a.lower⟩

private def Enclosure.sub {x y : ℝ} (a : Enclosure x) (b : Enclosure y) :
    Enclosure (x - y) :=
  ⟨a.lo - b.hi, a.hi - b.lo, by push_cast; exact sub_le_sub a.lower b.upper,
    by push_cast; exact sub_le_sub a.upper b.lower⟩

private theorem fixed_mul_lower {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y := by
  rcases le_total 0 y with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb h)

private theorem fixed_mul_upper {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with h | h
  · exact (mul_le_mul_of_nonneg_right hb h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha h).trans (le_max_left _ _)

private def Enclosure.mul {x y : ℝ} (a : Enclosure x) (b : Enclosure y) :
    Enclosure (x * y) where
  lo := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  hi := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  lower := by
    push_cast
    have h₁ := fixed_mul_lower b.lower b.upper (a.lo : ℝ)
    have h₂ := fixed_mul_lower b.lower b.upper (a.hi : ℝ)
    rw [mul_comm (b.lo : ℝ), mul_comm (b.hi : ℝ), mul_comm y] at h₁ h₂
    exact (min_le_min h₁ h₂).trans (fixed_mul_lower a.lower a.upper y)
  upper := by
    push_cast
    have h₁ := fixed_mul_upper b.lower b.upper (a.lo : ℝ)
    have h₂ := fixed_mul_upper b.lower b.upper (a.hi : ℝ)
    rw [mul_comm (b.lo : ℝ), mul_comm (b.hi : ℝ), mul_comm y] at h₁ h₂
    exact (fixed_mul_upper a.lower a.upper y).trans (max_le_max h₁ h₂)

private def Enclosure.invPos {x : ℝ} (a : Enclosure x) (h : 0 < a.lo) :
    Enclosure x⁻¹ where
  lo := a.hi⁻¹
  hi := a.lo⁻¹
  lower := by
    push_cast
    have h' : (0 : ℝ) < a.lo := by exact_mod_cast h
    exact inv_anti₀ (h'.trans_le a.lower) a.upper
  upper := by
    push_cast
    have h' : (0 : ℝ) < a.lo := by exact_mod_cast h
    exact inv_anti₀ h' a.lower

private def Enclosure.divPos {x y : ℝ} (a : Enclosure x) (b : Enclosure y)
    (h : 0 < b.lo) : Enclosure (x / y) :=
  let c := a.mul (b.invPos h)
  ⟨c.lo, c.hi, by simpa only [div_eq_mul_inv] using c.lower,
    by simpa only [div_eq_mul_inv] using c.upper⟩

private theorem Enclosure.lt_of_lower {x : ℝ} (a : Enclosure x) {c : ℚ}
    (h : c < a.lo) : (c : ℝ) < x :=
  (by exact_mod_cast h : (c : ℝ) < a.lo).trans_le a.lower

private theorem Enclosure.lt_of_upper {x : ℝ} (a : Enclosure x) {c : ℚ}
    (h : a.hi < c) : x < (c : ℝ) :=
  a.upper.trans_lt (by exact_mod_cast h)

private def Enclosure.ofBounds {x : ℝ} (lo hi : ℚ)
    (h : (lo : ℝ) < x ∧ x < (hi : ℝ)) : Enclosure x :=
  ⟨lo, hi, h.1.le, h.2.le⟩

private def Enclosure.outward {x : ℝ} (a : Enclosure x) (lo hi : ℚ)
    (hlo : lo ≤ a.lo) (hhi : a.hi ≤ hi) : Enclosure x :=
  ⟨lo, hi, (by exact_mod_cast hlo : (lo : ℝ) ≤ a.lo).trans a.lower,
    a.upper.trans (by exact_mod_cast hhi)⟩

local macro "check_interval" : tactic => `(tactic|
  (dsimp (config := { zetaDelta := true }) only [Enclosure.exact, Enclosure.ofBounds,
    Enclosure.add, Enclosure.sub, Enclosure.mul, Enclosure.neg, Enclosure.invPos,
    Enclosure.divPos, Enclosure.outward]
   norm_num [min_def, max_def]))

/-- Physical objective multipliers rounded to the nearest thousandth. -/
def physicalWeightCenter (i : Fin 6) : ℝ :=
  (![341602, 330733, 186905, 129570, -84681, -16230] : Fin 6 → ℝ) i / 1000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem scale_and_combined_bounds (r : Root) :
    0 < scale r ∧
    (1409 / 1000 < combined r 0 ∧ 1365 / 1000 < combined r 1 ∧
    771 / 1000 < combined r 2 ∧ 534 / 1000 < combined r 3 ∧
    -(350 / 1000) < combined r 4 ∧ combined r 4 < 350 / 1000 ∧
    -(68 / 1000) < combined r 5 ∧ combined r 5 < 68 / 1000) ∧
    ∀ i, |128 * r.W * combined r i - physicalWeightCenter i| ≤ 1 / 1000 := by
  let bp : Enclosure r.p := Enclosure.ofBounds (5567470520 / 10 ^ 11) (5567470521 / 10 ^ 11)
    (by push_cast; constructor <;> linarith only [r.p_tight.1, r.p_tight.2])
  let bq : Enclosure r.q := Enclosure.ofBounds (23045269773 / 10 ^ 11) (23045269774 / 10 ^ 11)
    (by
      have hl := r.lo
      have hu := r.hi
      unfold rootLo at hl
      unfold rootHi at hu
      push_cast
      constructor <;> linarith only [hl, hu])
  let bx : Enclosure r.x := Enclosure.ofBounds (184788 / 10 ^ 6) (184789 / 10 ^ 6)
    (by push_cast; exact r.x_bounds)
  let bz : Enclosure r.z := Enclosure.ofBounds (3211379431 / 10 ^ 10) (3211379432 / 10 ^ 10)
    (by push_cast; constructor <;> linarith only [r.z_tight.1, r.z_tight.2])
  let bw : Enclosure r.w := Enclosure.ofBounds (1089828906 / 10 ^ 10) (1089828907 / 10 ^ 10)
    (by push_cast; constructor <;> linarith only [r.w_tight.1, r.w_tight.2])
  let by_ : Enclosure r.y := Enclosure.ofBounds (-2217278562 / 10 ^ 10) (-2217278561 / 10 ^ 10)
    (by push_cast; constructor <;> linarith only [r.negY_tight.1, r.negY_tight.2])
  let c1 := Enclosure.exact 1 1
  let c2 := Enclosure.exact 2 2
  let c4 := Enclosure.exact 4 4
  let c5 := Enclosure.exact 5 5
  let c7 := Enclosure.exact 7 7
  let c8 := Enclosure.exact 8 8
  let c14 := Enclosure.exact 14 14
  let c16 := Enclosure.exact 16 16
  let c24 := Enclosure.exact 24 24
  let cOff := (Enclosure.exact (512 / 75) (512 / 75)).neg
  let bR : Enclosure (remainder r.p 1 r.q) := ((c1.sub bp).sub ((c2.mul bq).mul c1)).outward
    (48341989931 / 10 ^ 11) (48341989934 / 10 ^ 11) (by check_interval) (by check_interval)
  let bG : Enclosure (g r.q) := (c7.sub (c4.mul bq)).outward
    (607818920904 / 10 ^ 11) (607818920908 / 10 ^ 11) (by check_interval) (by check_interval)
  let bK : Enclosure (k r.p 1) := ((c5.mul c1).add (c4.mul bp)).outward
    (522269882080 / 10 ^ 11) (522269882084 / 10 ^ 11) (by check_interval) (by check_interval)
  let bE : Enclosure (e r.p 1 r.q) :=
    ((((c4.mul bq).add c7).mul bp).add (((c24.mul bq).sub c7).mul c1)).outward
      (-102809077405 / 10 ^ 11) (-102809077372 / 10 ^ 11) (by check_interval) (by check_interval)
  let bJ : Enclosure (j r.p 1 r.q) :=
    (((c14.sub (c8.mul bq)).mul bp).add (((c24.mul bq).sub c7).mul c1)).outward
      (-79233246976 / 10 ^ 11) (-79233246938 / 10 ^ 11) (by check_interval) (by check_interval)
  let bm2 : Enclosure (raw r 1) := ((((c4.mul bE).mul bE).mul bq).mul bK).outward
    (508861616438 / 10 ^ 11) (508861616792 / 10 ^ 11) (by check_interval) (by check_interval)
  let bm1 : Enclosure (raw r 0) :=
    (bm2.add ((((c16.mul bE).mul bJ).mul bq).mul bp)).outward
      (525584016932 / 10 ^ 11) (525584017304 / 10 ^ 11) (by check_interval) (by check_interval)
  let bm3 : Enclosure (raw r 2) := ((bp.mul bK).mul
    (((bG.neg.mul (((c2.mul bq).mul c1).add bR)).mul (bE.add bJ)).add
      (((bG.add (c16.mul bq)).mul bE).mul bp))).outward
    (287570320142 / 10 ^ 11) (287570320342 / 10 ^ 11) (by check_interval) (by check_interval)
  let bm4 : Enclosure (raw r 3) := (bm3.add ((((c16.mul bq).mul bp).mul bK).mul
    ((bR.mul (bE.add bJ)).sub (bE.mul bp)))).outward
    (199355047238 / 10 ^ 11) (199355047505 / 10 ^ 11) (by check_interval) (by check_interval)
  let bU := (((((bR.neg.mul (bE.add bJ)).mul bq).mul bq).mul bp).mul bK).outward
    (1358981036 / 10 ^ 11) (1358981038 / 10 ^ 11) (by check_interval) (by check_interval)
  let bV := (((((bE.neg.mul bp).mul bq).mul bq).mul bp).mul bK).outward
    (88390560 / 10 ^ 11) (88390561 / 10 ^ 11) (by check_interval) (by check_interval)
  let bzy := bz.mul by_.neg
  let bwy := bw.mul by_.neg
  let bm5 : Enclosure (raw r 4) := ((cOff.mul bU).divPos bzy (by check_interval)).outward
    (-130289739403 / 10 ^ 11) (-130289739110 / 10 ^ 11) (by check_interval) (by check_interval)
  let bm6 : Enclosure (raw r 5) := ((cOff.mul bV).divPos bwy (by check_interval)).outward
    (-24971004183 / 10 ^ 11) (-24971003865 / 10 ^ 11) (by check_interval) (by check_interval)
  let bs : Enclosure (scale r) :=
    (((((c4.mul bz).mul bm1).sub ((c4.mul bz).mul bm3)).add
      ((c2.mul by_).mul bm5)).sub ((c2.mul bx).mul bm6)).outward
      (372747328468 / 10 ^ 11) (372747379745 / 10 ^ 11) (by check_interval) (by check_interval)
  have hs : (0 : ℚ) < bs.lo := by check_interval
  constructor
  · exact_mod_cast bs.lt_of_lower hs
  constructor
  · have h0 := (bm1.divPos bs hs).lt_of_lower (c := 1409 / 1000) (by check_interval)
    have h1 := (bm2.divPos bs hs).lt_of_lower (c := 1365 / 1000) (by check_interval)
    have h2 := (bm3.divPos bs hs).lt_of_lower (c := 771 / 1000) (by check_interval)
    have h3 := (bm4.divPos bs hs).lt_of_lower (c := 534 / 1000) (by check_interval)
    have h4l := (bm5.divPos bs hs).lt_of_lower (c := -(350 / 1000)) (by check_interval)
    have h4u := (bm5.divPos bs hs).lt_of_upper (c := 350 / 1000) (by check_interval)
    have h5l := (bm6.divPos bs hs).lt_of_lower (c := -(68 / 1000)) (by check_interval)
    have h5u := (bm6.divPos bs hs).lt_of_upper (c := 68 / 1000) (by check_interval)
    push_cast at h0 h1 h2 h3 h4l h4u h5l h5u
    exact ⟨h0, h1, h2, h3, h4l, h4u, h5l, h5u⟩
  let bW := Enclosure.ofBounds (1892703 / 10 ^ 6) (1892704 / 10 ^ 6)
    (by push_cast; exact r.W_bounds)
  let b128W := (Enclosure.exact 128 128).mul bW
  have bound {x : ℝ} (a : Enclosure x) (n : ℚ)
      (hl : (n - 1) / 1000 ≤ (b128W.mul (a.divPos bs hs)).lo)
      (hu : (b128W.mul (a.divPos bs hs)).hi ≤ (n + 1) / 1000) :
      |128 * r.W * (x / scale r) - (n : ℝ) / 1000| ≤ 1 / 1000 := by
    let t := (b128W.mul (a.divPos bs hs)).outward _ _ hl hu
    have h₁ := t.lower
    have h₂ := t.upper
    change (((n - 1) / 1000 : ℚ) : ℝ) ≤ _ at h₁
    change _ ≤ (((n + 1) / 1000 : ℚ) : ℝ) at h₂
    push_cast at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro i
  fin_cases i
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm1 (341602) (by check_interval) (by check_interval)
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm2 (330733) (by check_interval) (by check_interval)
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm3 (186905) (by check_interval) (by check_interval)
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm4 (129570) (by check_interval) (by check_interval)
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm5 (-84681) (by check_interval) (by check_interval)
  · simpa [combined, physicalWeightCenter, Matrix.cons_val_succ] using
      bound bm6 (-16230) (by check_interval) (by check_interval)

/-- Rational signs sufficient for the strict block-diagonal split. -/
theorem combined_bounds (r : Root) :
    1409 / 1000 < combined r 0 ∧ 1365 / 1000 < combined r 1 ∧
    771 / 1000 < combined r 2 ∧ 534 / 1000 < combined r 3 ∧
    -(350 / 1000) < combined r 4 ∧ combined r 4 < 350 / 1000 ∧
    -(68 / 1000) < combined r 5 ∧ combined r 5 < 68 / 1000 :=
  (scale_and_combined_bounds r).2.1

/-- Certified entrywise errors for the six multipliers in physical objective units. -/
theorem physical_weights_bounds (r : Root) (i : Fin 6) :
    |128 * r.W * combined r i - physicalWeightCenter i| ≤ 1 / 1000 :=
  (scale_and_combined_bounds r).2.2 i

/-- Exact stationarity in the seven retained coordinates in the order
`x, z, w, y, A, B, W`. -/
theorem combined_stationary (r : Root) :
    let L := combined r;
    -4 * r.A * L 0 + 4 * r.A * L 1 - 2 * r.W * L 5 = 0 ∧
    (4 * r.W - 15 / 2 * r.z) * L 0 - 4 * r.W * L 2 +
      (2 * r.B - 15 / 4 * r.y) * L 4 + 2 * r.A * L 5 = 0 ∧
    -(15 / 2) * r.w * L 1 - 2 * r.A * L 4 + (-2 * r.B - 15 / 4 * r.y) * L 5 = 0 ∧
    (-4 * r.B - 15 / 2 * r.y) * L 2 + (4 * r.B - 15 / 2 * r.y) * L 3 +
      (2 * r.W - 15 / 4 * r.z) * L 4 - 15 / 4 * r.w * L 5 = 0 ∧
    -4 * r.x * L 0 + 4 * r.x * L 1 - 2 * r.w * L 4 + 2 * r.z * L 5 = 0 ∧
    -4 * r.y * L 2 + 4 * r.y * L 3 + 2 * r.z * L 4 - 2 * r.w * L 5 = 0 ∧
    4 * r.z * L 0 - 4 * r.z * L 2 + 2 * r.y * L 4 - 2 * r.x * L 5 = 1 := by
  have hs := (scale_and_combined_bounds r).1.ne'
  obtain ⟨hx, hz, hw, hy, hA, hB⟩ := raw_stationary r
  dsimp only [combined]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (scale r)⁻¹ * hx
  · linear_combination (scale r)⁻¹ * hz
  · linear_combination (scale r)⁻¹ * hw
  · linear_combination (scale r)⁻¹ * hy
  · linear_combination (scale r)⁻¹ * hA
  · linear_combination (scale r)⁻¹ * hB
  · field_simp
    unfold scale
    ring

end

end Mhd.RankOneKypJointDualData
