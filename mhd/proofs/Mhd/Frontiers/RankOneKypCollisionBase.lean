import Mhd.Frontiers.RankOneKypLowerCertificates
import Mhd.Frontiers.RankOneKypRecoveryArcs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-! The exact algebraic base point of the terminal collision. -/

namespace Mhd.RankOneKypCollisionBase

open Matrix RankOneKypLowerCertificates RankOneKypTraceGap

noncomputable section

def rootLo : ℝ := 2304526977301068331650 / 10 ^ 22
def rootHi : ℝ := 2304526977301068331651 / 10 ^ 22

def rootPolynomial (q : ℝ) : ℝ :=
  25088 * q ^ 6 + 698880 * q ^ 5 + 924864 * q ^ 4 - 427840 * q ^ 3 -
    937566 * q ^ 2 + 298410 * q - 16807

/-- The root data used in reconstructing the positive branch of the collision. -/
structure Root where
  q : ℝ
  lo : rootLo < q
  hi : q < rootHi
  zero : rootPolynomial q = 0

private theorem continuous_rootPolynomial : Continuous rootPolynomial := by
  unfold rootPolynomial
  fun_prop

private theorem rootPolynomial_anti : StrictAntiOn rootPolynomial (Set.Icc (23 / 100) (1 / 4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_rootPolynomial.continuousOn
  intro q hq
  rw [interior_Icc] at hq
  have hderiv : HasDerivAt rootPolynomial
      (25088 * (6 * q ^ (6 - 1)) + 698880 * (5 * q ^ (5 - 1)) +
        924864 * (4 * q ^ (4 - 1)) - 427840 * (3 * q ^ (3 - 1)) -
        937566 * (2 * q ^ (2 - 1)) + 298410 * 1) q := by
    have h₆ := (hasDerivAt_pow 6 q).const_mul (25088 : ℝ)
    have h₅ := (hasDerivAt_pow 5 q).const_mul (698880 : ℝ)
    have h₄ := (hasDerivAt_pow 4 q).const_mul (924864 : ℝ)
    have h₃ := (hasDerivAt_pow 3 q).const_mul (427840 : ℝ)
    have h₂ := (hasDerivAt_pow 2 q).const_mul (937566 : ℝ)
    exact (((((h₆.add h₅).add h₄).sub h₃).sub h₂).add
      ((hasDerivAt_id q).const_mul (298410 : ℝ))).sub_const 16807
  have hpos : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 23 / 100).trans hq.1.le
  have h₃ := pow_lt_pow_left₀ hq.2 hpos (by decide : (3 : ℕ) ≠ 0)
  have h₄ := pow_lt_pow_left₀ hq.2 hpos (by decide : (4 : ℕ) ≠ 0)
  have h₅ := pow_lt_pow_left₀ hq.2 hpos (by decide : (5 : ℕ) ≠ 0)
  rw [hderiv.deriv]
  norm_num only [Nat.reduceSub]
  nlinarith only [hq.1, h₃, h₄, h₅, sq_nonneg q]

/-- The rational interval in the collision specification contains exactly one root. -/
theorem exists_unique_root : ∃! q, rootLo < q ∧ q < rootHi ∧ rootPolynomial q = 0 := by
  have hab : rootLo ≤ rootHi := by norm_num [rootLo, rootHi]
  have h₀ : 0 < rootPolynomial rootLo := by norm_num [rootPolynomial, rootLo]
  have h₁ : rootPolynomial rootHi < 0 := by norm_num [rootPolynomial, rootHi]
  obtain ⟨q, hq, hz⟩ := intermediate_value_Icc' hab continuous_rootPolynomial.continuousOn
    (show 0 ∈ Set.Icc (rootPolynomial rootHi) (rootPolynomial rootLo) from ⟨h₁.le, h₀.le⟩)
  have hl : rootLo < q := lt_of_le_of_ne hq.1 fun he => h₀.ne' (he.symm ▸ hz)
  have hh : q < rootHi := lt_of_le_of_ne hq.2 fun he => h₁.ne (he ▸ hz)
  refine ⟨q, ⟨hl, hh, hz⟩, ?_⟩
  intro b hb
  have hL : (23 / 100 : ℝ) < rootLo := by norm_num [rootLo]
  have hH : rootHi < (1 / 4 : ℝ) := by norm_num [rootHi]
  exact rootPolynomial_anti.injOn ⟨(hL.trans hb.1).le, (hb.2.1.trans hH).le⟩
    ⟨(hL.trans hl).le, (hh.trans hH).le⟩ (hb.2.2.trans hz.symm)

/-- The uniquely isolated collision root. -/
def root : Root :=
  let h := exists_unique_root.exists.choose_spec
  ⟨exists_unique_root.exists.choose, h.1, h.2.1, h.2.2⟩

private def pNum (q : ℝ) : ℝ := 245 - 546 * q - 1776 * q ^ 2 - 224 * q ^ 3
private def pDen (q : ℝ) : ℝ := 336 * q ^ 2 + 1008 * q + 147

/-- The reduced zero-pencil equation in squared coordinates. -/
def curve (p q : ℝ) : ℝ :=
  56 * p ^ 2 * q - 98 * p ^ 2 + 56 * p * q ^ 2 - 462 * p * q + 147 * p -
    576 * q ^ 2 + 336 * q - 49

def curveDp (p q : ℝ) : ℝ := 112 * p * q - 196 * p + 56 * q ^ 2 - 462 * q + 147
def curveDq (p q : ℝ) : ℝ := 56 * p ^ 2 + 112 * p * q - 462 * p - 1152 * q + 336

theorem curve_hasDerivAt_p (p q : ℝ) : HasDerivAt (fun s => curve s q) (curveDp p q) p := by
  have h := ((hasDerivAt_pow 2 p).const_mul (56 * q - 98)).add
    ((hasDerivAt_id' p).const_mul (56 * q ^ 2 - 462 * q + 147))
  convert h.add_const (-576 * q ^ 2 + 336 * q - 49) using 1 <;> first
    | rfl
    | funext s; simp only [curve, Pi.add_apply]; ring
    | norm_num [curveDp]; ring

theorem curve_hasDerivAt_q (p q : ℝ) : HasDerivAt (curve p) (curveDq p q) q := by
  have h := ((hasDerivAt_pow 2 q).const_mul (56 * p - 576)).add
    ((hasDerivAt_id' q).const_mul (56 * p ^ 2 - 462 * p + 336))
  convert h.add_const (-98 * p ^ 2 + 147 * p - 49) using 1 <;> first
    | rfl
    | funext s; simp only [curve, Pi.add_apply]; ring
    | norm_num [curveDq]; ring

namespace Root

variable (r : Root)

def p : ℝ := pNum r.q / pDen r.q
def z : ℝ := Real.sqrt ((16 / 75) * (1 - r.p - 2 * r.q))
def w : ℝ := Real.sqrt ((16 / 75) * r.p)
def y : ℝ := -Real.sqrt ((16 / 75) * r.q)

private def g : ℝ := 1 / 2 + (15 / 16) * (r.z ^ 2 + r.w ^ 2)
private def k : ℝ := (4 + 15 * r.w ^ 2) / 16
private def h : ℝ := (75 * r.y ^ 2 - 28) / 80

def W : ℝ := r.g / r.z
def B : ℝ := r.h / r.y
def A : ℝ := (r.B * r.z + r.W * r.y - (15 / 8) * r.z * r.y) / r.w
def x : ℝ := r.k / r.A

/-- The reduced collision point with coincident frequencies. -/
def point : ReducedPoint := ⟨r.x, r.z, r.w, r.y, r.A, r.B, r.W, 1⟩

theorem q_bounds : 230452 / 10 ^ 6 < r.q ∧ r.q < 230453 / 10 ^ 6 := by
  exact ⟨(by norm_num [rootLo] : (230452 / 10 ^ 6 : ℝ) < rootLo).trans r.lo,
    r.hi.trans (by norm_num [rootHi])⟩

theorem q_pos : 0 < r.q := (by norm_num : (0 : ℝ) < 230452 / 10 ^ 6).trans r.q_bounds.1

private theorem pDen_pos : 0 < pDen r.q := by
  have := r.q_pos
  unfold pDen
  positivity

theorem p_eq : r.p = (245 - 546 * r.q - 1776 * r.q ^ 2 - 224 * r.q ^ 3) /
    (336 * r.q ^ 2 + 1008 * r.q + 147) := rfl

private theorem pDen_mul_p : pDen r.q * r.p = pNum r.q := by
  rw [p, mul_div_cancel₀ _ r.pDen_pos.ne']

theorem p_relation : (336 * r.q ^ 2 + 1008 * r.q + 147) * r.p =
    245 - 546 * r.q - 1776 * r.q ^ 2 - 224 * r.q ^ 3 := r.pDen_mul_p

-- Keep enough precision in the intermediate intervals to verify the cost bracket.
theorem p_tight :
    5567470520998250916 / 10 ^ 20 < r.p ∧ r.p < 5567470520998250918 / 10 ^ 20 := by
  have hlo : 0 ≤ rootLo := by norm_num [rootLo]
  have h₂l := pow_lt_pow_left₀ r.lo hlo (by decide : (2 : ℕ) ≠ 0)
  have h₃l := pow_lt_pow_left₀ r.lo hlo (by decide : (3 : ℕ) ≠ 0)
  have h₂h := pow_lt_pow_left₀ r.hi r.q_pos.le (by decide : (2 : ℕ) ≠ 0)
  have h₃h := pow_lt_pow_left₀ r.hi r.q_pos.le (by decide : (3 : ℕ) ≠ 0)
  unfold p
  constructor
  · apply (lt_div_iff₀ r.pDen_pos).2
    have hh := r.hi
    unfold pNum pDen
    norm_num [rootHi] at hh h₂h h₃h
    linarith only [hh, h₂h, h₃h]
  · apply (div_lt_iff₀ r.pDen_pos).2
    have hl := r.lo
    unfold pNum pDen
    norm_num [rootLo] at hl h₂l h₃l
    linarith only [hl, h₂l, h₃l]

theorem p_bounds : 55674 / 10 ^ 6 < r.p ∧ r.p < 55675 / 10 ^ 6 := by
  constructor
  · exact (by norm_num : (55674 / 10 ^ 6 : ℝ) < 5567470520998250916 / 10 ^ 20).trans
      r.p_tight.1
  · exact r.p_tight.2.trans (by norm_num)

theorem p_pos : 0 < r.p := (by norm_num : (0 : ℝ) < 55674 / 10 ^ 6).trans r.p_bounds.1

theorem radicand_pos : 0 < 1 - r.p - 2 * r.q := by
  linarith only [r.p_bounds.2, r.q_bounds.2]

theorem z_sq : r.z ^ 2 = (16 / 75) * (1 - r.p - 2 * r.q) := by
  exact Real.sq_sqrt (mul_nonneg (by norm_num) r.radicand_pos.le)

theorem w_sq : r.w ^ 2 = (16 / 75) * r.p := by
  exact Real.sq_sqrt (mul_nonneg (by norm_num) r.p_pos.le)

theorem y_sq : r.y ^ 2 = (16 / 75) * r.q := by
  unfold y
  rw [neg_sq, Real.sq_sqrt (mul_nonneg (by norm_num) r.q_pos.le)]

theorem z_pos : 0 < r.z := Real.sqrt_pos.mpr (mul_pos (by norm_num) r.radicand_pos)
theorem w_pos : 0 < r.w := Real.sqrt_pos.mpr (mul_pos (by norm_num) r.p_pos)
theorem y_neg : r.y < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) r.q_pos))

theorem z_tight : 321137943139 / 10 ^ 12 < r.z ∧ r.z < 321137943140 / 10 ^ 12 := by
  have hl := r.lo
  have hh := r.hi
  unfold rootLo at hl
  unfold rootHi at hh
  unfold z
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    linarith only [r.p_tight.2, hh]
  · apply (Real.sqrt_lt' (by norm_num)).2
    linarith only [r.p_tight.1, hl]

theorem w_tight : 108982890605 / 10 ^ 12 < r.w ∧ r.w < 108982890606 / 10 ^ 12 := by
  unfold w
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    linarith only [r.p_tight.1]
  · apply (Real.sqrt_lt' (by norm_num)).2
    linarith only [r.p_tight.2]

theorem negY_tight :
    221727856126 / 10 ^ 12 < -r.y ∧ -r.y < 221727856127 / 10 ^ 12 := by
  have hl := r.lo
  have hh := r.hi
  unfold rootLo at hl
  unfold rootHi at hh
  simp only [y, neg_neg]
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    linarith only [hl]
  · apply (Real.sqrt_lt' (by norm_num)).2
    linarith only [hh]

theorem z_bounds : 321137 / 10 ^ 6 < r.z ∧ r.z < 321138 / 10 ^ 6 := by
  constructor <;> linarith only [r.z_tight.1, r.z_tight.2]

theorem w_bounds : 108982 / 10 ^ 6 < r.w ∧ r.w < 108983 / 10 ^ 6 := by
  constructor <;> linarith only [r.w_tight.1, r.w_tight.2]

theorem y_bounds : -221728 / 10 ^ 6 < r.y ∧ r.y < -221727 / 10 ^ 6 := by
  constructor <;> linarith only [r.negY_tight.1, r.negY_tight.2]

private theorem g_eq : r.g = 7 / 10 - (2 / 5) * r.q := by
  unfold g
  rw [r.z_sq, r.w_sq]
  ring

private theorem W_tight : 18927035371 / 10 ^ 10 < r.W ∧ r.W < 18927035372 / 10 ^ 10 := by
  have hl := r.lo
  have hh := r.hi
  unfold rootLo at hl
  unfold rootHi at hh
  rw [W, r.g_eq]
  constructor
  · apply (lt_div_iff₀ r.z_pos).2
    linarith only [r.z_tight.2, hh]
  · apply (div_lt_iff₀ r.z_pos).2
    linarith only [r.z_tight.1, hl]

private theorem B_tight : 13706417667 / 10 ^ 10 < r.B ∧ r.B < 13706417668 / 10 ^ 10 := by
  have hl := r.lo
  have hh := r.hi
  unfold rootLo at hl
  unfold rootHi at hh
  have hB : r.B = ((28 - 16 * r.q) / 80) / (-r.y) := by
    rw [B, h, r.y_sq, div_neg, ← neg_div, ← neg_div]
    congr 2
    ring
  rw [hB]
  have hy := neg_pos.mpr r.y_neg
  constructor
  · apply (lt_div_iff₀ hy).2
    linarith only [r.negY_tight.2, hh]
  · apply (div_lt_iff₀ hy).2
    linarith only [r.negY_tight.1, hl]

theorem B_bounds : 1370641 / 10 ^ 6 < r.B ∧ r.B < 1370642 / 10 ^ 6 := by
  constructor <;> linarith only [r.B_tight.1, r.B_tight.2]

theorem W_bounds : 1892703 / 10 ^ 6 < r.W ∧ r.W < 1892704 / 10 ^ 6 := by
  constructor <;> linarith only [r.W_tight.1, r.W_tight.2]

theorem B_pos : 0 < r.B := (by norm_num : (0 : ℝ) < 1370641 / 10 ^ 6).trans r.B_bounds.1
theorem W_pos : 0 < r.W := (by norm_num : (0 : ℝ) < 1892703 / 10 ^ 6).trans r.W_bounds.1

private theorem mul_bounds {a b l u m v : ℝ}
    (ha : l < a ∧ a < u) (hb : m < b ∧ b < v) (hl : 0 ≤ l) (hm : 0 < m) :
    l * m < a * b ∧ a * b < u * v := by
  have hp := hm.trans hb.1
  exact ⟨mul_lt_mul ha.1 hb.1.le hm (hl.trans ha.1.le),
    mul_lt_mul ha.2 hb.2.le hp (hl.trans (ha.1.trans ha.2).le)⟩

theorem A_bounds : 1413155 / 10 ^ 6 < r.A ∧ r.A < 1413156 / 10 ^ 6 := by
  have hBz := mul_bounds r.B_tight r.z_tight (by norm_num) (by norm_num)
  have hWy := mul_bounds r.W_tight r.negY_tight (by norm_num) (by norm_num)
  have hzy := mul_bounds r.z_tight r.negY_tight (by norm_num) (by norm_num)
  unfold A
  constructor
  · apply (lt_div_iff₀ r.w_pos).2
    nlinarith only [hBz.1, hWy.2, hzy.1, r.w_tight.2]
  · apply (div_lt_iff₀ r.w_pos).2
    nlinarith only [hBz.2, hWy.1, hzy.2, r.w_tight.1]

theorem A_pos : 0 < r.A := (by norm_num : (0 : ℝ) < 1413155 / 10 ^ 6).trans r.A_bounds.1

theorem x_bounds : 184788 / 10 ^ 6 < r.x ∧ r.x < 184789 / 10 ^ 6 := by
  rw [x, k, r.w_sq]
  constructor
  · apply (lt_div_iff₀ r.A_pos).2
    linarith only [r.A_bounds.2, r.p_tight.1]
  · apply (div_lt_iff₀ r.A_pos).2
    linarith only [r.A_bounds.1, r.p_tight.2]

theorem x_pos : 0 < r.x := (by norm_num : (0 : ℝ) < 184788 / 10 ^ 6).trans r.x_bounds.1

theorem trace_sq : r.z ^ 2 + r.w ^ 2 + 2 * r.y ^ 2 = 16 / 75 := by
  rw [r.z_sq, r.w_sq, r.y_sq]
  ring

private theorem W_mul_z_raw : r.W * r.z = r.g := div_mul_cancel₀ _ r.z_pos.ne'
private theorem B_mul_y_raw : r.B * r.y = r.h := div_mul_cancel₀ _ r.y_neg.ne
private theorem A_mul_x_raw : r.A * r.x = r.k := mul_div_cancel₀ _ r.A_pos.ne'

theorem W_mul_z : r.W * r.z = (7 - 4 * r.q) / 10 := by
  rw [r.W_mul_z_raw, r.g_eq]
  ring

theorem B_mul_y : r.B * r.y = (4 * r.q - 7) / 20 := by
  rw [r.B_mul_y_raw, h, r.y_sq]
  ring

theorem A_mul_x : r.A * r.x = (5 + 4 * r.p) / 20 := by
  rw [r.A_mul_x_raw, k, r.w_sq]
  ring

theorem A_mul_w : r.A * r.w = r.B * r.z + r.W * r.y - (15 / 8) * r.z * r.y :=
  div_mul_cancel₀ _ r.w_pos.ne'

/-- The sextic implies the exact zero-pencil plane curve equation. -/
theorem curve_eq : curve r.p r.q = 0 := by
  have hId : (56 * r.q - 98) * pNum r.q ^ 2 +
      (56 * r.q ^ 2 - 462 * r.q + 147) * pNum r.q * pDen r.q +
      (-576 * r.q ^ 2 + 336 * r.q - 49) * pDen r.q ^ 2 =
      -14 * (4 * r.q - 7) * rootPolynomial r.q := by
    unfold pNum pDen rootPolynomial
    ring
  rw [r.zero, mul_zero, ← r.pDen_mul_p] at hId
  have hEq : pDen r.q ^ 2 * curve r.p r.q = 0 := by
    unfold curve
    linear_combination hId
  exact (mul_eq_zero.mp hEq).resolve_left (pow_ne_zero _ r.pDen_pos.ne')

theorem curveDp_pos : 0 < curveDp r.p r.q := by
  unfold curveDp
  nlinarith only [r.p_bounds.2, r.q_bounds.2, mul_nonneg r.p_pos.le r.q_pos.le,
    sq_nonneg r.q]

/-- The two partial derivatives obey the collision objective's stationarity equation. -/
theorem stationary : (4 * r.q - 7) * curveDq r.p r.q +
    2 * (4 * r.p + 4 * r.q + 3) * curveDp r.p r.q = 0 := by
  calc
    _ = 20 * curve r.p r.q + 2 * (pDen r.q * r.p - pNum r.q) := by
      unfold curve curveDp curveDq pDen pNum
      ring
    _ = 0 := by rw [r.curve_eq, r.pDen_mul_p, sub_self]; ring

private theorem residual_polynomial (u v : ℝ) :
    let s := 16 / 75 - u - 2 * v
    let g := 1 / 2 + (15 / 16) * (s + u)
    let h := (75 * v - 28) / 80
    let k := (4 + 15 * u) / 16
    let D := h * s + g * v - (15 / 8) * s * v
    D ^ 2 - D * h * u - g * k * u * v - (15 / 8) * D * u * v =
      -(16 / 140625) * curve (75 * u / 16) (75 * v / 16) := by
  dsimp only [curve]
  ring

private theorem zero_p23 : r.point.p23 1 = 0 := by
  let D := r.h * r.z ^ 2 + r.g * r.y ^ 2 - (15 / 8) * r.z ^ 2 * r.y ^ 2
  have hD : D = r.A * r.w * r.z * r.y := by
    dsimp only [D]
    rw [← r.B_mul_y_raw, ← r.W_mul_z_raw, r.A_mul_w]
    ring
  have hs : 16 / 75 - r.w ^ 2 - 2 * r.y ^ 2 = r.z ^ 2 := by linarith only [r.trace_sq]
  have hp : 75 * r.w ^ 2 / 16 = r.p := by rw [r.w_sq]; ring
  have hq : 75 * r.y ^ 2 / 16 = r.q := by rw [r.y_sq]; ring
  have hRes := residual_polynomial (r.w ^ 2) (r.y ^ 2)
  dsimp only at hRes
  rw [hs, hp, hq, r.curve_eq, mul_zero] at hRes
  change D ^ 2 - D * r.h * r.w ^ 2 - r.g * r.k * r.w ^ 2 * r.y ^ 2 -
    (15 / 8) * D * r.w ^ 2 * r.y ^ 2 = 0 at hRes
  rw [hD, ← r.B_mul_y_raw, ← r.W_mul_z_raw, ← r.A_mul_x_raw] at hRes
  have hEq : (r.A * r.w ^ 2 * r.z * r.y ^ 2) * r.point.p23 1 = 0 := by
    unfold point ReducedPoint.p23
    dsimp only
    linear_combination 2 * hRes
  exact (mul_eq_zero.mp hEq).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero r.A_pos.ne' (pow_ne_zero _ r.w_pos.ne'))
      r.z_pos.ne') (pow_ne_zero _ r.y_neg.ne))

/-- All six independent terminal entries vanish at both coincident endpoints. -/
theorem zero_entries :
    r.point.p1 1 = 0 ∧ r.point.p2 1 = 0 ∧ r.point.p3 1 = 0 ∧ r.point.p4 1 = 0 ∧
      r.point.p14 1 = 0 ∧ r.point.p23 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, r.zero_p23⟩
  · simp only [ReducedPoint.p1, point, mul_one, r.W_mul_z_raw, r.A_mul_x_raw, g, k]
    ring
  · simp only [ReducedPoint.p2, point, mul_one, mul_assoc, r.A_mul_x_raw, k]
    ring
  · simp only [ReducedPoint.p3, point, mul_one, r.W_mul_z_raw, r.B_mul_y_raw, g, h]
    linarith only [r.trace_sq]
  · simp only [ReducedPoint.p4, point, mul_one, mul_assoc, r.B_mul_y_raw, h]
    ring
  · simp only [ReducedPoint.p14, point, mul_one, r.A_mul_w]
    ring

/-- The reconstructed physical terminal pencil is the zero matrix. -/
theorem pencil_zero : pencil (storage r.point) (r.A / r.W) (r.B / r.W) r.W (4 / 3) = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₁₄, h₂₃⟩ := r.zero_entries
  have h := terminal_pencil_eq_blocks r.point r.W_pos.ne' 1
  rw [h₁, h₂, h₃, h₄, h₁₄, h₂₃, one_mul] at h
  rw [show r.point.W = r.W from rfl] at h
  change pencil (storage r.point) (r.point.A / r.W) (r.point.B / r.W) r.W (4 / 3) = 0
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pencil_zero_second :
    pencil (storage r.point) (r.A / r.W) (r.B / r.W) (r.point.ρ * r.W) (4 / 3) = 0 := by
  change pencil (storage r.point) (r.A / r.W) (r.B / r.W) (1 * r.W) (4 / 3) = 0
  simpa only [one_mul] using r.pencil_zero

theorem cost_eq : r.point.cost = 3 * (4 * r.q - 7) ^ 2 / (1 - r.p - 2 * r.q) := by
  have hW : r.W ^ 2 * r.z ^ 2 = ((7 - 4 * r.q) / 10) ^ 2 := by
    rw [← mul_pow, r.W_mul_z]
  rw [r.z_sq] at hW
  change 32 * r.W ^ 2 * 1 * (7 - 5 * 1) = _
  apply (eq_div_iff r.radicand_pos.ne').2
  linear_combination 300 * hW

theorem cost_bounds : 22926890750208923 / 10 ^ 14 < r.point.cost ∧
    r.point.cost < 22926890750208924 / 10 ^ 14 := by
  have hl : 7 - 4 * rootHi < 7 - 4 * r.q := by linarith only [r.hi]
  have hh : 7 - 4 * r.q < 7 - 4 * rootLo := by linarith only [r.lo]
  have hpos : 0 ≤ 7 - 4 * rootHi := by norm_num [rootHi]
  have h₂l := pow_lt_pow_left₀ hl hpos (by decide : (2 : ℕ) ≠ 0)
  have h₂h := pow_lt_pow_left₀ hh (hpos.trans hl.le) (by decide : (2 : ℕ) ≠ 0)
  have hqₗ := r.lo
  have hqₕ := r.hi
  norm_num [rootLo, rootHi] at h₂l h₂h hqₗ hqₕ
  rw [r.cost_eq, show (4 * r.q - 7) ^ 2 = (7 - 4 * r.q) ^ 2 by ring]
  constructor
  · apply (lt_div_iff₀ r.radicand_pos).2
    nlinarith only [h₂l, r.p_tight.1, hqₗ]
  · apply (div_lt_iff₀ r.radicand_pos).2
    nlinarith only [h₂h, r.p_tight.2, hqₕ]

private def shifted (s x z w y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![11 / 20, s * x, s * z, 0; s * x, 11 / 20, 0, s * w;
    s * z, 0, 11 / 20, s * y; 0, s * w, s * y, 11 / 20]

private theorem shifted_symm (s x z w y : ℝ) : (shifted s x z w y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem shifted_posDef (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (shifted s r.x r.z r.w r.y).PosDef := by
  apply RankOneKypWitness.posDef_of_entry_error (shifted_symm ..)
    (A := shifted s (185 / 1000) (321 / 1000) (109 / 1000) (-222 / 1000)) (ε := 1 / 1000)
  · rcases hs with rfl | rfl <;>
      apply RankOneKypWitness.posDef_of_positive_minors ((shifted_symm ..).sub (isSymm_one.smul _)) <;>
      norm_num [RankOneKypWitness.leadingMinor4, RankOneKypWitness.leadingMinor3,
        RankOneKypWitness.leadingMinor2, RankOneKypWitness.minor2, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, one_apply, Fin.ext_iff, shifted, cons_val_two, cons_val_three]
  · have hx : |(185 / 1000 : ℝ) - r.x| ≤ 1 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [r.x_bounds.1, r.x_bounds.2]
    have hz : |(321 / 1000 : ℝ) - r.z| ≤ 1 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [r.z_bounds.1, r.z_bounds.2]
    have hw : |(109 / 1000 : ℝ) - r.w| ≤ 1 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [r.w_bounds.1, r.w_bounds.2]
    have hy : |(-222 / 1000 : ℝ) - r.y| ≤ 1 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [r.y_bounds.1, r.y_bounds.2]
    have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have herr (u v : ℝ) (h : |u - v| ≤ 1 / 1000) : |s * u - s * v| ≤ 1 / 1000 := by
      rwa [← mul_sub, abs_mul, hsa, one_mul]
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact herr _ _ hx
      | exact herr _ _ hz
      | exact herr _ _ hw
      | exact herr _ _ hy
      | norm_num [shifted, cons_val_two, cons_val_three]

/-- Both strict physical storage margins hold with the stated rational endpoints. -/
theorem storage_bounds : (storage r.point - (13 / 20 : ℝ) • 1).PosDef ∧
    ((7 / 4 : ℝ) • 1 - storage r.point).PosDef := by
  have h₁ : storage r.point - (13 / 20 : ℝ) • 1 = shifted 1 r.x r.z r.w r.y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [storage, point, shifted, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply,
        Fin.ext_iff, cons_val_two, cons_val_three]
  have h₂ : (7 / 4 : ℝ) • 1 - storage r.point = shifted (-1) r.x r.z r.w r.y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [storage, point, shifted, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply,
        Fin.ext_iff, cons_val_two, cons_val_three]
  rw [h₁, h₂]
  exact ⟨r.shifted_posDef 1 (Or.inl rfl), r.shifted_posDef (-1) (Or.inr rfl)⟩

/-- The exact collision is feasible in the full physical terminal problem. -/
theorem terminal_feasible : RankOneKypRecoveryArcs.TerminalFeasible
    (storage r.point) (r.A / r.W) (r.B / r.W) r.W r.point.ρ := by
  refine ⟨r.W_pos, (le_rfl : (1 : ℝ) ≤ 1), (by norm_num : (1 : ℝ) < 7 / 5), ?_, ?_, ?_, ?_⟩
  · have h : storage r.point - (1 / 2 : ℝ) • 1 =
        (storage r.point - (13 / 20 : ℝ) • 1) + (3 / 20 : ℝ) • 1 := by module
    rw [h]
    exact r.storage_bounds.1.posSemidef.add (PosSemidef.one.smul (by norm_num))
  · have h : (2 : ℝ) • 1 - storage r.point =
        ((7 / 4 : ℝ) • 1 - storage r.point) + (1 / 4 : ℝ) • 1 := by module
    rw [h]
    exact r.storage_bounds.2.posSemidef.add (PosSemidef.one.smul (by norm_num))
  · rw [r.pencil_zero]
    exact PosSemidef.zero
  · rw [mul_comm, r.pencil_zero_second]
    exact PosSemidef.zero

end Root

end

end Mhd.RankOneKypCollisionBase
