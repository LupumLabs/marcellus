import Max.BackwardEuler.AttenuatedPolygonCertificate

/-! # Shared denominators for sparse rows on an integer grid

A stored vertex `p` represents `p / D` in physical coordinates. The image of
`p` under the damped transpose rotation has grid coordinates `P / L`. Cramer's
rule yields a single positive integer denominator for all entries of a row.
The bounds below apply to the raw weights, before any common-factor reduction.
-/

namespace Max.AttenuatedGridRow

set_option autoImplicit false

open AttenuatedPolygonCertificate (ExactRow InDisk Vertex damping transform)

abbrev Point := ℤ × ℤ

def physical (D : ℤ) (p : Point) : Vertex := ((p.1 : ℚ) / D, (p.2 : ℚ) / D)

def factor (b : ℕ) : ℤ := 5 * 2 ^ b

def transport (b : ℕ) (s : Point) : Point :=
  ((2 ^ b - 1) * (3 * s.1 + 4 * s.2), (2 ^ b - 1) * (-4 * s.1 + 3 * s.2))

theorem factor_pos (b : ℕ) : 0 < factor b := by unfold factor; positivity

theorem physical_transport {D : ℤ} (hD : 0 < D) (b : ℕ) (s : Point) :
    physical (factor b * D) (transport b s) = transform (damping b) (physical D s) := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply Prod.ext <;> simp only [physical, factor, transport, transform, damping] <;>
    push_cast <;> field_simp

/-- The two coordinate bounds inherited from the physical disk of radius `1 / 4`. -/
def InBox (D : ℤ) (p : Point) : Prop := 4 * |p.1| ≤ D ∧ 4 * |p.2| ≤ D

theorem inBox_of_diskCross {D : ℤ} {p : Point} (hD : 0 ≤ D)
    (hd : 16 * (p.1 ^ 2 + p.2 ^ 2) ≤ D ^ 2) : InBox D p := by
  have axis (z : ℤ) (h : (4 * z) ^ 2 ≤ D ^ 2) : 4 * |z| ≤ D := by
    simpa only [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 4)] using
      abs_le_of_sq_le_sq h hD
  exact ⟨axis _ (by nlinarith only [hd, sq_nonneg p.2]),
    axis _ (by nlinarith only [hd, sq_nonneg p.1])⟩

theorem inBox_of_inDisk {D : ℤ} {p : Point} (hD : 0 < D) (hd : InDisk (physical D p)) :
    InBox D p := by
  apply inBox_of_diskCross hD.le
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  change ((p.1 : ℚ) / D) ^ 2 + ((p.2 : ℚ) / D) ^ 2 ≤ (1 / 4 : ℚ) ^ 2 at hd
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (sq_pos_of_pos hDq)] at hd
  exact_mod_cast (show 16 * ((p.1 : ℚ) ^ 2 + (p.2 : ℚ) ^ 2) ≤ (D : ℚ) ^ 2 by
    linarith only [hd])

def delta (p a : Point) : Point := (p.1 - a.1, p.2 - a.2)

def residual (L : ℤ) (P a : Point) : Point := (P.1 - L * a.1, P.2 - L * a.2)

def det (u v : Point) : ℤ := u.1 * v.2 - u.2 * v.1

structure Weights where
  den : ℤ
  n0 : ℤ
  n1 : ℤ
  n2 : ℤ
  deriving DecidableEq, Repr

namespace Weights

def Feasible (w : Weights) : Prop := 0 ≤ w.n0 ∧ 0 ≤ w.n1 ∧ 0 ≤ w.n2

structure Bounded (w : Weights) : Prop where
  den_pos : 0 < w.den
  n0_bounds : 0 ≤ w.n0 ∧ w.n0 ≤ w.den
  n1_bounds : 0 ≤ w.n1 ∧ w.n1 ≤ w.den
  n2_bounds : 0 ≤ w.n2 ∧ w.n2 ≤ w.den

/-- Integer cross products for replay at the target `P / L` in grid units. -/
structure Affine (w : Weights) (L : ℤ) (P a b c : Point) : Prop where
  sum_eq : w.n0 + w.n1 + w.n2 = w.den
  x_eq : L * (w.n0 * a.1 + w.n1 * b.1 + w.n2 * c.1) = w.den * P.1
  y_eq : L * (w.n0 * a.2 + w.n1 * b.2 + w.n2 * c.2) = w.den * P.2

theorem bounded_of_sum {w : Weights} (hden : 0 < w.den) (h : w.Feasible)
    (hs : w.n0 + w.n1 + w.n2 = w.den) : w.Bounded := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  exact ⟨hden, ⟨h₀, by omega⟩, ⟨h₁, by omega⟩, ⟨h₂, by omega⟩⟩

end Weights

def triangle (L : ℤ) (P a b c : Point) : Weights :=
  let u := delta b a
  let v := delta c a
  let t := residual L P a
  let E := L * det u v
  let V := det t v
  let W := det u t
  ⟨E, E - V - W, V, W⟩

theorem triangle_affine (L : ℤ) (P a b c : Point) : (triangle L P a b c).Affine L P a b c := by
  constructor <;> dsimp [triangle, det, delta, residual] <;> ring

/-- In either coordinate an edge spans at most half the grid denominator. -/
theorem edge_bounds {D : ℤ} {a b : Point} (ha : InBox D a) (hb : InBox D b) :
    2 * |(delta b a).1| ≤ D ∧ 2 * |(delta b a).2| ≤ D := by
  have bound (i j : ℤ) (hi : 4 * |i| ≤ D) (hj : 4 * |j| ≤ D) : 2 * |j - i| ≤ D := by
    have h := abs_add_le j (-i)
    rw [abs_neg, ← sub_eq_add_neg] at h
    omega
  exact ⟨bound _ _ ha.1 hb.1, bound _ _ ha.2 hb.2⟩

theorem det_bound {D : ℤ} {a b c : Point}
    (ha : InBox D a) (hb : InBox D b) (hc : InBox D c) :
    2 * |det (delta b a) (delta c a)| ≤ D ^ 2 := by
  let u := delta b a
  let v := delta c a
  obtain ⟨hux, huy⟩ := edge_bounds ha hb
  obtain ⟨hvx, hvy⟩ := edge_bounds ha hc
  have hD : 0 ≤ D := (by positivity : 0 ≤ 4 * |a.1|).trans ha.1
  have product (x y : ℤ) (hx : 2 * |x| ≤ D) (hy : 2 * |y| ≤ D) : 4 * |x * y| ≤ D ^ 2 := by
    rw [abs_mul]
    nlinarith only [mul_le_mul hx hy (by positivity) hD]
  have h₁ := product u.1 v.2 hux hvy
  have h₂ := product u.2 v.1 huy hvx
  have h := abs_add_le (u.1 * v.2) (-(u.2 * v.1))
  rw [abs_neg, ← sub_eq_add_neg] at h
  change 2 * |u.1 * v.2 - u.2 * v.1| ≤ _
  omega

theorem triangle_bounds {D L : ℤ} {P a b c : Point} (hL : 0 < L)
    (ha : InBox D a) (hb : InBox D b) (hc : InBox D c)
    (ccw : 0 < det (delta b a) (delta c a)) (h : (triangle L P a b c).Feasible) :
    (triangle L P a b c).Bounded ∧ 2 * (triangle L P a b c).den ≤ L * D ^ 2 := by
  refine ⟨Weights.bounded_of_sum (mul_pos hL ccw) h (triangle_affine ..).sum_eq, ?_⟩
  have hdet := det_bound ha hb hc
  rw [abs_of_pos ccw] at hdet
  change 2 * (L * det (delta b a) (delta c a)) ≤ L * D ^ 2
  linarith only [mul_le_mul_of_nonneg_left hdet hL.le]

/-- Select x first, falling back to y for vertical segments. -/
def axis (u z : Point) : ℤ := if u.1 = 0 then z.2 else z.1

def segment (L : ℤ) (P a b : Point) : Weights :=
  let u := delta b a
  let k := axis u u
  let z := axis u (residual L P a)
  let E := L * |k|
  let V := if k < 0 then -z else z
  ⟨E, E - V, V, 0⟩

theorem axis_ne_zero {a b : Point} (hne : b ≠ a) :
    axis (delta b a) (delta b a) ≠ 0 := by
  simp only [axis, delta]
  split
  · rename_i hx
    intro hy
    exact hne (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  · assumption

private theorem axis_cross {u t : Point} (hc : det u t = 0) :
    axis u t * u.1 = axis u u * t.1 ∧ axis u t * u.2 = axis u u * t.2 := by
  unfold det at hc
  by_cases hx : u.1 = 0 <;> simp only [axis, hx, if_true, if_false]
  · constructor <;> linarith only [hc, hx ▸ hc]
  · constructor <;> linarith only [hc]

/-- Collinearity makes the fraction computed on the chosen axis exact on both axes. -/
theorem segment_affine {L : ℤ} {P a b : Point}
    (hc : det (delta b a) (residual L P a) = 0) (c : Point) :
    (segment L P a b).Affine L P a b c := by
  let u := delta b a
  let t := residual L P a
  let k := axis u u
  let z := axis u t
  have hxy := axis_cross hc
  change z * (b.1 - a.1) = k * (P.1 - L * a.1) ∧
    z * (b.2 - a.2) = k * (P.2 - L * a.2) at hxy
  change (Weights.mk (L * |k|) (L * |k| - (if k < 0 then -z else z))
    (if k < 0 then -z else z) 0).Affine L P a b c
  by_cases hk : k < 0
  · rw [if_pos hk, abs_of_neg hk]
    constructor
    · dsimp; ring
    · dsimp; linear_combination -L * hxy.1
    · dsimp; linear_combination -L * hxy.2
  · rw [if_neg hk, abs_of_nonneg (le_of_not_gt hk)]
    constructor
    · dsimp; ring
    · dsimp; linear_combination L * hxy.1
    · dsimp; linear_combination L * hxy.2

theorem segment_bounds {D L : ℤ} {P a b : Point} (hL : 0 < L)
    (ha : InBox D a) (hb : InBox D b) (hne : b ≠ a) (h : (segment L P a b).Feasible) :
    (segment L P a b).Bounded ∧ 2 * (segment L P a b).den ≤ L * D := by
  let u := delta b a
  have hden := mul_pos hL (abs_pos.mpr (axis_ne_zero hne))
  refine ⟨Weights.bounded_of_sum hden h (by simp [segment]), ?_⟩
  have haxis : 2 * |axis u u| ≤ D := by
    obtain ⟨hx, hy⟩ := edge_bounds ha hb
    by_cases e : u.1 = 0 <;> simp only [axis, e, if_true, if_false] <;> assumption
  change 2 * (L * |axis u u|) ≤ _
  linarith only [mul_le_mul_of_nonneg_left haxis hL.le]

def point : Weights := ⟨1, 1, 0, 0⟩

theorem point_bounds : point.Bounded := by constructor <;> decide

theorem point_affine {L : ℤ} {P a : Point} (hx : P.1 = L * a.1) (hy : P.2 = L * a.2)
    (b c : Point) : point.Affine L P a b c := by
  constructor <;> simp [point, hx, hy]

namespace Weights

/-- The numerator and denominator fields are measured separately, before reduction. -/
structure Fits (w : Weights) (bits : ℕ) : Prop where
  den_size : w.den.natAbs.size ≤ bits
  n0_size : w.n0.natAbs.size ≤ bits
  n1_size : w.n1.natAbs.size ≤ bits
  n2_size : w.n2.natAbs.size ≤ bits

theorem Bounded.fits {w : Weights} {cap : ℤ} (hw : w.Bounded) (hcap : w.den ≤ cap) :
    w.Fits cap.toNat.size := by
  have fit {x : ℤ} (hx : 0 ≤ x ∧ x ≤ w.den) : x.natAbs.size ≤ cap.toNat.size := by
    apply Nat.size_le_size
    have le : (x.natAbs : ℤ) ≤ (cap.toNat : ℤ) := by
      rw [Int.natAbs_of_nonneg hx.1, Int.toNat_of_nonneg (hw.den_pos.le.trans hcap)]
      exact hx.2.trans hcap
    exact_mod_cast le
  exact ⟨fit ⟨hw.den_pos.le, le_rfl⟩, fit hw.n0_bounds, fit hw.n1_bounds, fit hw.n2_bounds⟩

/-- A denominator and all numerator fields fit the same geometric cap, including
when the cap is odd. -/
theorem Bounded.fits_of_twice_le {w : Weights} {twiceCap : ℤ} (hw : w.Bounded)
    (hcap : 2 * w.den ≤ twiceCap) : w.Fits (twiceCap / 2).toNat.size :=
  hw.fits (by omega)

end Weights

structure OutputBound (b : ℕ) (D : ℤ) (w : Weights) : Prop extends w.Bounded where
  den_twice_le : 2 * w.den ≤ factor b * D ^ 2

theorem OutputBound.fits {b : ℕ} {D : ℤ} {w : Weights} (h : OutputBound b D w) :
    w.Fits ((factor b * D ^ 2) / 2).toNat.size := h.toBounded.fits_of_twice_le h.den_twice_le

/-- An explicit precision-and-grid budget for all four wire fields. -/
theorem OutputBound.fits_bits {b : ℕ} {D : ℤ} {w : Weights} (h : OutputBound b D w) :
    w.Fits (b + 2 * D.natAbs.size + 2) := by
  let m := D.natAbs.size
  have hd : |D| < (2 : ℤ) ^ m := by
    have hz : (D.natAbs : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast Nat.size_le.mp (le_refl m)
    simpa only [Int.natCast_natAbs] using hz
  have hs := pow_le_pow_left₀ (abs_nonneg D) hd.le 2
  rw [sq_abs] at hs
  have hscaled := h.den_twice_le.trans (mul_le_mul_of_nonneg_left hs (factor_pos b).le)
  have budget : (2 : ℤ) ^ (b + 2 * m + 2) = 4 * 2 ^ b * (2 ^ m) ^ 2 := by
    rw [pow_add, pow_add, Nat.mul_comm 2 m, pow_mul]
    ring
  have le : w.den < (2 : ℤ) ^ (b + 2 * m + 2) := by
    rw [budget]
    unfold factor at hscaled
    nlinarith only [hscaled, (by positivity : 0 < (2 : ℤ) ^ b * (2 ^ m) ^ 2)]
  have fit {x : ℤ} (hx : 0 ≤ x ∧ x ≤ w.den) : x.natAbs.size ≤ b + 2 * m + 2 := by
    apply Nat.size_le.mpr
    exact_mod_cast (show (x.natAbs : ℤ) < (2 : ℤ) ^ (b + 2 * m + 2) by
      rw [Int.natAbs_of_nonneg hx.1]
      exact hx.2.trans_lt le)
  exact ⟨fit ⟨h.den_pos.le, le_rfl⟩, fit h.n0_bounds, fit h.n1_bounds, fit h.n2_bounds⟩

theorem triangle_outputBound {b : ℕ} {D : ℤ} {P a p c : Point}
    (ha : InBox D a) (hp : InBox D p) (hc : InBox D c)
    (ccw : 0 < det (delta p a) (delta c a)) (h : (triangle (factor b) P a p c).Feasible) :
    OutputBound b D (triangle (factor b) P a p c) :=
  let ⟨fields, bound⟩ := triangle_bounds (factor_pos b) ha hp hc ccw h
  ⟨fields, bound⟩

theorem segment_outputBound {b : ℕ} {D : ℤ} {P a p : Point} (hD : 0 < D)
    (ha : InBox D a) (hp : InBox D p) (hne : p ≠ a) (h : (segment (factor b) P a p).Feasible) :
    OutputBound b D (segment (factor b) P a p) := by
  obtain ⟨fields, bound⟩ := segment_bounds (factor_pos b) ha hp hne h
  have hsq : D ≤ D ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_right hD.le (Int.add_one_le_iff.mpr hD)
  exact ⟨fields, bound.trans (mul_le_mul_of_nonneg_left hsq (factor_pos b).le)⟩

theorem point_outputBound (b : ℕ) {D : ℤ} (hD : 0 < D) : OutputBound b D point := by
  have hd : 1 ≤ D ^ 2 := one_le_pow₀ (Int.add_one_le_iff.mpr hD)
  have hpow : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by decide)
  have hfactor : 2 ≤ factor b := by unfold factor; omega
  exact ⟨point_bounds, hfactor.trans (le_mul_of_one_le_right (factor_pos b).le hd)⟩

end Max.AttenuatedGridRow

/-- info: 'Max.AttenuatedGridRow.triangle_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.triangle_bounds

/-- info: 'Max.AttenuatedGridRow.segment_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.segment_affine

/-- info: 'Max.AttenuatedGridRow.OutputBound.fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.OutputBound.fits

/-- info: 'Max.AttenuatedGridRow.OutputBound.fits_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.OutputBound.fits_bits
