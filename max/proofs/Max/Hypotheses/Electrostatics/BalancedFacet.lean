import Max.Hypotheses.Electrostatics.Ellipsoid
import Max.Hypotheses.Electrostatics.BalancedSection

/-! # Strict facet clearance in the triangular frame -/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

structure Plane where
  d : ℚ
  x : ℚ
  y : ℚ
  z : ℚ

def planes : Fin 4 → Plane :=
  ![⟨0, 1, 0, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨1, 0, -1, -1⟩]

def Plane.offset (l : Plane) (f : Form) : ℚ := l.d + l.x * f.a + l.y * f.b + l.z * f.c

/-- The inverse transpose changes the normal, not the center. -/
def Plane.radiusSq (l : Plane) (f : Form) : ℚ :=
  l.x ^ 2 / f.x + (l.y - f.u * l.x) ^ 2 / f.y +
    (l.z - f.w * l.y + (f.u * f.w - f.v) * l.x) ^ 2 / f.z

def Plane.clears (l : Plane) (f : Form) (upper : ℚ) : Bool :=
  decide (0 < l.offset f ∧ upper * l.radiusSq f < l.offset f ^ 2)

def Form.contained (f : Form) (upper : ℚ) : Bool :=
  f.positive && decide (0 < upper) && (List.finRange 4).all fun i => (planes i).clears f upper

private theorem young {x : ℝ} (hx : 0 < x) (a t d s : ℝ) :
    0 ≤ d ^ 2 * (x * t ^ 2) + 2 * d * s * (a * t) + s ^ 2 * (a ^ 2 / x) := by
  apply nonneg_of_mul_nonneg_right _ hx
  field_simp
  nlinarith only [sq_nonneg (d * x * t + s * a)]

private theorem support {x y z d s a b c u v w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d) (hs : 0 < s)
    (gap : s * (a ^ 2 / x + b ^ 2 / y + c ^ 2 / z) < d ^ 2)
    (level : x * u ^ 2 + y * v ^ 2 + z * w ^ 2 ≤ s) :
    0 < d + a * u + b * v + c * w := by
  by_contra! bad
  linarith only [young hx a u d s, young hy b v d s, young hz c w d s,
    mul_lt_mul_of_pos_left gap hs, mul_le_mul_of_nonneg_left level (sq_nonneg d),
    mul_le_mul_of_nonneg_left bad (show 0 ≤ 2 * d * s by positivity)]

variable {f : Form} {upper : ℚ} {p : (ℝ × ℝ) × ℝ}

theorem Plane.strict {l : Plane} (pos : f.positive) (hs : 0 < upper)
    (gap : l.clears f upper) (level : f.Q p ≤ upper) :
    0 < (l.d : ℝ) + l.x * p.1.1 + l.y * p.1.2 + l.z * p.2 := by
  simp only [Form.positive, decide_eq_true_eq] at pos
  simp only [clears, decide_eq_true_eq] at gap
  have h := support (x := f.x) (y := f.y) (z := f.z) (d := l.offset f) (s := upper)
    (a := l.x) (b := ↑(l.y - f.u * l.x)) (c := ↑(l.z - f.w * l.y + (f.u * f.w - f.v) * l.x))
    (by exact_mod_cast pos.1) (by exact_mod_cast pos.2.1) (by exact_mod_cast pos.2.2)
    (by exact_mod_cast gap.1) (by exact_mod_cast hs) (by exact_mod_cast gap.2) level
  unfold offset at h
  push_cast at h
  linarith only [h]

theorem Form.inside (h : f.contained upper) (level : f.Q p ≤ upper) :
    |p.1.1| < p.2 ∧ |p.1.2| < 1 - p.2 := by
  simp only [contained, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  have hp (i : Fin 4) := Plane.strict h.1.1 h.1.2 (h.2 i) level
  have ha := hp 0
  have hb := hp 1
  have hc := hp 2
  have hd := hp 3
  simp [planes] at ha hb hc hd
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

theorem Form.project (h : f.contained upper) (level : f.Q p ≤ upper) : p.1 ∈ diamond := by
  obtain ⟨ha, hb⟩ := inside h level
  change |p.1.1| + |p.1.2| < 1
  linarith

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
