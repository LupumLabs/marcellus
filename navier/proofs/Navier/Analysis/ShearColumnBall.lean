import Navier.Analysis.ShearColumnTicks
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sound interval operations for the two-roll certificate

The two natural quotients in the signed product center round down.
Their errors subtract, so together they cost at most one tick.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball

set_option autoImplicit false
noncomputable section

def center (x : Ball) : ℝ := ((x.pos : ℝ) - x.neg) / scale

def Holds (x : Ball) (v : ℝ) := |(scale : ℝ)*v - ((x.pos : ℝ) - x.neg)| ≤ (x.rad : ℝ)

def upper (x : Ball) : ℝ := ((x.pos : ℝ) + x.rad - x.neg) / scale

variable {x y : Ball} {a b : ℝ}

private theorem positive : (0 : ℝ) < scale := by norm_num [scale]

theorem Holds.le (hx : x.Holds a) : a ≤ x.upper := by
  rw [upper, le_div_iff₀ positive]
  linarith only [(abs_le.mp hx).2]

theorem holds_upper (x : Ball) : x.Holds x.upper := by
  rw [Holds, upper, mul_div_cancel₀ _ positive.ne', abs_le]
  constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) x.rad]

theorem holds_center (x : Ball) : x.Holds x.center := by
  rw [Holds, center, mul_div_cancel₀ _ positive.ne', sub_self, abs_zero]
  exact Nat.cast_nonneg _

theorem holds_whole (n : ℕ) : (whole n).Holds (n : ℝ) := by
  simp [Holds, whole, point, mul_comm]

theorem holds_half : half.Holds (1/2) := by
  norm_num [Holds, half, point, scale]

theorem Holds.add (hx : x.Holds a) (hy : y.Holds b) : (x+y).Holds (a+b) := by
  change |(scale : ℝ)*(a+b) - (↑(x.pos + y.pos) - ↑(x.neg + y.neg))| ≤ ↑(x.rad + y.rad)
  push_cast
  rw [show (scale : ℝ)*(a+b) - ((x.pos + y.pos : ℝ) - (x.neg + y.neg : ℝ)) =
    (scale*a - (x.pos - x.neg : ℝ)) + (scale*b - (y.pos - y.neg : ℝ)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Holds.sub (hx : x.Holds a) (hy : y.Holds b) : (x-y).Holds (a-b) := by
  change |(scale : ℝ)*(a-b) - (↑(x.pos + y.neg) - ↑(x.neg + y.pos))| ≤ ↑(x.rad + y.rad)
  push_cast
  rw [show (scale : ℝ)*(a-b) - ((x.pos + y.neg : ℝ) - (x.neg + y.pos : ℝ)) =
    (scale*a - (x.pos - x.neg : ℝ)) - (scale*b - (y.pos - y.neg : ℝ)) by ring]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem mag_cast (x : Ball) : (x.mag : ℝ) = |(x.pos : ℝ) - x.neg| := by
  rw [mag, Nat.cast_add]
  rcases le_total x.neg x.pos with h|h
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem round_down (m d : ℕ) (hd : 0 < d) :
    ((m / d : ℕ) : ℝ) ≤ (m : ℝ)/d ∧ (m : ℝ)/d ≤ ((m / d : ℕ) : ℝ) + 1 := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ pos, div_le_iff₀ pos, mul_comm (_ + 1)]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self m d, by exact_mod_cast (Nat.lt_mul_div_succ m hd).le⟩

private theorem round_center (p q : ℕ) :
    |((p : ℝ) - q)/scale - (↑(p / scale : ℕ) - ↑(q / scale : ℕ))| ≤ 1 := by
  obtain ⟨pl,pu⟩ := round_down p scale (by decide)
  obtain ⟨ql,qu⟩ := round_down q scale (by decide)
  rw [sub_div, abs_le]
  constructor <;> linarith only [pl,pu,ql,qu]

private theorem product_error {u v p q r s : ℝ} (hx : |u-p| ≤ r) (hy : |v-q| ≤ s) :
    |u*v - p*q| ≤ |p| * s + |q| * r + r*s := by
  rw [show u*v - p*q = p*(v-q) + q*(u-p) + (u-p)*(v-q) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  refine add_le_add ((abs_add_le _ _).trans ?_)
    (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

theorem Holds.mul (hx : x.Holds a) (hy : y.Holds b) : (x*y).Holds (a*b) := by
  let p := x.pos*y.pos + x.neg*y.neg
  let q := x.pos*y.neg + x.neg*y.pos
  let r := x.mag*y.rad + y.mag*x.rad + x.rad*y.rad
  have product : |(scale : ℝ)*a * (scale*b) - ((p : ℝ) - q)| ≤ r := by
    unfold p q r
    push_cast
    rw [mag_cast, mag_cast]
    convert product_error hx hy using 2
    congr 1
    ring
  have bound : |(scale : ℝ)*(a*b) - ((p : ℝ)-q)/scale| ≤ (r : ℝ)/scale := by
    have he : (scale : ℝ)*(a*b) = (scale*a * (scale*b))/scale := by
      rw [eq_div_iff positive.ne']
      ring
    rw [he, ← sub_div, abs_div, abs_of_pos positive]
    exact div_le_div_of_nonneg_right product positive.le
  change |(scale : ℝ)*(a*b) - (↑(p / scale : ℕ) - ↑(q / scale : ℕ))| ≤ ↑(r / scale + 2 : ℕ)
  refine (abs_sub_le _ (((p : ℝ)-q)/scale) _).trans ?_
  apply (add_le_add bound (round_center p q)).trans
  rw [Nat.cast_add (r / scale) 2, Nat.cast_ofNat]
  linarith only [(round_down r scale (by decide)).2]

private theorem midpoint {v : ℝ} (hv : v ∈ Set.uIcc a b) :
    |scale*v - scale*((a+b)*(1/2))| ≤ |scale*(a-b)| / 2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (le_refl |(scale : ℝ)*(a-b)|)
  rcases Set.mem_uIcc.mp hv with ⟨h,k⟩|⟨h,k⟩ <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [lo, hi, mul_le_mul_of_nonneg_left h positive.le,
      mul_le_mul_of_nonneg_left k positive.le]

theorem Holds.span (hx : x.Holds a) (hy : y.Holds b) {v : ℝ} (hv : v ∈ Set.uIcc a b) :
    (x.span y).Holds v := by
  have diff : |scale*(a-b)| ≤ ((x-y).mag : ℝ) + (x.rad + y.rad : ℝ) := by
    rw [mag_cast, add_comm]
    have h := hx.sub hy
    unfold Holds at h
    rw [show (x-y).rad = x.rad + y.rad by rfl, Nat.cast_add] at h
    have tri := abs_sub_le ((scale : ℝ)*(a-b)) ((x-y).pos - (x-y).neg : ℝ) 0
    rw [sub_zero, sub_zero] at tri
    exact tri.trans (add_le_add_left h _)
  have mid := (hx.add hy).mul holds_half
  let c := (x+y)*half
  change |scale*v - (c.pos - c.neg : ℝ)| ≤
    ↑(c.rad + x.rad + y.rad + (x-y).mag / 2 + 1 : ℕ)
  refine (abs_sub_le _ ((scale : ℝ)*((a+b)*(1/2))) _).trans ?_
  apply (add_le_add (midpoint hv) mid).trans
  have mag := (round_down (x-y).mag 2 (by decide)).2
  rw [Nat.cast_ofNat] at mag
  push_cast
  linarith only [mag, diff, Nat.cast_nonneg (α := ℝ) x.rad, Nat.cast_nonneg (α := ℝ) y.rad]

theorem holds_total (f : ℕ → Ball) (g : ℕ → ℝ) (n : ℕ) (h : ∀ i, (f i).Holds (g i)) :
    (total f n).Holds (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp [total, Holds, point]
  | succ n ih =>
    rw [total, Finset.sum_range_succ]
    exact ih.add (h n)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.Holds.mul' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.Holds.mul

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.Holds.span' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.Holds.span

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.holds_total' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.Ball.holds_total
