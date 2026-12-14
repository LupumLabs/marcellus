import Navier.Analysis.ShearColumnPhaseBoundRestBox

/-!
# Endpoint checks for the negative and middle amplitudes

First interpolate in the centered amplitude x. At either endpoint
complete a square in c and interpolate the resulting quadratic in
u = d². The four remaining checks are quadratics in |y|.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set

set_option autoImplicit false
noncomputable section

namespace Endpoints

variable {l h f : Term → ℝ} {x y c d u r : ℝ}

def base (l h : Term → ℝ) (x u : ℝ) :=
  h .unit + l .a*x + h .aa*x^2 +
    (h .dd + l .add*x + h .aadd*x^2)*u + h .dddd*u^2

def linearCoeff (l h : Term → ℝ) (x u : ℝ) :=
  h .b + l .ab*x + (h .bdd + l .abdd*x)*u

def sine (h : Term → ℝ) (u : ℝ) := -(h .bb + h .bbdd*u)

def cosine (h : Term → ℝ) := -(h .cc + h .ccdd*6.72)

def drift (l h : Term → ℝ) (x : ℝ) :=
  max (-(l .cd + h .acd*x + l .cddd*6.72)) (h .cd + l .acd*x)

def cross (l h : Term → ℝ) := max (-l .bcd) (h .bcd)

/-- The first square eliminates c. Keep the signed linear term in y
until the drift is fixed at an endpoint. -/
def reduced (l h f : Term → ℝ) (x y u : ℝ) :=
  4*cosine h * (base f f x u + linearCoeff f f x u*y - sine f u*y^2) +
    (drift l h x + cross l h*|y|)^2*u

def Check (l h : Term → ℝ) (x u r : ℝ) : Prop :=
  let p := 4*cosine h*sine h u - (cross l h)^2*u
  let m := max (-linearCoeff h l x u) (linearCoeff l h x u)
  let q := 4*cosine h*m + 2*drift l h x*cross l h*u
  let k := 4*cosine h*(r-base l h x u) - (drift l h x)^2*u
  0 < p ∧ q^2 ≤ 4*p*k

structure Signs (l h : Term → ℝ) : Prop where
  aa : 0 ≤ l .aa
  aadd : 0 ≤ l .aadd
  dddd : 0 ≤ l .dddd
  ccdd : 0 ≤ h .ccdd
  cddd : h .cddd ≤ 0
  positive : 0 < cosine h

private theorem square {p m k : ℝ} (hp : 0 < p) (test : m^2 ≤ 4*p*k) (v : ℝ) :
    m*v - p*v^2 ≤ k := by
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [test, sq_nonneg (2*p*v-m)]

private theorem linear_bound (box : ∀ k, f k ∈ Icc (l k) (h k)) (hx : x ≤ 0) (hu : 0 ≤ u) :
    |linearCoeff f f x u| ≤ max (-linearCoeff h l x u) (linearCoeff l h x u) := by
  have lo : linearCoeff h l x u ≤ linearCoeff f f x u := by
    unfold linearCoeff
    exact add_le_add (add_le_add (box .b).1 (mul_le_mul_of_nonpos_right (box .ab).2 hx))
      (mul_le_mul_of_nonneg_right
        (add_le_add (box .bdd).1 (mul_le_mul_of_nonpos_right (box .abdd).2 hx)) hu)
  have hi : linearCoeff f f x u ≤ linearCoeff l h x u := by
    unfold linearCoeff
    exact add_le_add (add_le_add (box .b).2 (mul_le_mul_of_nonpos_right (box .ab).1 hx))
      (mul_le_mul_of_nonneg_right
        (add_le_add (box .bdd).2 (mul_le_mul_of_nonpos_right (box .abdd).1 hx)) hu)
  exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans lo, hi.trans (le_max_right _ _)⟩

private theorem corner (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h)
    (hx : x ≤ 0) (hu : 0 ≤ u) (test : Check l h x u r) (y : ℝ) :
    reduced l h f x y u ≤ 4*cosine h*r := by
  have hbase : base f f x u ≤ base l h x u := by
    unfold base
    exact add_le_add (add_le_add (add_le_add
      (add_le_add (box .unit).2 (mul_le_mul_of_nonpos_right (box .a).1 hx))
      (mul_le_mul_of_nonneg_right (box .aa).2 (sq_nonneg x)))
      (mul_le_mul_of_nonneg_right (add_le_add
        (add_le_add (box .dd).2 (mul_le_mul_of_nonpos_right (box .add).1 hx))
        (mul_le_mul_of_nonneg_right (box .aadd).2 (sq_nonneg x))) hu))
      (mul_le_mul_of_nonneg_right (box .dddd).2 (sq_nonneg u))
  have hsine : sine h u ≤ sine f u :=
    neg_le_neg (add_le_add (box .bb).2 (mul_le_mul_of_nonneg_right (box .bbdd).2 hu))
  have hslope := (le_abs_self (linearCoeff f f x u*y)).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (linear_bound box hx hu) (abs_nonneg _)))
  have bound := mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add hbase hslope) (mul_le_mul_of_nonneg_right hsine (sq_nonneg y)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) sg.positive.le)
  have cert := square test.1 test.2 |y|
  rw [sq_abs] at cert
  unfold reduced
  rw [add_sq, mul_pow, sq_abs]
  linarith only [bound, cert]

private theorem reduced_bound (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h)
    (hx : x ≤ 0) {v : ℝ} (hv : 0 < v) (hu : u ∈ Icc (0:ℝ) v)
    (zero : Check l h x 0 r) (top : Check l h x v r) (y : ℝ) :
    reduced l h f x y u ≤ 4*cosine h*r := by
  have left := mul_le_mul_of_nonneg_right (corner box sg hx le_rfl zero y) (sub_nonneg.mpr hu.2)
  have right := mul_le_mul_of_nonneg_right (corner box sg hx hv.le top y) hu.1
  have sq := mul_nonneg (mul_nonneg sg.positive.le (sg.dddd.trans (box .dddd).1))
    (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  unfold reduced base linearCoeff sine at left right ⊢
  apply (mul_le_mul_iff_right₀ hv).mp
  linarith only [left, right, mul_nonneg hv.le sq]

private theorem mixed_bound (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h)
    (hx : x ≤ 0) (hd : d^2 ≤ 6.72) (y : ℝ) :
    |f .cd + f .acd*x + f .cddd*d^2 + f .bcd*y| ≤ drift l h x + cross l h*|y| := by
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have lo := add_le_add (add_le_add (box .cd).1 (mul_le_mul_of_nonpos_right (box .acd).2 hx))
      ((mul_le_mul_of_nonpos_left hd
        ((box .cddd).1.trans ((box .cddd).2.trans sg.cddd))).trans
        (mul_le_mul_of_nonneg_right (box .cddd).1 (sq_nonneg d)))
    have hi := add_le_add (box .cd).2 (mul_le_mul_of_nonpos_right (box .acd).1 hx)
    have neg := mul_nonpos_of_nonpos_of_nonneg ((box .cddd).2.trans sg.cddd) (sq_nonneg d)
    exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans lo,
      (add_le_of_nonpos_right neg).trans (hi.trans (le_max_right _ _))⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨(neg_le.mpr (le_max_left _ _)).trans (box .bcd).1,
        (box .bcd).2.trans (le_max_right _ _)⟩) (abs_nonneg _)

private theorem edge (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h)
    (hx : x ≤ 0) {v : ℝ} (hv : 0 < v) (hvle : v ≤ 6.72) (hd : d^2 ≤ v)
    (zero : Check l h x 0 r) (top : Check l h x v r)
    (y c : ℝ) : eval f x y c d ≤ r := by
  have cap := reduced_bound box sg hx hv ⟨sq_nonneg d,hd⟩ zero top y
  let z := f .cd + f .acd*x + f .cddd*d^2 + f .bcd*y
  have hdmax := hd.trans hvle
  have hz := mixed_bound box sg hx hdmax y
  have zz : z^2 ≤ (drift l h x + cross l h*|y|)^2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have sq := sq_nonneg (2*cosine h*c-z*d)
  have neg : f .cc + f .ccdd*d^2 ≤ -cosine h := by
    rw [cosine, neg_neg]
    exact add_le_add (box .cc).2 (mul_le_mul (box .ccdd).2 hdmax (sq_nonneg d) sg.ccdd)
  have cost := mul_le_mul_of_nonneg_right neg (mul_nonneg sg.positive.le (sq_nonneg c))
  have price := mul_le_mul_of_nonneg_right zz (sq_nonneg d)
  apply (mul_le_mul_iff_right₀ sg.positive).mp
  rw [eval_eq]
  unfold reduced base linearCoeff sine at cap
  unfold z at sq price
  linarith only [cap, cost, sq, price]

theorem bound_to (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h) {a b : ℝ}
    (hx : x ∈ Icc a b) (hab : a < b) (hb : b ≤ 0) {v : ℝ}
    (hv : 0 < v) (hvle : v ≤ 6.72) (hd : d^2 ≤ v)
    (az : Check l h a 0 r) (atop : Check l h a v r)
    (bz : Check l h b 0 r) (btop : Check l h b v r)
    (y c : ℝ) : eval f x y c d ≤ r := by
  have left := mul_le_mul_of_nonneg_right (edge box sg (hab.le.trans hb) hv hvle hd az atop y c)
    (sub_nonneg.mpr hx.2)
  have right := mul_le_mul_of_nonneg_right (edge box sg hb hv hvle hd bz btop y c)
    (sub_nonneg.mpr hx.1)
  have coeff := add_nonneg (sg.aa.trans (box .aa).1)
    (mul_nonneg (sg.aadd.trans (box .aadd).1) (sq_nonneg d))
  have sq := mul_nonneg (mul_nonneg coeff (sub_nonneg.mpr hab.le))
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
  simp only [eval_eq] at left right ⊢
  linarith only [left, right, sq]

theorem bound (box : ∀ k, f k ∈ Icc (l k) (h k)) (sg : Signs l h) {a b : ℝ}
    (hx : x ∈ Icc a b) (hab : a < b) (hb : b ≤ 0) (hd : d^2 ≤ 6.72)
    (az : Check l h a 0 r) (atop : Check l h a 6.72 r)
    (bz : Check l h b 0 r) (btop : Check l h b 6.72 r)
    (y c : ℝ) : eval f x y c d ≤ r :=
  bound_to box sg hx hab hb (by norm_num) le_rfl hd az atop bz btop y c

end Endpoints

open Endpoints

theorem left_rectangle {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (leftLower k) (leftUpper k))
    (ha : a ∈ Icc (-2:ℝ) (-0.8)) (hd : d^2 ≤ 6.72) :
    eval f (a-1.72) (b+0.53) c d ≤ 0.449 := by
  have sg : Signs leftLower leftUpper := by
    constructor <;> norm_num [cosine, leftLower, leftUpper]
  have hx : a-1.72 ∈ Icc (-3.72:ℝ) (-2.52) := by
    constructor <;> linarith only [ha.1, ha.2]
  refine Endpoints.bound h sg hx (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ _ _
  all_goals
    norm_num [Check, base, linearCoeff, sine, cosine, drift, cross, leftLower, leftUpper, max_def]

theorem dominate_left {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (leftLower k) (leftUpper k))
    (ha : a ∈ Icc (-2:ℝ) (-0.8)) (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 0.449 := by
  apply left_rectangle h ha
  linarith only [budget, sq_nonneg b, sq_nonneg c, sq_nonneg (a+0.8), ha.2]

theorem mid_rectangle {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (midLower k) (midUpper k))
    (ha : a ∈ Icc (0.8:ℝ) (1.4224)) (hd : d^2 ≤ 6.72) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.626 := by
  have sg : Signs midLower midUpper := by
    constructor <;> norm_num [cosine, midLower, midUpper]
  have hx : a-1.72 ∈ Icc (-0.92:ℝ) (-0.2976) := by
    constructor <;> linarith only [ha.1, ha.2]
  refine Endpoints.bound h sg hx (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ _ _
  all_goals
    norm_num [Check, base, linearCoeff, sine, cosine, drift, cross, midLower, midUpper, max_def]

theorem dominate_mid {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (midLower k) (midUpper k))
    (ha : a ∈ Icc (0.8:ℝ) (1.4224)) (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.626 := by
  apply mid_rectangle h ha
  linarith only [budget, sq_nonneg b, sq_nonneg c, sq_nonneg (a-0.8), ha.1]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_left

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_mid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_mid
