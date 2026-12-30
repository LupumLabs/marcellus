import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed denominator enclosures for real arithmetic

Endpoints are signed integer multiples of 2⁻³⁰. Multiplication and reciprocal
round outwards by integer division. Square root uses the natural floor square
root. Inversion requires a strictly positive lower endpoint, and square root
requires a nonnegative lower endpoint. The soundness lemmas expose each such
side condition.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxRange

set_option autoImplicit false

/-- Common denominator. -/
def scale : ℤ := 1073741824

theorem scale_pos : 0 < scale := by decide

theorem scale_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos

/-- A pair of integer endpoints before rescaling. Reversed endpoints cover nothing. -/
structure Band where
  lo : ℤ
  hi : ℤ
  deriving Repr

/-- The real argument lies between the rescaled endpoints. -/
def Covers (A : Band) (x : ℝ) : Prop := A.lo ≤ x * scale ∧ x * scale ≤ A.hi

def exactInt (c : ℤ) : Band := ⟨c * scale, c * scale⟩

instance : Add Band := ⟨fun A B => ⟨A.lo + B.lo, A.hi + B.hi⟩⟩
instance : Neg Band := ⟨fun A => ⟨-A.hi, -A.lo⟩⟩
instance : Sub Band := ⟨fun A B => A + -B⟩

def product (A B : Band) : Band :=
  let a := A.lo * B.lo
  let b := A.lo * B.hi
  let c := A.hi * B.lo
  let d := A.hi * B.hi
  ⟨min (min a b) (min c d) / scale, max (max a b) (max c d) / scale + 1⟩

instance : Mul Band := ⟨product⟩

def recip (A : Band) : Band :=
  ⟨scale * scale / A.hi, scale * scale / A.lo + 1⟩

def root (A : Band) : Band :=
  ⟨(A.lo * scale).toNat.sqrt, (A.hi * scale).toNat.sqrt + (1 : ℤ)⟩

variable {A B : Band} {x y : ℝ}

theorem exact_cover (c : ℤ) : Covers (exactInt c) (c : ℝ) := by
  simp [Covers, exactInt]

theorem Covers.add (hx : Covers A x) (hy : Covers B y) : Covers (A + B) (x + y) := by
  change ((A.lo + B.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((A.hi + B.hi : ℤ) : ℝ)
  rw [Int.cast_add, Int.cast_add, add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Covers.neg (hx : Covers A x) : Covers (-A) (-x) := by
  change ((-A.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-A.lo : ℤ) : ℝ)
  rw [Int.cast_neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem Covers.sub (hx : Covers A x) (hy : Covers B y) : Covers (A - B) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

private theorem corner {l u m v s t : ℝ} (hs : l ≤ s ∧ s ≤ u) (ht : m ≤ t ∧ t ≤ v) :
    min (min (l*m) (l*v)) (min (u*m) (u*v)) ≤ s*t ∧
      s*t ≤ max (max (l*m) (l*v)) (max (u*m) (u*v)) := by
  have one (z : ℝ) : min (z*m) (z*v) ≤ z*t ∧ z*t ≤ max (z*m) (z*v) := by
    rcases le_total 0 z with hp | hn
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left ht.1 hp),
        le_max_of_le_right (mul_le_mul_of_nonneg_left ht.2 hp)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left ht.2 hn),
        le_max_of_le_left (mul_le_mul_of_nonpos_left ht.1 hn)⟩
  rcases le_total 0 t with hp | hn
  · exact ⟨min_le_of_left_le ((one l).1.trans (mul_le_mul_of_nonneg_right hs.1 hp)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hs.2 hp).trans (one u).2)⟩
  · exact ⟨min_le_of_right_le ((one u).1.trans (mul_le_mul_of_nonpos_right hs.2 hn)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hs.1 hn).trans (one l).2)⟩

private theorem floor_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) * d ≤ n := by exact_mod_cast Int.ediv_mul_le n hd.ne'

private theorem floor_ge (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) ≤ ((n / d + 1 : ℤ) : ℝ) * d := by
  exact_mod_cast (Int.lt_ediv_add_one_mul_self n hd).le

theorem Covers.mul (hx : Covers A x) (hy : Covers B y) : Covers (A * B) (x * y) := by
  have hc := corner hx hy
  unfold Covers
  change ((min (min (A.lo*B.lo) (A.lo*B.hi)) (min (A.hi*B.lo) (A.hi*B.hi)) /
      scale : ℤ) : ℝ) ≤ _ ∧ _ ≤
        ((max (max (A.lo*B.lo) (A.lo*B.hi)) (max (A.hi*B.lo) (A.hi*B.hi)) /
          scale + 1 : ℤ) : ℝ)
  rw [show x * y * (scale : ℝ) = (x * scale * (y * scale)) / scale by
    have := scale_real
    field_simp]
  constructor
  · apply (le_div_iff₀ scale_real).mpr
    apply (floor_le _ scale_pos).trans
    simpa only [Int.cast_min, Int.cast_mul] using hc.1
  · apply (div_le_iff₀ scale_real).mpr
    apply le_trans _ (floor_ge _ scale_pos)
    simpa only [Int.cast_max, Int.cast_mul] using hc.2

theorem Covers.pos (hx : Covers A x) (hp : 0 < A.lo) : 0 < x :=
  pos_of_mul_pos_left ((show (0 : ℝ) < A.lo by exact_mod_cast hp).trans_le hx.1) scale_real.le

theorem Covers.negative (hx : Covers A x) (hn : A.hi < 0) : x < 0 :=
  neg_of_mul_neg_left (hx.2.trans_lt (show (A.hi : ℝ) < 0 by exact_mod_cast hn)) scale_real.le

theorem Covers.recip (hx : Covers A x) (hp : 0 < A.lo) : Covers (recip A) x⁻¹ := by
  have hx' := hx.pos hp
  have hs := scale_real
  have hl : (0 : ℝ) < A.lo := by exact_mod_cast hp
  have hu := (mul_pos hx' hs).trans_le hx.2
  have hu' : 0 < A.hi := by exact_mod_cast hu
  have eq : x⁻¹ * (scale : ℝ) = scale * scale / (x * scale) := by field_simp
  rw [Covers, eq, RidgeBoxRange.recip]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_left (mul_pos hs hs).le (mul_pos hx' hs) hx.2)
    apply (le_div_iff₀ hu).mpr
    simpa only [Int.cast_mul] using floor_le (scale * scale) hu'
  · refine (div_le_div_of_nonneg_left (mul_pos hs hs).le hl hx.1).trans ?_
    apply (div_le_iff₀ hl).mpr
    simpa only [Int.cast_mul] using floor_ge (scale * scale) hp

theorem Covers.root (hx : Covers A x) (hp : 0 ≤ A.lo) : Covers (root A) (Real.sqrt x) := by
  have hs := scale_real
  have hl : (0 : ℝ) ≤ A.lo := by exact_mod_cast hp
  have hu : (0 : ℝ) ≤ A.hi := hl.trans (hx.1.trans hx.2)
  have hu' : 0 ≤ A.hi := by exact_mod_cast hu
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (hl.trans hx.1) hs
  have he : (Real.sqrt x * (scale : ℝ)) ^ 2 = x * scale * scale := by
    rw [mul_pow, Real.sq_sqrt hx']
    ring
  unfold Covers RidgeBoxRange.root
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_right hx.1 hs.le)
    have hh := Nat.sqrt_le' (A.lo * scale).toNat
    have hz : (((A.lo * scale).toNat.sqrt : ℕ) : ℤ) ^ 2 ≤ A.lo * scale := by
      simpa only [Int.natCast_pow, Int.toNat_of_nonneg (mul_nonneg hp scale_pos.le)] using
        (Int.ofNat_le.mpr hh)
    exact_mod_cast hz
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [he]
    apply (mul_le_mul_of_nonneg_right hx.2 hs.le).trans
    have hh := (Nat.lt_succ_sqrt' (A.hi * scale).toNat).le
    have hz : A.hi * scale ≤ (((A.hi * scale).toNat.sqrt : ℤ) + 1) ^ 2 := by
      simpa only [Int.natCast_pow, Int.natCast_succ,
        Int.toNat_of_nonneg (mul_nonneg hu' scale_pos.le)] using (Int.ofNat_le.mpr hh)
    exact_mod_cast hz

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxRange
