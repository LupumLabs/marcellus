import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMinors

/-! # Exact elimination of one unit-circle constraint

Reflect an angular minimizer across the line perpendicular to an arbitrary
direction. The resulting inequality gives the normal multiplier and a
positive semidefinite shifted quadratic form, even at a degenerate minimum.
This proves the two-dimensional equality-constrained S-lemma directly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustCircle

open Schur TrustMinors Filter Topology

set_option autoImplicit false
noncomputable section

/-- Nonnegativity on the unit angular circle. -/
def Positive (B : Block) : Prop := ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ form B x y 1

/-- The test on the circle is unchanged by this shift. -/
def shift (B : Block) (l : ℝ) : Block :=
  ⟨B.x - l, B.y - l, B.z, B.p, B.q, B.c + l⟩

/-- Minimization only requires the closed unit circle. -/
structure Least (B : Block) (x y : ℝ) : Prop where
  unit : x ^ 2 + y ^ 2 = 1
  bound : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → form B x y 1 ≤ form B u v 1

variable {B : Block} {x y u v : ℝ}

theorem exists_least (B : Block) : ∃ x y, Least B x y := by
  let S := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
  let I := Set.Icc (-1 : ℝ) 1
  have box : S ⊆ I ×ˢ I := by
    rintro ⟨u,v⟩ (e : u ^ 2 + v ^ 2 = 1)
    change (-1 ≤ u ∧ u ≤ 1) ∧ -1 ≤ v ∧ v ≤ 1
    constructor <;> constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  have closed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have compact : IsCompact S :=
    (show IsCompact (I ×ˢ I) from isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed box
  have nonempty : S.Nonempty := ⟨(1,0), by simp [S]⟩
  have cont : Continuous (fun p : ℝ × ℝ => form B p.1 p.2 1) := by unfold form; fun_prop
  obtain ⟨⟨x,y⟩, mem, least⟩ := compact.exists_isMinOn nonempty cont.continuousOn
  exact ⟨x, y, mem, fun u v h => least (show (u,v) ∈ S from h)⟩

/-- Half of the x derivative on the affine slice. -/
def gx (B : Block) (x y : ℝ) := B.x * x + B.z * y + B.p

/-- Half of the y derivative on the affine slice. -/
def gy (B : Block) (x y : ℝ) := B.z * x + B.y * y + B.q

/-- Radial component of the half gradient. -/
def multiplier (B : Block) (x y : ℝ) := x * gx B x y + y * gy B x y

/-- A reflection difference after removing one factor of the displacement. -/
def gap (B : Block) (x y u v : ℝ) :=
  (x * u + y * v) * (B.x * u ^ 2 + 2 * B.z * u * v + B.y * v ^ 2) -
    (gx B x y * u + gy B x y * v) * (u ^ 2 + v ^ 2)

/-- Reflection gives the inequality on every open direction of the half-plane. -/
theorem Least.reflect (h : Least B x y) (dot : 0 < x * u + y * v) :
    0 ≤ gap B x y u v := by
  let d := x * u + y * v
  let n := u ^ 2 + v ^ 2
  have pos : 0 < n := by
    by_contra! bad
    unfold n at bad
    have eu : u = 0 := by nlinarith
    have ev : v = 0 := by nlinarith
    simp [eu,ev] at dot
  let r := 2 * d / n
  have scale : r * n = 2 * d := div_mul_cancel₀ _ pos.ne'
  have e : (x - r * u) ^ 2 + (y - r * v) ^ 2 = 1 := by
    unfold n d at scale
    linear_combination h.unit + r * scale
  have le := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr (h.bound _ _ e))
  have dif : n ^ 2 * (form B (x - r * u) (y - r * v) 1 - form B x y 1) =
      4 * d * gap B x y u v := by
    unfold r form gap gx gy
    field_simp
    unfold n d
    ring
  exact nonneg_of_mul_nonneg_right (le.trans_eq dif) (mul_pos (by norm_num) dot)

private theorem closed_half (f : ℝ → ℝ → ℝ) (c : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (h : x ^ 2 + y ^ 2 = 1) (bound : ∀ u v : ℝ, 0 < x * u + y * v → 0 ≤ f u v)
    (nn : 0 ≤ x * u + y * v) : 0 ≤ f u v := by
  have a : Continuous (fun t : ℝ => (u + t * x, v + t * y)) := by fun_prop
  have lim := ((c.comp a).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  simp only [Function.comp_apply, zero_mul, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0 < t := ht
  exact bound _ _ (by linarith [congrArg (fun r => t * r) h])

theorem Least.normal (h : Least B x y) :
    gx B x y = multiplier B x y * x ∧ gy B x y = multiplier B x y * y := by
  have c : Continuous (fun p : ℝ × ℝ => gap B x y p.1 p.2) := by unfold gap; fun_prop
  have e {u v} := closed_half (gap B x y) c h.unit (u := u) (v := v) (fun _ _ d => h.reflect d)
  have a := e (u := -y) (v := x) (by linarith)
  have b := e (u := y) (v := -x) (by linarith)
  unfold gap at a b
  rw [show x * -y + y * x = 0 by ring, zero_mul, neg_sq, add_comm (y ^ 2), h.unit] at a
  rw [show x * y + y * -x = 0 by ring, zero_mul, neg_sq, add_comm (y ^ 2), h.unit] at b
  have t : gx B x y * y - gy B x y * x = 0 := by linarith
  unfold multiplier
  constructor
  · linear_combination y * t - gx B x y * h.unit
  · linear_combination -x * t - gy B x y * h.unit

/-- The shifted angular matrix is positive semidefinite, including the tangent
direction where reflection at the minimizer gives only an equality. -/
theorem Least.binary (h : Least B x y) :
    Binary (B.x - multiplier B x y) B.z (B.y - multiplier B x y) := by
  let f (u v : ℝ) := (B.x - multiplier B x y) * u ^ 2 + 2 * B.z * u * v +
    (B.y - multiplier B x y) * v ^ 2
  have bound (u v : ℝ) (d : 0 < x * u + y * v) : 0 ≤ f u v := by
    apply nonneg_of_mul_nonneg_right _ d
    have g := h.reflect d
    unfold gap at g
    rw [h.normal.1, h.normal.2] at g
    unfold f
    linarith
  have c : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by unfold f; fun_prop
  intro u v
  rcases le_total 0 (x * u + y * v) with d | d
  · exact closed_half f c h.unit bound d
  have e := closed_half f c h.unit bound (u := -u) (v := -v) (by linarith)
  simpa [f] using e

/-- Completing the homogeneous square gives the required matrix certificate. -/
theorem Least.psd (h : Least B x y) (pos : 0 ≤ form B x y 1) :
    PSD (shift B (multiplier B x y)) := by
  intro u v w
  have a := h.normal.1
  have b := h.normal.2
  unfold gx at a
  unfold gy at b
  have e : form (shift B (multiplier B x y)) u v w =
      (B.x - multiplier B x y) * (u - w * x) ^ 2 +
      2 * B.z * (u - w * x) * (v - w * y) +
      (B.y - multiplier B x y) * (v - w * y) ^ 2 + w ^ 2 * form B x y 1 := by
    simp only [form, shift]
    linear_combination 2 * w * (u - w * x) * a + 2 * w * (v - w * y) * b -
      w ^ 2 * multiplier B x y * h.unit
  rw [e]
  exact add_nonneg (h.binary _ _) (mul_nonneg (sq_nonneg _) pos)

/-- Exact elimination of the unit-circle quantifier by one scalar multiplier. -/
theorem positive_iff : Positive B ↔ ∃ l : ℝ, Minors (shift B l) := by
  constructor
  · intro pos
    obtain ⟨x,y,h⟩ := exists_least B
    exact ⟨_, (h.psd (pos x y h.unit)).minors⟩
  rintro ⟨l, h⟩ x y unit
  have eq : form B x y 1 = form (shift B l) x y 1 := by
    simp only [form, shift]
    linear_combination l * unit
  rw [eq]
  exact h.psd _ _ _

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustCircle
