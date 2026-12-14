import Mhd.Hall.Layer.PairMass
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Exact response of a link with two private coordinates

In raw bubble coordinates the stiffness and mass blocks are respectively
`diag(diag(0,d), W)` and `(M,W;W,Z)`. All blocks carry the same scale.
The internal pencil is `A = W - s Z`. We keep the inverse explicit, with
all uses in condensation restricted to the nonsingular set.
-/

namespace Mhd.HallLayer.PairResponse

noncomputable section

/-- The determinant of the internal pencil. -/
def blockDet (w z u p q l s : ℝ) : ℝ :=
  (w - s * p) * (u - s * l) - (z - s * q) * (z - s * q)

/-- First coordinate of the inverse of a symmetric two by two block applied to a load. -/
def inv₀ (a b c r t : ℝ) : ℝ := (c * r - b * t) / (a * c - b * b)

/-- Second coordinate of the same inverse. -/
def inv₁ (a b c r t : ℝ) : ℝ := (a * t - b * r) / (a * c - b * b)

private theorem solve_iff {a b c : ℝ} (h : a * c - b * b ≠ 0) (r t x y : ℝ) :
    a * x + b * y = r ∧ b * x + c * y = t ↔
      x = inv₀ a b c r t ∧ y = inv₁ a b c r t := by
  rw [inv₀, inv₁, eq_div_iff h, eq_div_iff h]
  constructor
  · rintro ⟨hr, ht⟩
    constructor
    · linear_combination c * hr - b * ht
    · linear_combination a * ht - b * hr
  · rintro ⟨hx, hy⟩
    constructor
    · apply mul_right_cancel₀ h
      linear_combination a * hx + b * hy
    · apply mul_right_cancel₀ h
      linear_combination b * hx + c * hy

/-- The two internal equations of stiffness minus `s` times mass. -/
def Internal (w z u p q l s x y a b : ℝ) : Prop :=
  w * a + z * b - s * (w * x + z * y + p * a + q * b) = 0 ∧
  z * a + u * b - s * (z * x + u * y + q * a + l * b) = 0

variable {w z u p q l s x y a b : ℝ}

private theorem internal_rows :
    Internal w z u p q l s x y a b ↔
      (w - s * p) * a + (z - s * q) * b = s * (w * x + z * y) ∧
      (z - s * q) * a + (u - s * l) * b = s * (z * x + u * y) := by
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₀
  · linear_combination h₁

/-- Exact internal solution for every spectral parameter off the poles. -/
theorem internal_iff (h : blockDet w z u p q l s ≠ 0) (x y a b : ℝ) :
    Internal w z u p q l s x y a b ↔
      a = inv₀ (w - s * p) (z - s * q) (u - s * l) (s * (w * x + z * y))
        (s * (z * x + u * y)) ∧
      b = inv₁ (w - s * p) (z - s * q) (u - s * l) (s * (w * x + z * y))
        (s * (z * x + u * y)) := by
  rw [internal_rows]
  exact solve_iff h _ _ _ _

private theorem singular_iff (a b c : ℝ) :
    a * c - b * b = 0 ↔ ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      a * x + b * y = 0 ∧ b * x + c * y = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · subst a
      have hb : b = 0 := by simpa using h
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [hb]⟩
    · exact ⟨-b, a, Or.inr ha, by ring, by linear_combination h⟩
  · rintro ⟨x, y, hxy, hr, ht⟩
    by_contra h
    obtain ⟨hx, hy⟩ := (solve_iff h 0 0 x y).mp ⟨hr, ht⟩
    simp [inv₀, inv₁] at hx hy
    simp [hx, hy] at hxy

/-- A pole of the internal inverse is exactly a nonzero homogeneous internal mode. -/
theorem pole_iff :
    blockDet w z u p q l s = 0 ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Internal w z u p q l s 0 0 a b := by
  simp only [blockDet, singular_iff, internal_rows, mul_zero, add_zero]

/-- Inverse sandwich `C (W - s Z)⁻¹ C` acting on the endpoint pair. The
three entries of `C` are `i,j,k`. -/
def sandwich (w z u p q l s i j k x y : ℝ) : ℝ × ℝ :=
  let r := i * x + j * y
  let t := j * x + k * y
  let a := inv₀ (w - s * p) (z - s * q) (u - s * l) r t
  let b := inv₁ (w - s * p) (z - s * q) (u - s * l) r t
  (i * a + j * b, j * a + k * b)

/-- The multiplier of the fourth-order remainder is continuous at zero. -/
theorem remainder_continuous (hW : 0 < w * u - z * z) (p q l x y : ℝ) :
    ContinuousAt (fun s => sandwich w z u p q l s p q l x y) 0 := by
  unfold sandwich inv₀ inv₁
  fun_prop (disch := simpa using hW.ne')

/-- Condensed boundary rows, with correction `-s² W (W - s Z)⁻¹ W`. -/
theorem condensed_rows (h : blockDet w z u p q l s ≠ 0)
    (hi : Internal w z u p q l s x y a b) (d t v : ℝ) :
    -s * (d * x + t * y + w * a + z * b) =
      -s * (d * x + t * y) - s ^ 2 * (sandwich w z u p q l s w z u x y).1 ∧
    d * y - s * (t * x + v * y + z * a + u * b) =
      d * y - s * (t * x + v * y) - s ^ 2 * (sandwich w z u p q l s w z u x y).2 := by
  obtain ⟨rfl, rfl⟩ := (internal_iff h x y a b).mp hi
  unfold sandwich inv₀ inv₁
  constructor <;> ring

/-- Both rows through cubic order, with exact fourth-order remainder.
The unmeasured last entry `l` does not enter the first cubic row. -/
def ExpandedRows (d t v w z u p q l s x y a b : ℝ) : Prop :=
  -s * (d * x + t * y + w * a + z * b) =
    -s * (d * x + t * y) - s ^ 2 * (w * x + z * y) - s ^ 3 * (p * x + q * y) -
      s ^ 4 * (sandwich w z u p q l s p q l x y).1 ∧
  d * y - s * (t * x + v * y + z * a + u * b) =
    d * y - s * (t * x + v * y) - s ^ 2 * (z * x + u * y) - s ^ 3 * (q * x + l * y) -
      s ^ 4 * (sandwich w z u p q l s p q l x y).2

theorem expanded_rows (h : blockDet w z u p q l s ≠ 0)
    (hi : Internal w z u p q l s x y a b) (d t v : ℝ) :
    ExpandedRows d t v w z u p q l s x y a b := by
  let r := p * x + q * y
  let t' := q * x + l * y
  let a' := inv₀ (w - s * p) (z - s * q) (u - s * l) r t'
  let b' := inv₁ (w - s * p) (z - s * q) (u - s * l) r t'
  have hsol := (solve_iff (a := w - s * p) (b := z - s * q) (c := u - s * l)
    h r t' a' b').mpr ⟨rfl, rfl⟩
  obtain ⟨hr, ht⟩ := hsol
  unfold r at hr
  unfold t' at ht
  have hsub : Internal w z u p q l s x y (s * x + s ^ 2 * a') (s * y + s ^ 2 * b') := by
    constructor
    · linear_combination s ^ 2 * hr
    · linear_combination s ^ 2 * ht
  rw [internal_iff h] at hi hsub
  rw [hi.1.trans hsub.1.symm, hi.2.trans hsub.2.symm]
  constructor
  · change _ = _ - s ^ 4 * (p * a' + q * b')
    linear_combination -(s ^ 3) * hr
  · change _ = _ - s ^ 4 * (q * a' + l * b')
    linear_combination -(s ^ 3) * ht

/-- Both leading minors stay positive on an open interval about zero.
No sign hypothesis on the proposed internal mass is needed here. -/
theorem stable_window (hw : 0 < w) (hW : 0 < w * u - z * z) (p q l : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε →
      0 < w - s * p ∧ 0 < blockDet w z u p q l s := by
  have h₀ : Continuous (fun s : ℝ => w - s * p) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have h₁ : Continuous (blockDet w z u p q l) := by
    unfold blockDet
    fun_prop
  have h := (h₀.continuousAt (x := 0)).eventually
    (lt_mem_nhds (show 0 < w - 0 * p by simpa using hw))
  have h' := (h₁.continuousAt (x := 0)).eventually
    (lt_mem_nhds (show 0 < blockDet w z u p q l 0 by simpa [blockDet] using hW))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (h.and h')
  exact ⟨ε, hε, fun s hs => he (by simpa [Real.dist_eq] using hs)⟩

/-- Local response certificate with the two measured entries `p,q` and
an arbitrary last entry `l`. -/
def LocalResponse (d t v w z u p q l : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε → 0 < blockDet w z u p q l s ∧
    ∀ x y : ℝ, ∃! ab : ℝ × ℝ, Internal w z u p q l s x y ab.1 ab.2 ∧
      ExpandedRows d t v w z u p q l s x y ab.1 ab.2

theorem local_response (hw : 0 < w) (hW : 0 < w * u - z * z) (d t v p q l : ℝ) :
    LocalResponse d t v w z u p q l := by
  obtain ⟨ε, hε, he⟩ := stable_window hw hW p q l
  refine ⟨ε, hε, fun s hs => ?_⟩
  have h := (he s hs).2
  refine ⟨h, fun x y => ?_⟩
  have hex : ∃ a b : ℝ, Internal w z u p q l s x y a b :=
    ⟨_, _, (internal_iff h.ne' _ _ _ _).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨a, b, hi⟩ := hex
  refine ⟨(a, b), ⟨hi, expanded_rows h.ne' hi d t v⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hi', _⟩
  obtain ⟨ea, eb⟩ := (internal_iff h.ne' _ _ _ _).mp hi
  obtain ⟨ea', eb'⟩ := (internal_iff h.ne' _ _ _ _).mp hi'
  exact Prod.ext (ea'.trans ea.symm) (eb'.trans eb.symm)

/-- One private coordinate produces an outer product after static
elimination. Even complex couplings cannot realize a positive determinant.
This only concerns an exact factorization on a single link. -/
theorem one_state_obstruction (hW : 0 < w * u - z * z) (k : ℝ) (a b : ℂ) :
    ¬ ((w : ℂ) = a * (k : ℂ)⁻¹ * star a ∧
       (z : ℂ) = a * (k : ℂ)⁻¹ * star b ∧
       (z : ℂ) = b * (k : ℂ)⁻¹ * star a ∧
       (u : ℂ) = b * (k : ℂ)⁻¹ * star b) := by
  rintro ⟨hw, hz, hz', hu⟩
  have he : ((w * u - z * z : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      hw, hu, congrArg₂ (· * ·) hz hz']
    ring
  exact hW.ne' (Complex.ofReal_eq_zero.mp he)

open PairMass

/-- The ordered change of bubble basis simultaneously normalizes the
stiffness and makes the mass coupling triangular. In particular the second
direction has zero coupling to the endpoint average `x`. -/
theorem ordered_bubbles (hw : 0 < w) (hW : 0 < det w z u) (d x y a b : ℝ) :
    let α := Real.sqrt w
    let β := Real.sqrt (det w z u / w)
    let A := a / α - z / w * (b / β)
    let B := b / β
    stiffness d w z u y A B = d * y ^ 2 + (a ^ 2 + b ^ 2) ∧
    (w * x + z * y) * A + (z * x + u * y) * B =
      (α * x + z / α * y) * a + β * y * b := by
  intro α β A B
  have hK := div_pos hW hw
  have hα : 0 < α := Real.sqrt_pos.mpr hw
  have hβ : 0 < β := Real.sqrt_pos.mpr hK
  have eα : α ^ 2 = w := Real.sq_sqrt hw.le
  have eβ : β ^ 2 = det w z u / w := Real.sq_sqrt hK.le
  have shear (r t : ℝ) :
      stiffness d w z u y (r - z / w * t) t =
        d * y ^ 2 + (w * r ^ 2 + det w z u / w * t ^ 2) ∧
      (w * x + z * y) * (r - z / w * t) + (z * x + u * y) * t =
        (w * x + z * y) * r + det w z u / w * y * t := by
    unfold stiffness det
    constructor <;> field_simp <;> ring
  obtain ⟨hs, hm⟩ := shear (a / α) B
  unfold A
  rw [hs, hm]
  unfold B
  rw [← eβ, ← eα]
  constructor <;> field_simp

/-- Subtracting `z / w` times the first operator row cancels the average of
the generator image. Both internal mass terms remain. The image coordinates
`x,y,A,B` need not come from an eigenvector. -/
theorem second_row (hw : 0 < w) {h A B : ℝ}
    (h₀ : w * a + z * b = h * (w * x + z * y + p * A + q * B))
    (h₁ : z * a + u * b = h * (z * x + u * y + q * A + l * B)) :
    det w z u / w * b =
      h * (det w z u / w * y + (q - z / w * p) * A + (l - z / w * q) * B) := by
  unfold det
  apply mul_left_cancel₀ hw.ne'
  field_simp
  linear_combination w * h₁ - z * h₀

/-- In the ordered basis the second coefficient is `β b` for a raw pair
`(a,b)`. Its greatest possible mass weight is exactly one part in 140. -/
theorem normalized_margin_completion {d t v : ℝ}
    (hd : 0 < d) (hM : 0 < det d t v) (hw : 0 < w) (hW : 0 < det w z u)
    (hp : 0 < pivot d t v w z p) (q r : ℝ) :
    (∀ x y a b : ℂ, r * Complex.normSq ((Real.sqrt (det w z u / w) : ℂ) * b) ≤
      complexMass d t v w z u p q (completion d t v w z u p q) x y a b) ↔ r ≤ 1 / 140 := by
  have hK := div_pos hW hw
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hK.le,
    ← mul_assoc, sharp_margin_iff hd hM hp, margin_completion]
  rw [show det w z u / (140 * w) = 1 / 140 * (det w z u / w) by ring]
  exact mul_le_mul_iff_left₀ hK

end

end Mhd.HallLayer.PairResponse
