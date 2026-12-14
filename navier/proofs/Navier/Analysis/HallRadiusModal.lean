import Navier.Analysis.HallModal

/-!
# A two-degree trial at even Hall radius

Write g = 2λhu, q = 4λsc and b = -4λsf. For radius 2d, take g of
degree d+1 and q,b of degree d, each vanishing at zero. The choice
z = u - (q+b)/(8λ) has degree d and leaves opposite off-diagonal
linear terms ±s(q-b)/4 in the two residual blocks.

The finite test below is sufficient for strict positivity and the storage
window. It also checks a simple uniform entry bound for the latter.
-/

namespace Navier.Analysis.Hall.Radius

set_option autoImplicit false
noncomputable section

def Strict (l s c u z f : ℝ) : Prop :=
  Positive (residual l s c u z f) ∧
    ∀ x v y w, x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 →
      1 / 2 * energy x v y w < pairing c u z f x v y w x v y w ∧
        pairing c u z f x v y w x v y w < 2 * energy x v y w

def binary (a b r x y : ℝ) : ℝ := a * x ^ 2 + b * y ^ 2 + 2 * r * x * y

def a14 (g q u : ℝ) : ℝ := 2 * g - q - 1 - 15 / 4 * u ^ 2
def b14 (b f : ℝ) : ℝ := 7 / 5 - b - 15 / 4 * f ^ 2
def r14 (s q b u f : ℝ) : ℝ := s * (q - b) / 4 - 15 / 4 * u * f

def a23 (q z : ℝ) : ℝ := q - 1 - 15 / 4 * z ^ 2
def b23 (g b f : ℝ) : ℝ := 7 / 5 - 2 * g + b - 15 / 4 * f ^ 2
def r23 (s q b z f : ℝ) : ℝ := -(s * (q - b) / 4) - 15 / 4 * z * f

variable {l s g q b c u z f : ℝ}

/-- The velocity correction centers the two off-diagonal linear terms. -/
theorem residual_blocks (hg : g = 2 * l * s ^ 2 * u) (hq : q = 4 * l * s * c)
    (hb : b = -(4 * l * s * f)) (hz : 8 * l * (u - z) = q + b) (x v y w : ℝ) :
    residual l s c u z f x v y w =
      binary (a14 g q u) (b14 b f) (r14 s q b u f) x w +
      binary (a23 q z) (b23 g b f) (r23 s q b z f) v y := by
  rw [hg, hq, hb]
  rw [hq, hb] at hz
  unfold residual linearPart pairing binary a14 b14 r14 a23 b23 r23
  linarith only [congrArg (fun t => t * s * (x * w + v * y)) hz]

private theorem binary_pos {a d r x y : ℝ} (ha : 0 < a) (hd : 0 < a * d - r ^ 2)
    (ne : x ≠ 0 ∨ y ≠ 0) : 0 < binary a d r x y := by
  apply pos_of_mul_pos_right _ ha.le
  rw [show a * binary a d r x y =
    (a * x + r * y) ^ 2 + (a * d - r ^ 2) * y ^ 2 by unfold binary; ring]
  by_cases hy : y = 0
  · subst y
    have hx := ne.resolve_right (not_not.mpr rfl)
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

private theorem pair_bound {a : ℝ} (ha : |a| ≤ 1 / 20) (x y : ℝ) :
    |2 * a * x * y| ≤ 1 / 20 * (x ^ 2 + y ^ 2) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ |x| * |y| by positivity),
    sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

/-- A small coefficient bound gives the requested quadratic storage window. -/
theorem window (hc : |c| ≤ 1 / 20) (hu : |u| ≤ 1 / 20)
    (hz : |z| ≤ 1 / 20) (hf : |f| ≤ 1 / 20)
    (x v y w : ℝ) (hne : x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) :
    1 / 2 * energy x v y w < pairing c u z f x v y w x v y w ∧
      pairing c u z f x v y w x v y w < 2 * energy x v y w := by
  have he : 0 < energy x v y w := by
    unfold energy
    rcases hne with hx | hv | hy | hw <;> positivity
  have pc := abs_le.mp (pair_bound hc x v)
  have pu := abs_le.mp (pair_bound hu x y)
  have pz := abs_le.mp (pair_bound hz v w)
  have pf := abs_le.mp (pair_bound hf y w)
  unfold pairing
  unfold energy at he ⊢
  constructor
  · linarith only [he, pc.1, pu.1, pz.1, pf.1]
  linarith only [he, pc.2, pu.2, pz.2, pf.2]

/-- Row checks for one sample, in the same variables as the replay. -/
def Tests (l s g q b : ℝ) : Prop :=
  let c := q / (4 * l * s)
  let u := g / (2 * l * s ^ 2)
  let z := u - (q + b) / (8 * l)
  let f := -b / (4 * l * s)
  0 < a14 g q u ∧ 0 < a14 g q u * b14 b f - r14 s q b u f ^ 2 ∧
  0 < a23 q z ∧ 0 < a23 q z * b23 g b f - r23 s q b z f ^ 2 ∧
  |c| ≤ 1 / 20 ∧ |u| ≤ 1 / 20 ∧ |z| ≤ 1 / 20 ∧ |f| ≤ 1 / 20

theorem tests_sound (hl : 0 < l) (hs : 0 < s) (ok : Tests l s g q b)
    (hc : c = q / (4 * l * s)) (hu : u = g / (2 * l * s ^ 2))
    (hz : z = u - (q + b) / (8 * l)) (hf : f = -b / (4 * l * s)) :
    Strict l s c u z f := by
  unfold Tests at ok
  dsimp only at ok
  rw [← hc, ← hu, ← hz, ← hf] at ok
  obtain ⟨pa, pd, pe, pk, bc, bu, bz, bf⟩ := ok
  have hg : g = 2 * l * s ^ 2 * u := by rw [hu, mul_div_cancel₀ _ (by positivity)]
  have hq : q = 4 * l * s * c := by rw [hc, mul_div_cancel₀ _ (by positivity)]
  have hb : b = -(4 * l * s * f) := by rw [hf, mul_div_cancel₀ _ (by positivity), neg_neg]
  have shift : 8 * l * (u - z) = q + b := by
    rw [hz, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  refine ⟨?_, window bc bu bz bf⟩
  intro x v y w ne
  rw [residual_blocks hg hq hb shift]
  by_cases hxw : x ≠ 0 ∨ w ≠ 0
  · by_cases hvy : v ≠ 0 ∨ y ≠ 0
    · exact add_pos (binary_pos pa pd hxw) (binary_pos pe pk hvy)
    push Not at hvy
    simpa [hvy.1, hvy.2, binary] using binary_pos pa pd hxw
  push Not at hxw
  have hvy : v ≠ 0 ∨ y ≠ 0 := by simpa [hxw.1, hxw.2] using ne
  simpa [hxw.1, hxw.2, binary] using binary_pos pe pk hvy

end
end Navier.Analysis.Hall.Radius

/-- info: 'Navier.Analysis.Hall.Radius.residual_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.residual_blocks

/-- info: 'Navier.Analysis.Hall.Radius.window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.window

/-- info: 'Navier.Analysis.Hall.Radius.tests_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.tests_sound
