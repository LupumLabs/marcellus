import Navier.UnitSignCapture.Capacity.Quadratic
import Navier.Semantics.UnitSign.DepthLower

/-! Sharpness of the quadratic region at the `i128` word. Independent of the extracted code,
stated for the `i128` range; the kernel form is in
`Capacity/Model/Complete.lean`.

`hstar = 1144740329983 - 6140692638097 u + 8235078534391 u^2` (`hstar_height`: coefficients
below `2^43` in absolute value; `hstar_pos`: positive on `ℝ`). `hstar_cell_rejected`: the cell
`(42, 1639756786772)` is rejected at degree 2. `hstar_deep_leaf`, `hstar_refused`,
`hstar_tiling_refused`: every accepting dyadic tiling of `q hstar`, `q ≥ 1`, at formal degree 2
has a leaf refused by every word range bounded above by `2^127 - 1`.
`hstar_controls_fit_words_do_not`: a leaf whose controls pass and fit while `LeafFits Fits`
fails. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial Navier.Semantics.UnitSign Greedy

set_option autoImplicit false

/-- The 43-bit quadratic `h*`, ascending. -/
def hstar (i : ℕ) : ℤ :=
  if i = 0 then 1144740329983 else if i = 1 then -6140692638097 else if i = 2 then 8235078534391
  else 0

theorem hstar_height : ∀ i, |hstar i| < 2 ^ 43 := by
  intro i
  unfold hstar
  split_ifs <;> norm_num

theorem hstar_pos (u : ℝ) : 0 < (realPoly hstar 2).eval u := by
  rw [realPoly_two_eval]
  simp only [hstar]
  norm_num
  nlinarith [sq_nonneg (2 * 8235078534391 * u - 6140692638097)]

/-- `accCoef hstar 2 1639756786772 (2 ^ 42) 2 1 = -592346965512`. -/
theorem hstar_cell_control :
    accCoef hstar 2 1639756786772 (2 ^ 42) 2 1 = -592346965512 := by
  simp [accCoef, stepCoef, prev, powerCoef, hstar]

/-- `⟨42, 1639756786772⟩ ∈ Rejected 2 (realPoly hstar 2)`. -/
theorem hstar_cell_rejected :
    (⟨42, 1639756786772⟩ : Leaf) ∈ Rejected 2 (realPoly hstar 2) := by
  refine ⟨by norm_num, fun pass => ?_⟩
  have := ((controlsPass_iff hstar (by norm_num) 42 1639756786772).2 pass).2.2 1 (by norm_num)
  have e : accCoef hstar 2 ((1639756786772 : ℕ) : ℤ) ((2 : ℤ) ^ 42) 2 1 = -592346965512 :=
    hstar_cell_control
  rw [e] at this
  norm_num at this

/-- `realPoly (fun i => q * h i) n = C (q : ℝ) * realPoly h n`. -/
theorem realPoly_smul (q : ℤ) (h : ℕ → ℤ) (n : ℕ) :
    realPoly (fun i => q * h i) n = C (q : ℝ) * realPoly h n := by
  simp only [realPoly, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [C_mul]
  ring

/-- With `0 < c`, `DyadicTiling leaves` and
`∀ l ∈ leaves, LeafPositive 2 (C c * realPoly hstar 2) l`: some `l ∈ leaves` has `43 ≤ l.depth`. -/
theorem hstar_deep_leaf {c : ℝ} (hc : 0 < c) {leaves : List Leaf} (tiles : DyadicTiling leaves)
    (accepts : ∀ l ∈ leaves, LeafPositive 2 (C c * realPoly hstar 2) l) :
    ∃ l ∈ leaves, 43 ≤ l.depth := by
  have accepts' : ∀ l ∈ leaves, LeafPositive 2 (realPoly hstar 2) l := fun l hl =>
    (DepthLower.passes_C_mul_iff hc _ _ _).1 (accepts l hl)
  obtain ⟨l, hl, _, _, _, deep, _⟩ :=
    rejected_two_leaves (realPoly_natDegree hstar 2) tiles accepts' hstar_cell_rejected
  exact ⟨l, hl, by simp at deep; omega⟩

/-- With `1 ≤ q` and `43 ≤ D`:
`1144740329983 * 2 ^ 87 ≤ q * hstar 0 * ((2 : ℤ) ^ D) ^ (1 + 1) * (1 + 1 : ℕ).choose 1`. -/
theorem hstar_added_word {q : ℤ} (hq : 1 ≤ q) {D : ℕ} (deep : 43 ≤ D) :
    1144740329983 * 2 ^ 87 ≤ q * hstar 0 * ((2 : ℤ) ^ D) ^ (1 + 1) * (1 + 1 : ℕ).choose 1 := by
  have p : (2 : ℤ) ^ 43 ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) deep
  simp only [hstar, if_true]
  norm_num
  have : (2 : ℤ) ^ 86 ≤ (2 ^ D) ^ 2 := by
    rw [show (86 : ℕ) = 43 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) p 2
  nlinarith

/-- With `∀ x, ok x → x ≤ 2 ^ 127 - 1`, `1 ≤ q` and `43 ≤ D`:
`¬ LeafFits ok (fun i => q * hstar i) 2 a (2 ^ D)` for every `a`. -/
theorem hstar_refused {ok : ℤ → Prop} (hok : ∀ x, ok x → x ≤ 2 ^ 127 - 1) {q : ℤ} (hq : 1 ≤ q)
    {a : ℤ} {D : ℕ} (deep : 43 ≤ D) : ¬ LeafFits ok (fun i => q * hstar i) 2 a (2 ^ D) := by
  intro fits
  have word := hok _ (leafFits_added fits (m := 1) (by norm_num) (k := 1) (by norm_num))
  have big := hstar_added_word hq deep
  simp only [show 2 - (1 + 1) = 0 by rfl] at word
  nlinarith

/-- With `1 ≤ q`, `DyadicTiling leaves` and
`∀ l ∈ leaves, LeafPositive 2 (realPoly (fun i => q * hstar i) 2) l`: some `l ∈ leaves` has
`¬ LeafFits Fits (fun i => q * hstar i) 2 l.index (2 ^ l.depth)`. -/
theorem hstar_tiling_refused {q : ℤ} (hq : 1 ≤ q) {leaves : List Leaf}
    (tiles : DyadicTiling leaves)
    (accepts : ∀ l ∈ leaves, LeafPositive 2 (realPoly (fun i => q * hstar i) 2) l) :
    ∃ l ∈ leaves, ¬ LeafFits Fits (fun i => q * hstar i) 2 l.index (2 ^ l.depth) := by
  rw [realPoly_smul] at accepts
  have qpos : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by linarith)
  obtain ⟨l, hl, deep⟩ := hstar_deep_leaf qpos tiles accepts
  exact ⟨l, hl, hstar_refused (fun x hx => hx.2) hq deep⟩

/-- On the leaf `(43, 3279513573544)`: `ControlsPass (accCoef hstar 2 a (2 ^ 43) 2) 2`, every
control below `2 ^ 44` in absolute value, and `¬ LeafFits Fits hstar 2 a (2 ^ 43)`. -/
theorem hstar_controls_fit_words_do_not :
    ControlsPass (accCoef hstar 2 3279513573544 (2 ^ 43) 2) 2 ∧
      (∀ k, |accCoef hstar 2 3279513573544 (2 ^ 43) 2 k| < 2 ^ 44) ∧
      ¬ LeafFits Fits hstar 2 3279513573544 (2 ^ 43) := by
  have c0 : accCoef hstar 2 3279513573544 (2 ^ 43) 2 0 = 15643410423744 := by
    simp [accCoef, stepCoef, prev, powerCoef, hstar]
  have c1 : accCoef hstar 2 3279513573544 (2 ^ 43) 2 1 = 14458716492720 := by
    simp [accCoef, stepCoef, prev, powerCoef, hstar]
  have c2 : accCoef hstar 2 3279513573544 (2 ^ 43) 2 2 = 7050384603367 := by
    simp [accCoef, stepCoef, prev, powerCoef, hstar]
  have high (k : ℕ) (big : 2 < k) : accCoef hstar 2 3279513573544 (2 ^ 43) 2 k = 0 :=
    accCoef_high _ _ _ _ big
  refine ⟨⟨by rw [c0]; norm_num, by rw [c2]; norm_num, fun k _ => ?_⟩, fun k => ?_, ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | big
    · rw [c0]; norm_num
    · rw [c1]; norm_num
    · rw [c2]; norm_num
    · rw [high k big]
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | big
    · rw [c0]; norm_num
    · rw [c1]; norm_num
    · rw [c2]; norm_num
    · rw [high k big]; norm_num
  · have := hstar_refused (ok := Fits) (fun x hx => hx.2) (q := 1) le_rfl (a := 3279513573544)
      (D := 43) le_rfl
    simpa using this

end Navier.UnitSignCapture.Capacity
