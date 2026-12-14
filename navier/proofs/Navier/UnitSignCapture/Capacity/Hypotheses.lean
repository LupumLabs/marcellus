import Navier.UnitSignCapture.Capacity.Bridge
import Navier.Semantics.UnitSign.Greedy

/-! Hypotheses P3 and P4 in the pure layer, for every word range.

P3, scaling, at a fixed formal degree: `accCoef_smul` (the accumulator of `q h` is `q` times
that of `h`), `leafFits_of_smul` (for `DivClosed ok` and `1 ≤ q`, `LeafFits ok` for `q h` gives
it for `h`), `controlsPass_smul` (for `0 < q` the control test is unchanged). `Fits` and every
`Within B` are `DivClosed`.

P4, descent: `depth_witness_refused` (an added word above `B` at depth `D₀` refuses every leaf
of depth at least `D₀`, for `ok` inside `[-B, B]`) and `greedy_depth_witness` (with finitely
many rejected cells, such a word at the greatest greedy depth refuses some leaf of every
accepting dyadic tiling at the same formal degree). `tiling_choice_matters`: a factor for which
the leaf `[0, 1]` computes and a leaf of a finer tiling does not. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial Navier.Semantics.UnitSign Greedy

set_option autoImplicit false

/-- `accCoef (fun i => q * h i) n a s m k = q * accCoef h n a s m k`. -/
theorem accCoef_smul (h : ℕ → ℤ) (q : ℤ) (n : ℕ) (a s : ℤ) (m k : ℕ) :
    accCoef (fun i => q * h i) n a s m k = q * accCoef h n a s m k := by
  induction m generalizing k with
  | zero => simp only [accCoef]; split_ifs <;> ring
  | succ m ih =>
    simp only [accCoef, stepCoef, prev]
    split_ifs
    · rw [ih]; ring
    · rw [ih, ih]; ring

/-- A word range closed under dividing by a positive integer: `1 ≤ q → ok (q * x) → ok x`. -/
def DivClosed (ok : ℤ → Prop) : Prop := ∀ x q : ℤ, 1 ≤ q → ok (q * x) → ok x

/-- `DivClosed Fits`. -/
theorem fits_divClosed : DivClosed Fits := by
  intro x q hq fits
  obtain ⟨lo, hi⟩ := fits
  constructor
  · by_cases neg : x < 0
    · nlinarith
    · linarith
  · by_cases neg : x < 0
    · linarith
    · nlinarith

/-- `DivClosed (Within B)`. -/
theorem within_divClosed (B : ℤ) : DivClosed (Within B) := by
  intro x q hq fits
  unfold Within at *
  rw [abs_mul, abs_of_pos (by linarith)] at fits
  nlinarith [abs_nonneg x]

/-- With `DivClosed ok` and `1 ≤ q`:
`LeafFits ok (fun i => q * h i) n a s → LeafFits ok h n a s`. -/
theorem leafFits_of_smul {ok : ℤ → Prop} (closed : DivClosed ok) {h : ℕ → ℤ} {q : ℤ}
    (hq : 1 ≤ q) {n : ℕ} {a s : ℤ} (fits : LeafFits ok (fun i => q * h i) n a s) :
    LeafFits ok h n a s := by
  refine ⟨fits.1, fun m hm => ⟨(fits.2 m hm).1, ?_⟩⟩
  obtain ⟨shift, slots⟩ := (fits.2 m hm).2
  refine ⟨?_, fun k hk => ?_⟩
  · rcases shift with h0 | h0
    · exact Or.inl h0
    · right
      rw [accCoef_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
  · obtain ⟨w1, w2, w3, w4, w5⟩ := slots k hk
    have e (j : ℕ) : accCoef (fun i => q * h i) n a s m j = q * accCoef h n a s m j :=
      accCoef_smul h q n a s m j
    have ep : prev (accCoef (fun i => q * h i) n a s m) k = q * prev (accCoef h n a s m) k := by
      unfold prev
      split_ifs
      · ring
      · exact e _
    unfold stepCoef at w5
    simp only [ep, e] at w1 w2 w3 w4 w5
    refine ⟨closed _ q hq (by rw [show q * ((a + 1) * prev (accCoef h n a s m) k) =
        (a + 1) * (q * prev (accCoef h n a s m) k) by ring]; exact w1),
      closed _ q hq (by rw [show q * (a * accCoef h n a s m k) =
        a * (q * accCoef h n a s m k) by ring]; exact w2),
      closed _ q hq (by rw [show q * (h (n - (m + 1)) * powerCoef s (m + 1) k) =
        q * h (n - (m + 1)) * powerCoef s (m + 1) k by ring]; exact w3),
      closed _ q hq (by rw [show q * (a * accCoef h n a s m k +
          (a + 1) * prev (accCoef h n a s m) k) = a * (q * accCoef h n a s m k) +
          (a + 1) * (q * prev (accCoef h n a s m) k) by ring]; exact w4),
      closed _ q hq ?_⟩
    unfold stepCoef
    rw [show q * (a * accCoef h n a s m k + (a + 1) * prev (accCoef h n a s m) k +
        h (n - (m + 1)) * powerCoef s (m + 1) k) = a * (q * accCoef h n a s m k) +
        (a + 1) * (q * prev (accCoef h n a s m) k) + q * h (n - (m + 1)) * powerCoef s (m + 1) k
      by ring]
    exact w5

/-- With `0 < q`: `ControlsPass (accCoef (fun i => q * h i) n a s n) n` iff
`ControlsPass (accCoef h n a s n) n`. -/
theorem controlsPass_smul (h : ℕ → ℤ) {q : ℤ} (hq : 0 < q) (n : ℕ) (a s : ℤ) :
    ControlsPass (accCoef (fun i => q * h i) n a s n) n ↔ ControlsPass (accCoef h n a s n) n := by
  unfold ControlsPass
  simp only [accCoef_smul]
  constructor
  · rintro ⟨c0, cn, all⟩
    exact ⟨pos_of_mul_pos_right c0 hq.le, pos_of_mul_pos_right cn hq.le,
      fun k hk => nonneg_of_mul_nonneg_right (all k hk) hq⟩
  · rintro ⟨c0, cn, all⟩
    exact ⟨mul_pos hq c0, mul_pos hq cn, fun k hk => mul_nonneg hq.le (all k hk)⟩

/-- With `∀ x, ok x → |x| ≤ B`, `m < n`, `k < 33`,
`B < |h (n - (m + 1))| * ((2 : ℤ) ^ D₀) ^ (m + 1) * (m + 1).choose k` and `D₀ ≤ D`:
`¬ LeafFits ok h n a (2 ^ D)` for every `a`. -/
theorem depth_witness_refused {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, ok x → |x| ≤ B)
    {h : ℕ → ℤ} {n m k : ℕ} (hm : m < n) (hk : k < 33) {D₀ : ℕ}
    (witness : B < |h (n - (m + 1))| * ((2 : ℤ) ^ D₀) ^ (m + 1) * (m + 1).choose k)
    {D : ℕ} (deep : D₀ ≤ D) (a : ℤ) : ¬ LeafFits ok h n a (2 ^ D) := by
  intro fits
  have word := hok _ (leafFits_added fits hm hk)
  have grow : ((2 : ℤ) ^ D₀) ^ (m + 1) ≤ ((2 : ℤ) ^ D) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) deep) _
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ ((2 : ℤ) ^ D) ^ (m + 1) by positivity),
    abs_of_nonneg (show (0 : ℤ) ≤ ((m + 1).choose k : ℤ) by positivity)] at word
  have : |h (n - (m + 1))| * ((2 : ℤ) ^ D₀) ^ (m + 1) * (m + 1).choose k ≤
      |h (n - (m + 1))| * ((2 : ℤ) ^ D) ^ (m + 1) * (m + 1).choose k := by
    gcongr
  linarith

/-- With `∀ x, ok x → |x| ≤ B`, `m < n`, `k < 33`, `(Rejected n (realPoly h n)).Finite`, the
witness inequality `B < |h (n - (m + 1))| * ((2 : ℤ) ^ D) ^ (m + 1) * (m + 1).choose k` at the
greatest depth `D` of `tiling n (realPoly h n)`, `DyadicTiling leaves` and
`∀ l ∈ leaves, LeafPositive n (realPoly h n) l`: some `l ∈ leaves` has
`¬ LeafFits ok h n l.index (2 ^ l.depth)`. -/
theorem greedy_depth_witness {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, ok x → |x| ≤ B) {h : ℕ → ℤ}
    {n m k : ℕ} (hm : m < n) (hk : k < 33)
    (hfin : (Rejected n (realPoly h n)).Finite)
    (witness : ∀ D, (∀ l ∈ tiling n (realPoly h n), l.depth ≤ D) →
      (∃ l ∈ tiling n (realPoly h n), l.depth = D) →
      B < |h (n - (m + 1))| * ((2 : ℤ) ^ D) ^ (m + 1) * (m + 1).choose k)
    {leaves : List Leaf} (tiles : DyadicTiling leaves)
    (accepts : ∀ l ∈ leaves, LeafPositive n (realPoly h n) l) :
    ∃ l ∈ leaves, ¬ LeafFits ok h n l.index (2 ^ l.depth) := by
  obtain ⟨-, -, -, ⟨D, upper, reached, -, -, every⟩, -⟩ :=
    greedy_tiling (realPoly_natDegree h n) hfin
  obtain ⟨l, hl, deep⟩ := every leaves tiles accepts
  exact ⟨l, hl, depth_witness_refused hok hm hk (witness D upper reached) deep _⟩

/-- The factor with both coefficients `2 ^ 125` at formal degree 1: `LeafFits Fits` holds on the
leaf `(0, 0)` (`a = 0`, `s = 1`) and fails on the leaf `(1, 1)` (`a = 1`, `s = 2`). -/
theorem tiling_choice_matters :
    LeafFits Fits (fun _ => 2 ^ 125) 1 0 1 ∧ ¬ LeafFits Fits (fun _ => 2 ^ 125) 1 1 2 := by
  refine ⟨leafFits_of_majorant (B := 2 ^ 127 - 1) (fun x hx => fits_of_abs hx) (H := 2 ^ 125)
    (by norm_num) (by norm_num) (fun j _ => by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold leafMajorant; norm_num), ?_⟩
  have := leafFits_constant_refused (ok := Fits) (B := 2 ^ 127 - 1) (fun x hx => hx.2)
    (n := 1) (H := 2 ^ 125) (s := 2) le_rfl (by norm_num) (by norm_num)
  simpa using this

end Navier.UnitSignCapture.Capacity
