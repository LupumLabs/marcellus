import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rescaling of adjoint witnesses and the height obstruction.

Hypothesis ledger.
* R7 proved (homogeneity): `premises_smul`. The exact adjoint exclusion premises are a
  linear trace condition, a linear equilibrium in the field, covector and reactions, and the
  degree-two inequality `budget * energy < pairing ^ 2` of a `Data` record; a nonzero
  rescaling preserves them. The intended seam-core instance, not constructed here, takes
  `trace` zero (since `af728c9` the adjoint does not compare traces; balance alone suffices,
  `WhitneyPatchGraphSoundness.Balanced.excludes`), `gram` the block-diagonal Gram action,
  `work` the transposed work rows, `react` the transposed trace on the signed reaction sums,
  `energy` the sum of block quadratic forms and `pairing` the dot product with the moments.
* R7 corollary refuted: `no_i128_witness`. For the one-patch Gram `tridiag(-1, 2^32, -1)`
  of size 9 with work row `e_8` and moment `1`, the exclusion at budget `1` is exactly true
  (`exclusion_exists`), but every exact witness has `D_8 ≤ height (u 0) * height (u 8)` with
  `D_8 > 2^254` (`witness_height`, `size_nine`), so no witness has both entries of height at
  most `2^127`, the height bound of every valid `i128` word (`height_div_le`). At size 6 no
  witness has both entries of height at most `2^64 - 1`, the bound of every wire word
  (`no_wire_witness`). On registered tables with decoded words, acceptance by the extracted adjoint verdict
  implies exact exclusion premises (`CheckedRefinementVerdict.adjointVerdict_sound`).
  Arithmetic refusal leaves those premises open.
* R7 sharpened: equilibrium forces `u k = D k * u 0` for every row (`forced`), so the
  obstruction holds for all fields, not only rescaled ones.
* Reachability. The family is stated over exact rationals for any field words. Its tables
  (Gram entries `2^32` and `-1`, work row `e_m`, moment `1`) are encodable heights, but no
  geometry registering them is exhibited, and the recurrence form is not derived from
  `CheckedRefinementAdjoint.Excludes`. -/

namespace Max.CheckedRefinementScaling

set_option autoImplicit false

/-! ### Homogeneity -/

/-- The exact premises of an adjoint exclusion in linear form. -/
structure Data (U Y R T V : Type*) [AddCommGroup U] [Module ℚ U] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup R] [Module ℚ R] [AddCommGroup T] [Module ℚ T] [AddCommGroup V]
    [Module ℚ V] where
  trace : U →ₗ[ℚ] T
  gram : U →ₗ[ℚ] V
  work : Y →ₗ[ℚ] V
  react : R →ₗ[ℚ] V
  energy : LinearMap.BilinForm ℚ U
  pairing : Y →ₗ[ℚ] ℚ

variable {U Y R T V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup R] [Module ℚ R] [AddCommGroup T] [Module ℚ T] [AddCommGroup V] [Module ℚ V]

/-- Trace agreement, equilibrium with reactions, and strict exclusion of the budget. -/
def Premises (D : Data U Y R T V) (budget : ℚ) (u : U) (y : Y) (r : R) : Prop :=
  D.trace u = 0 ∧ D.gram u = D.work y + D.react r ∧ budget * D.energy u u < D.pairing y ^ 2

/-- R7 proved. Rescaling the field, covector and reactions by any nonzero rational keeps
every exact premise. -/
theorem premises_smul (D : Data U Y R T V) {budget c : ℚ} (hc : c ≠ 0) {u : U} {y : Y} {r : R}
    (h : Premises D budget u y r) : Premises D budget (c • u) (c • y) (c • r) := by
  obtain ⟨ht, hg, hs⟩ := h
  refine ⟨by rw [map_smul, ht, smul_zero], by rw [map_smul, map_smul, map_smul, hg, smul_add], ?_⟩
  have c2 : 0 < c ^ 2 := by positivity
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  nlinarith

/-- Rescaling by zero destroys the strict inequality, so `c ≠ 0` is needed. -/
theorem premises_zero (D : Data U Y R T V) {budget : ℚ} {u : U} {y : Y} {r : R} :
    ¬ Premises D budget ((0 : ℚ) • u) ((0 : ℚ) • y) ((0 : ℚ) • r) := by
  rintro ⟨-, -, h⟩
  simp at h

/-! ### The tridiagonal family -/

/-- Leading principal minors of `tridiag(-1, a, -1)`: `D 0 = 1`, `D 1 = a`,
`D (k + 2) = a * D (k + 1) - D k`. Computed by pairs for kernel evaluation. -/
def minors (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, a)
  | k + 1 => let p := minors a k; (p.2, a * p.2 - p.1)

def D (a : ℤ) (k : ℕ) : ℤ := (minors a k).1

theorem D_zero (a : ℤ) : D a 0 = 1 := rfl

theorem D_one (a : ℤ) : D a 1 = a := rfl

theorem D_succ_succ (a : ℤ) (k : ℕ) : D a (k + 2) = a * D a (k + 1) - D a k := by
  simp only [D, minors]

/-- The Gram action of `tridiag(-1, a, -1)` of size `m + 1` at row `i`. -/
def action (a : ℚ) (m : ℕ) (u : ℕ → ℚ) (i : ℕ) : ℚ :=
  a * u i - (if i = 0 then 0 else u (i - 1)) - (if i < m then u (i + 1) else 0)

/-- The energy `u^T G u`. -/
def energy (a : ℚ) (m : ℕ) (u : ℕ → ℚ) : ℚ := ∑ i ∈ Finset.range (m + 1), u i * action a m u i

/-- Exact exclusion premises for one patch with this Gram, work row `e_m`, moment `1`. -/
def Excludes (a : ℚ) (m : ℕ) (budget : ℚ) (u : ℕ → ℚ) (y : ℚ) : Prop :=
  (∀ i ≤ m, action a m u i = if i = m then y else 0) ∧ budget * energy a m u < y ^ 2

/-- R7 obstruction. Equilibrium forces `u k = D k * u 0` for every row. -/
theorem forced {a : ℤ} {m : ℕ} {u : ℕ → ℚ} {y : ℚ}
    (h : ∀ i ≤ m, action a m u i = if i = m then y else 0) :
    ∀ k ≤ m, u k = D a k * u 0 := by
  have step : ∀ k, k + 1 ≤ m → u (k + 1) = a * u k - (if k = 0 then 0 else u (k - 1)) := by
    intro k hk
    have e := h k (by omega)
    simp only [action, show k < m by omega, if_true, show k ≠ m by omega, if_false] at e
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | _ | j
    · simp [D_zero]
    · rw [step 0 hk]
      simp [D_one]
    · rw [step (j + 1) hk, ih (j + 1) (by omega) (by omega), if_neg (by omega),
        show j + 1 - 1 = j by omega, ih j (by omega) (by omega), D_succ_succ]
      push_cast
      ring

/-- The covector is forced as well: `y = D (m + 1) * u 0`. -/
theorem forced_covector {a : ℤ} {m : ℕ} {u : ℕ → ℚ} {y : ℚ}
    (h : ∀ i ≤ m, action a m u i = if i = m then y else 0) : y = D a (m + 1) * u 0 := by
  have e := h m le_rfl
  simp only [action, lt_irrefl, if_false, if_true, sub_zero] at e
  rw [← e, forced h m le_rfl]
  cases m with
  | zero => simp [D_zero, D_one]
  | succ j =>
    rw [if_neg (by omega), show j + 1 - 1 = j by omega, forced h j (by omega), D_succ_succ]
    push_cast
    ring

/-- The energy telescopes to `y * u m`. -/
theorem energy_eq {a : ℚ} {m : ℕ} {u : ℕ → ℚ} {y : ℚ}
    (h : ∀ i ≤ m, action a m u i = if i = m then y else 0) : energy a m u = y * u m := by
  unfold energy
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, h m le_rfl, if_pos rfl, mul_comm]
  intro i hi
  rw [h i (by simp at hi; omega), if_neg (by simp at hi; omega), mul_zero]

/-- The height of a rational: the larger of its numerator magnitude and denominator. -/
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

/-- A nonzero rational and a natural-number multiple of it have height product at least
the multiplier. -/
theorem height_product {q : ℚ} {k : ℕ} (hq : q ≠ 0) : k ≤ height q * height (k * q) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  set r : ℚ := k * q with hr
  have num : (r.num : ℚ) * q.den = k * q.num * r.den := by
    have e1 := Rat.num_div_den q
    have e2 := Rat.num_div_den r
    have dq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have dr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [← e1, ← e2] at hr
    field_simp at hr
    linear_combination hr
  have num' : r.num * (q.den : ℤ) = k * q.num * r.den := by exact_mod_cast num
  have qn : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
  have key : k * q.num.natAbs * r.den = r.num.natAbs * q.den := by
    have := congrArg Int.natAbs num'
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    linarith
  have h1 : k ≤ k * q.num.natAbs * r.den :=
    Nat.le_mul_of_pos_right _ r.den_pos |>.trans' (Nat.le_mul_of_pos_right _ qn)
  have h2 : r.num.natAbs * q.den ≤ height r * height q :=
    Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  rw [mul_comm (height q)]
  omega

/-- When `D m > 0`, every exact witness has an entry pair of height product at least `D m`. -/
theorem witness_height {a : ℤ} {m : ℕ} {budget : ℚ} {u : ℕ → ℚ} {y : ℚ}
    (h : Excludes a m budget u y) (pos : 0 < D a m) :
    (D a m).toNat ≤ height (u 0) * height (u m) := by
  obtain ⟨eq, strict⟩ := h
  have u0 : u 0 ≠ 0 := by
    intro z
    rw [energy_eq eq, forced_covector eq, z] at strict
    simp at strict
  have := height_product (k := (D a m).toNat) u0
  rwa [show (((D a m).toNat : ℕ) : ℚ) * u 0 = u m by
    rw [forced eq m le_rfl]; congr 1; exact_mod_cast Int.toNat_of_nonneg pos.le] at this

/-- The integer witness `u k = D k`, `y = D (m + 1)` excludes budget `1` whenever `D m > 0`
and the minors increase. -/
theorem exclusion_exists {a : ℤ} {m : ℕ} (hpos : 0 < D a m) (inc : D a m < D a (m + 1)) :
    Excludes a m 1 (fun k => D a k) (D a (m + 1)) := by
  have eqs : ∀ i ≤ m, action a m (fun k => (D a k : ℚ)) i =
      if i = m then (D a (m + 1) : ℚ) else 0 := by
    intro i hi
    unfold action
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · by_cases hm : m = 0
      · subst hm; simp [D_zero, D_one]
      · have d1 : (D a 1 : ℚ) = a := by rw [D_one]
        simp only [if_true, show 0 < m by omega, if_neg (Ne.symm hm), D_zero, d1]
        push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases him : j + 1 = m
      · subst him
        simp only [if_neg (show j + 1 ≠ 0 by omega), lt_irrefl, if_false, if_true,
          show j + 1 - 1 = j by omega, D_succ_succ]
        push_cast; ring
      · simp only [if_neg (show j + 1 ≠ 0 by omega), show j + 1 < m by omega, if_true, if_neg him,
          show j + 1 - 1 = j by omega, D_succ_succ]
        push_cast; ring
  refine ⟨eqs, ?_⟩
  rw [energy_eq eqs, one_mul]
  have p : (0 : ℚ) < D a m := by exact_mod_cast hpos
  have i : (D a m : ℚ) < D a (m + 1) := by exact_mod_cast inc
  nlinarith

/-- A value `n / d` has height at most any common bound of `|n|` and `d`. With `B = 2^127`
this bounds every valid `i128` word; with `B = 2^64 - 1` every wire word. -/
theorem height_div_le {n d : ℤ} {B : ℕ} (hn : n.natAbs ≤ B) (hd : 0 < d) (hdB : d.natAbs ≤ B) :
    height ((n : ℚ) / d) ≤ B := by
  rw [← Rat.divInt_eq_div]
  unfold height
  apply max_le
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0)
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd.ne'))).trans hn
  · have dvd := Int.natCast_dvd.mp (Rat.den_dvd n d)
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd.ne') dvd).trans hdB

/-- The size 9 instance: `D_8 > 2^254` and the minors increase. -/
theorem size_nine : 2 ^ 254 < D (2 ^ 32) 8 ∧ D (2 ^ 32) 8 < D (2 ^ 32) 9 := by decide +kernel

/-- The size 6 instance: `D_5 > (2^64 - 1)^2` and the minors increase. -/
theorem size_six : (2 ^ 64 - 1) ^ 2 < D (2 ^ 32) 5 ∧ D (2 ^ 32) 5 < D (2 ^ 32) 6 := by
  decide +kernel

/-- R7 corollary refuted at `i128` width. The exclusion with budget `1` is exactly true, and
no witness has both forced entries of height at most `2^127`. -/
theorem no_i128_witness :
    Excludes (2 ^ 32) 8 1 (fun k => D (2 ^ 32) k) (D (2 ^ 32) 9) ∧
      ∀ (budget : ℚ) (u : ℕ → ℚ) (y : ℚ), Excludes (2 ^ 32) 8 budget u y →
        ¬ (height (u 0) ≤ 2 ^ 127 ∧ height (u 8) ≤ 2 ^ 127) := by
  obtain ⟨big, inc⟩ := size_nine
  have pos : 0 < D (2 ^ 32) 8 := lt_trans (by norm_num) big
  refine ⟨by exact_mod_cast exclusion_exists (m := 8) pos inc, ?_⟩
  rintro budget u y h ⟨h0, h8⟩
  have w := witness_height (a := 2 ^ 32) h pos
  have : height (u 0) * height (u 8) ≤ 2 ^ 127 * 2 ^ 127 := Nat.mul_le_mul h0 h8
  have : (D (2 ^ 32) 8).toNat ≤ 2 ^ 254 := by omega
  omega

/-- R7 corollary refuted at wire width. The exclusion with budget `1` is exactly true, and no
witness has both forced entries of height at most `2^64 - 1`. -/
theorem no_wire_witness :
    Excludes (2 ^ 32) 5 1 (fun k => D (2 ^ 32) k) (D (2 ^ 32) 6) ∧
      ∀ (budget : ℚ) (u : ℕ → ℚ) (y : ℚ), Excludes (2 ^ 32) 5 budget u y →
        ¬ (height (u 0) ≤ 2 ^ 64 - 1 ∧ height (u 5) ≤ 2 ^ 64 - 1) := by
  obtain ⟨big, inc⟩ := size_six
  have pos : 0 < D (2 ^ 32) 5 := lt_trans (by norm_num) big
  refine ⟨by exact_mod_cast exclusion_exists (m := 5) pos inc, ?_⟩
  rintro budget u y h ⟨h0, h5⟩
  have w := witness_height (a := 2 ^ 32) h pos
  have : height (u 0) * height (u 5) ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul h0 h5
  have : (D (2 ^ 32) 5).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by omega
  omega

end Max.CheckedRefinementScaling

/-- info: 'Max.CheckedRefinementScaling.premises_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.premises_smul

/-- info: 'Max.CheckedRefinementScaling.premises_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.premises_zero

/-- info: 'Max.CheckedRefinementScaling.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.forced

/-- info: 'Max.CheckedRefinementScaling.forced_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.forced_covector

/-- info: 'Max.CheckedRefinementScaling.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.energy_eq

/-- info: 'Max.CheckedRefinementScaling.height_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.height_product

/-- info: 'Max.CheckedRefinementScaling.witness_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.witness_height

/-- info: 'Max.CheckedRefinementScaling.exclusion_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.exclusion_exists

/-- info: 'Max.CheckedRefinementScaling.height_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.height_div_le

/-- info: 'Max.CheckedRefinementScaling.size_nine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.size_nine

/-- info: 'Max.CheckedRefinementScaling.size_six' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.size_six

/-- info: 'Max.CheckedRefinementScaling.no_i128_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.no_i128_witness

/-- info: 'Max.CheckedRefinementScaling.no_wire_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementScaling.no_wire_witness
