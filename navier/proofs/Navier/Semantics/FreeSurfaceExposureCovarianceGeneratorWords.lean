import Navier.Semantics.FreeSurfaceExposureCovarianceGenerators

/-! The bounded-integer form of the generator checks. Box, multiplier and endpoint words are
numerators over `2^q`, witness words numerators over `2^r`, `q ≤ 2r`; the tolerance stays a real
`eps` (a tolerance word `e` over `2^q` is `eps = e / 2^q`, and `verdict_div` lets the rule compare
numerators). The checker forms `P = C Cᵀ` and the box of `M±` in integers, multiplies the box by
`2^(2r-q)` and checks each row. A passing integer check implies the real check of the meaning
(`lowerChecks_of_int`, `upperChecks_of_int`), so a decision on words that does not reject is the
decision on their meaning, and its soundness applies. At most six generators are admitted, and
every row of an admitted input fits `i128` (`admitted_rows_fit`). -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set Matrix
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### The verdict is invariant under a common positive scale -/

/-- For `D > 0` the rule is invariant under a common scale, so it may compare words. -/
theorem verdict_div {L U eps D : ℝ} (hD : 0 < D) :
    verdict (L / D) (U / D) (eps / D) = verdict L U eps := by
  have h1 : ∀ x y : ℝ, x / D < y / D ↔ x < y := fun x y => div_lt_div_iff_of_pos_right hD
  have h2 : ∀ x y : ℝ, x / D ≤ y / D ↔ x ≤ y := fun x y => div_le_div_iff_of_pos_right hD
  have h3 : ∀ x : ℝ, -(x / D) = -x / D := fun x => (neg_div D x).symm
  have h0 : ∀ x : ℝ, x / D < 0 ↔ x < 0 := fun x => by rw [div_lt_iff₀ hD, zero_mul]
  simp only [verdict, h3, h1, h2, h0]

/-! ### Scaled integer matrices and the integer row check -/

section Scaled

variable {ι κ : Type*}

/-- Integer words read over `2^q`. -/
def scaled (q : ℕ) (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := Matrix.of fun i j => (A i j : ℝ) / 2 ^ q

variable [Fintype ι] [Fintype κ]

/-- The bounded-integer weighted row check. `lo`, `hi` are the box words of a matrix over `2^q`,
`C` the witness over `2^r`, `d` the weights, and `s = 2^(2r-q)` the shift to the scale `2^(2r)`
of `C Cᵀ`. In row `i`: `Σ_(j ≠ i) d j max (hi s - P) (P - lo s) ≤ d i (lo i i s - P i i)`. -/
def IntBoxDominant [DecidableEq ι] (s : ℤ) (d : ι → ℤ) (lo hi : Matrix ι ι ℤ)
    (C : Matrix ι κ ℤ) : Prop :=
  ∀ i, ∑ j, (if j = i then 0 else
    d j * max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)) ≤
      d i * (lo i i * s - (C * Cᵀ) i i)

omit [Fintype ι] in
theorem scaled_factor (r : ℕ) (C : Matrix ι κ ℤ) (a b : ι) :
    (scaled r C * (scaled r C)ᵀ) a b = ((C * Cᵀ) a b : ℝ) / 2 ^ (2 * r) := by
  simp only [scaled, mul_apply, transpose_apply, of_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul']
  field_simp

/-- For `q ≤ 2r`, a passing integer row check implies the real weighted box check of the scaled
words; the weights are cast unscaled (the test is homogeneous in the weights). -/
theorem boxDominant_of_int [DecidableEq ι] {q r : ℕ} (hqr : q ≤ 2 * r) {d : ι → ℤ}
    {lo hi : Matrix ι ι ℤ} {C : Matrix ι κ ℤ} (check : IntBoxDominant (2 ^ (2 * r - q)) d lo hi C) :
    BoxDominant (fun i => (d i : ℝ)) (scaled q lo) (scaled q hi) (scaled r C * (scaled r C)ᵀ) := by
  intro i
  have hD : (0 : ℝ) < 2 ^ (2 * r) := by positivity
  have hs : (2 : ℝ) ^ (2 * r - q) * 2 ^ q = 2 ^ (2 * r) := by
    rw [← pow_add, Nat.sub_add_cancel hqr]
  have hsc : ∀ (A : Matrix ι ι ℤ) (a b : ι),
      scaled q A a b = ((A a b * 2 ^ (2 * r - q) : ℤ) : ℝ) / 2 ^ (2 * r) := by
    intro A a b
    simp only [scaled, of_apply]
    push_cast
    rw [← hs]
    field_simp
  have hterm : ∀ j, (if j = i then (0 : ℝ) else (d j : ℝ) *
      max (scaled q hi i j - (scaled r C * (scaled r C)ᵀ) i j)
        ((scaled r C * (scaled r C)ᵀ) i j - scaled q lo i j)) =
      ((if j = i then 0 else d j * max (hi i j * 2 ^ (2 * r - q) - (C * Cᵀ) i j)
        ((C * Cᵀ) i j - lo i j * 2 ^ (2 * r - q)) : ℤ) : ℝ) / 2 ^ (2 * r) := by
    intro j
    split_ifs
    · simp
    · rw [hsc, hsc, scaled_factor, div_sub_div_same, div_sub_div_same, max_div_div_right hD.le,
        ← mul_div_assoc]
      push_cast
      rfl
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div, hsc, scaled_factor,
    div_sub_div_same, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hD.le
  dsimp only
  exact_mod_cast check i

/-- Box form as the bounded-integer checker evaluates it: box words `lo`, `hi` over `2^q`,
witness words `C` over `2^r`, `q ≤ 2r`, integer weights `d > 0`. If the integer row check passes,
every symmetric real `M` in the box is positive semidefinite. -/
theorem posSemidef_of_int_box [DecidableEq ι] {q r : ℕ} (hqr : q ≤ 2 * r) {M : Matrix ι ι ℝ}
    {d : ι → ℤ} {lo hi : Matrix ι ι ℤ} (C : Matrix ι κ ℤ) (hd : ∀ i, 0 < d i) (symm : Mᵀ = M)
    (hlo : ∀ i j, (lo i j : ℝ) / 2 ^ q ≤ M i j) (hhi : ∀ i j, M i j ≤ (hi i j : ℝ) / 2 ^ q)
    (check : IntBoxDominant (2 ^ (2 * r - q)) d lo hi C) : M.PosSemidef :=
  posSemidef_of_box (scaled r C) (fun i => Int.cast_pos.mpr (hd i)) symm hlo hhi
    (boxDominant_of_int hqr check)

/-- Lowering the factor guard to `2^33` loses no passing witness: on an ordered box with `s ≥ 0`
and `d ≥ 0`, a row passing with `d i > 0` has `C i k² ≤ lo i i s`, so `|C i k| < 2^33` once
`|lo i i| < 3 · 2^62` and `s ≤ 2`. -/
theorem passing_row_factor_lt [DecidableEq ι] {s : ℤ} {d : ι → ℤ} {lo hi : Matrix ι ι ℤ}
    {C : Matrix ι κ ℤ} (hs : 0 ≤ s ∧ s ≤ 2) (hd : ∀ j, 0 ≤ d j) (hord : ∀ i j, lo i j ≤ hi i j)
    (check : IntBoxDominant s d lo hi C) {i : ι} (hdi : 0 < d i) (hlo : |lo i i| < 3 * 2 ^ 62)
    (k : κ) : |C i k| < 2 ^ 33 := by
  have hspread : ∀ j, 0 ≤ (if j = i then 0 else
      d j * max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)) := by
    intro j
    split_ifs
    · exact le_rfl
    · refine mul_nonneg (hd j) ?_
      have h1 : 0 ≤ (hi i j - lo i j) * s := mul_nonneg (by linarith [hord i j]) hs.1
      rcases le_total (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  have hrow := (Finset.sum_nonneg fun j _ => hspread j).trans (check i)
  have hP : (C * Cᵀ) i i ≤ lo i i * s := by
    by_contra h
    push Not at h
    nlinarith
  have hPi : (C * Cᵀ) i i = ∑ k, C i k * C i k := by simp [mul_apply]
  have hk : C i k * C i k ≤ (C * Cᵀ) i i := by
    rw [hPi]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (C i k)) (Finset.mem_univ k)
  have hl := (abs_lt.mp hlo).2
  have hsq : |C i k| ^ 2 < (2 ^ 33) ^ 2 := by
    rw [sq_abs]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

end Scaled

/-! ### Generator words -/

/-- Data words over `2^q`. -/
structure GeneratorWords (ι : Type*) where
  gramLo : Matrix ι ι ℤ
  gramHi : Matrix ι ι ℤ
  linearLo : ι → ℤ
  linearHi : ι → ℤ
  constantLo : ℤ
  constantHi : ℤ

/-- Side words: multiplier and endpoint over `2^q`, weights unscaled, witness over `2^r`. -/
structure SideWords (ι : Type*) where
  multiplier : ℤ
  endpoint : ℤ
  weights : Option ι → ℤ
  witness : Matrix (Option ι) (Option ι) ℤ

section Words

variable {ι : Type*}

def GeneratorWords.meaning (q : ℕ) (W : GeneratorWords ι) : GeneratorBox ι where
  gramLo := scaled q W.gramLo
  gramHi := scaled q W.gramHi
  linearLo i := (W.linearLo i : ℝ) / 2 ^ q
  linearHi i := (W.linearHi i : ℝ) / 2 ^ q
  constantLo := (W.constantLo : ℝ) / 2 ^ q
  constantHi := (W.constantHi : ℝ) / 2 ^ q

def SideWords.meaning (q r : ℕ) (S : SideWords ι) : GeneratorSide ι where
  multiplier := (S.multiplier : ℝ) / 2 ^ q
  endpoint := (S.endpoint : ℝ) / 2 ^ q
  weights a := (S.weights a : ℝ)
  witness := scaled r S.witness

/-- The data words hold no symmetric datum. -/
def GeneratorWords.Empty (W : GeneratorWords ι) : Prop :=
  (∃ i j, W.gramHi i j < W.gramLo i j ∨ W.gramHi j i < W.gramLo i j) ∨
    (∃ i, W.linearHi i < W.linearLo i) ∨ W.constantHi < W.constantLo

theorem GeneratorWords.meaning_empty_iff (q : ℕ) (W : GeneratorWords ι) :
    (W.meaning q).Empty ↔ W.Empty := by
  have h : ∀ x y : ℤ, (x : ℝ) / 2 ^ q < (y : ℝ) / 2 ^ q ↔ x < y := fun x y => by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    exact Int.cast_lt
  simp only [GeneratorBox.Empty, GeneratorWords.Empty, GeneratorWords.meaning, scaled, of_apply,
    h]

/-- `min_(G ∈ [a, b]) G²` on words. -/
def intSquareLower (a b : ℤ) : ℤ := if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2)

theorem squareLower_div (a b : ℤ) (q : ℕ) :
    squareLower ((a : ℝ) / 2 ^ q) ((b : ℝ) / 2 ^ q) = (intSquareLower a b : ℝ) / (2 ^ q) ^ 2 := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  have h1 : (a : ℝ) / 2 ^ q ≤ 0 ↔ a ≤ 0 := by
    rw [div_le_iff₀ hD, zero_mul]
    exact Int.cast_nonpos
  have h2 : 0 ≤ (b : ℝ) / 2 ^ q ↔ 0 ≤ b := by
    rw [le_div_iff₀ hD, zero_mul]
    norm_cast
  have hc := and_congr h1 h2
  unfold squareLower intSquareLower
  by_cases h : a ≤ 0 ∧ 0 ≤ b
  · rw [if_pos (hc.mpr h), if_pos h]
    simp
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, div_pow, div_pow,
      min_div_div_right (by positivity)]
    push_cast
    rfl

/-- The data words hold no Gram matrix: a negative diagonal upper word, or a `2 × 2` minor
missing Cauchy-Schwarz, `hi i i · hi j j < min_(G ∈ [lo i j, hi i j]) G²`. The integer form of
`GeneratorBox.Inconsistent` (`meaning_inconsistent_iff`), and like it a one-way relaxation. -/
def GeneratorWords.Inconsistent (W : GeneratorWords ι) : Prop :=
  (∃ i, W.gramHi i i < 0) ∨
    ∃ i j, i ≠ j ∧ W.gramHi i i * W.gramHi j j < intSquareLower (W.gramLo i j) (W.gramHi i j)

theorem GeneratorWords.meaning_inconsistent_iff (q : ℕ) (W : GeneratorWords ι) :
    (W.meaning q).Inconsistent ↔ W.Inconsistent := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  have h0 : ∀ x : ℤ, (x : ℝ) / 2 ^ q < 0 ↔ x < 0 := fun x => by
    rw [div_lt_iff₀ hD, zero_mul]
    exact Int.cast_lt_zero
  have h2 : ∀ x y z : ℤ, (x : ℝ) / 2 ^ q * ((y : ℝ) / 2 ^ q) < (z : ℝ) / (2 ^ q) ^ 2 ↔
      x * y < z := fun x y z => by
    rw [div_mul_div_comm, ← sq, div_lt_div_iff_of_pos_right (by positivity)]
    norm_cast
  simp only [GeneratorBox.Inconsistent, GeneratorWords.Inconsistent, GeneratorWords.meaning,
    scaled, of_apply, squareLower_div, h0, h2]

/-- Admitted precision: `q ≤ 62` and `r = ⌈q/2⌉`, so the shift `2^(2r-q)` is `1` or `2`. -/
def Precision (q r : ℕ) : Prop := q ≤ 62 ∧ q ≤ 2 * r ∧ 2 * r ≤ q + 1

/-- Admitted data words: every word below `2^62` in magnitude. -/
def GeneratorWords.Admitted (W : GeneratorWords ι) : Prop :=
  (∀ i j, |W.gramLo i j| < 2 ^ 62 ∧ |W.gramHi i j| < 2 ^ 62) ∧
    (∀ i, |W.linearLo i| < 2 ^ 62 ∧ |W.linearHi i| < 2 ^ 62) ∧
    |W.constantLo| < 2 ^ 62 ∧ |W.constantHi| < 2 ^ 62

/-- Admitted side words: multiplier and endpoint below `2^62`, weights below `2^55` (all in
magnitude; positivity of the weights is part of the check), factor words below `2^33`. -/
def SideWords.Admitted (S : SideWords ι) : Prop :=
  |S.multiplier| < 2 ^ 62 ∧ |S.endpoint| < 2 ^ 62 ∧ (∀ a, |S.weights a| < 2 ^ 55) ∧
    ∀ a b, |S.witness a b| < 2 ^ 33

variable [Fintype ι] [DecidableEq ι]

/-- Integer lower check: `λ ≥ 0`, every weight at least one, and the `M₋` box words pass the
weighted row check. -/
def IntLowerChecks (q r : ℕ) (W : GeneratorWords ι) (S : SideWords ι) : Prop :=
  0 ≤ S.multiplier ∧ (∀ a, 0 < S.weights a) ∧ IntBoxDominant (2 ^ (2 * r - q)) S.weights
    (augLower W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint)
    (augLower W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint) S.witness

/-- Integer upper check: `μ ≥ 0`, every weight at least one, and the `M₊` box words pass the
weighted row check. -/
def IntUpperChecks (q r : ℕ) (W : GeneratorWords ι) (S : SideWords ι) : Prop :=
  0 ≤ S.multiplier ∧ (∀ a, 0 < S.weights a) ∧ IntBoxDominant (2 ^ (2 * r - q)) S.weights
    (augUpper W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint)
    (augUpper W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint) S.witness

omit [Fintype ι] in
theorem scaled_augLower (q : ℕ) (Q : Matrix ι ι ℤ) (g : ι → ℤ) (c0 lam L : ℤ) :
    scaled q (augLower Q g c0 lam L) =
      augLower (scaled q Q) (fun i => (g i : ℝ) / 2 ^ q) ((c0 : ℝ) / 2 ^ q) ((lam : ℝ) / 2 ^ q)
        ((L : ℝ) / 2 ^ q) := by
  ext a b
  rcases a with _ | i <;> rcases b with _ | j
  · simp only [scaled, of_apply, augLower, bordered_none_none]
    push_cast
    ring
  · simp only [scaled, of_apply, augLower, bordered_none_some]
  · simp only [scaled, of_apply, augLower, bordered_some_none]
  · simp only [scaled, of_apply, augLower, bordered_some_some, Matrix.add_apply, diagonal_apply]
    split_ifs <;> push_cast <;> ring

omit [Fintype ι] in
theorem scaled_augUpper (q : ℕ) (Q : Matrix ι ι ℤ) (g : ι → ℤ) (c0 μ U : ℤ) :
    scaled q (augUpper Q g c0 μ U) =
      augUpper (scaled q Q) (fun i => (g i : ℝ) / 2 ^ q) ((c0 : ℝ) / 2 ^ q) ((μ : ℝ) / 2 ^ q)
        ((U : ℝ) / 2 ^ q) := by
  ext a b
  rcases a with _ | i <;> rcases b with _ | j
  · simp only [scaled, of_apply, augUpper, bordered_none_none]
    push_cast
    ring
  · simp only [scaled, of_apply, augUpper, bordered_none_some, Pi.neg_apply]
    push_cast
    ring
  · simp only [scaled, of_apply, augUpper, bordered_some_none, Pi.neg_apply]
    push_cast
    ring
  · simp only [scaled, of_apply, augUpper, bordered_some_some, Matrix.sub_apply, diagonal_apply]
    split_ifs <;> push_cast <;> ring

variable {q r : ℕ} {W : GeneratorWords ι} {S lower upper : SideWords ι}

theorem lowerChecks_of_int (hqr : q ≤ 2 * r) (h : IntLowerChecks q r W S) :
    LowerChecks (W.meaning q) (S.meaning q r) := by
  refine ⟨div_nonneg (by exact_mod_cast h.1) (by positivity),
    fun a => Int.cast_pos.mpr (h.2.1 a), ?_⟩
  have hb := boxDominant_of_int hqr h.2.2
  rw [scaled_augLower, scaled_augLower] at hb
  exact hb

theorem upperChecks_of_int (hqr : q ≤ 2 * r) (h : IntUpperChecks q r W S) :
    UpperChecks (W.meaning q) (S.meaning q r) := by
  refine ⟨div_nonneg (by exact_mod_cast h.1) (by positivity),
    fun a => Int.cast_pos.mpr (h.2.1 a), ?_⟩
  have hb := boxDominant_of_int hqr h.2.2
  rw [scaled_augUpper, scaled_augUpper] at hb
  exact hb

/-- The kernel's decision on words: rejects an unadmitted precision, more than six generators,
words outside the admitted ranges, empty or inconsistent data words, and failed integer checks
(a weight below one among them), then applies the rule to `[L, U]` read over `2^q`. -/
def generatorWordsDecision (q r : ℕ) (W : GeneratorWords ι) (lower upper : SideWords ι)
    (eps : ℝ) : Verdict :=
  open Classical in
  if ¬ Precision q r ∨ 6 < Fintype.card ι ∨ ¬ W.Admitted ∨ ¬ lower.Admitted ∨ ¬ upper.Admitted ∨
      W.Empty ∨ W.Inconsistent ∨ ¬ IntLowerChecks q r W lower ∨ ¬ IntUpperChecks q r W upper then
    .rejected
  else verdict ((lower.endpoint : ℝ) / 2 ^ q) ((upper.endpoint : ℝ) / 2 ^ q) eps

variable {eps : ℝ}

theorem generatorWordsDecision_guard (h : generatorWordsDecision q r W lower upper eps ≠ .rejected) :
    Precision q r ∧ Fintype.card ι ≤ 6 ∧ W.Admitted ∧ lower.Admitted ∧ upper.Admitted ∧
      ¬ W.Empty ∧ ¬ W.Inconsistent ∧ IntLowerChecks q r W lower ∧ IntUpperChecks q r W upper := by
  unfold generatorWordsDecision at h
  split_ifs at h with h1
  · exact absurd rfl h
  · push Not at h1
    exact h1

/-- More than six generators are rejected: the `i128` width (`admitted_rows_fit`) is proved for
at most seven rows. -/
theorem generatorWordsDecision_rejects_dimension (h : 6 < Fintype.card ι) :
    generatorWordsDecision q r W lower upper eps = .rejected := by
  unfold generatorWordsDecision
  rw [if_pos (Or.inr (Or.inl h))]

/-- A decision on words that does not reject equals the decision on their meaning. -/
theorem generatorWordsDecision_eq_meaning
    (h : generatorWordsDecision q r W lower upper eps ≠ .rejected) :
    generatorWordsDecision q r W lower upper eps =
      generatorDecision (W.meaning q) (lower.meaning q r) (upper.meaning q r) eps := by
  obtain ⟨hp, hn, hW, hlA, huA, hne, hin, hl, hu⟩ := generatorWordsDecision_guard h
  unfold generatorWordsDecision generatorDecision
  rw [if_neg (by push Not; exact ⟨hp, hn, hW, hlA, huA, hne, hin, hl, hu⟩), if_neg (by
    push Not
    exact ⟨fun h' => hne ((W.meaning_empty_iff q).mp h'),
      fun h' => hin ((W.meaning_inconsistent_iff q).mp h'), lowerChecks_of_int hp.2.1 hl,
      upperChecks_of_int hp.2.1 hu⟩)]
  rfl

theorem generatorWordsDecision_accept_sound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorWordsDecision q r W lower upper eps = .accept)
    {a b0 : F} {φ : ι → F}
    (hbox : (W.meaning q).Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ)
      (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2))
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    |‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2| ≤ eps := by
  rw [generatorWordsDecision_eq_meaning (by rw [h]; decide)] at h
  exact generatorDecision_fields_accept_sound h hbox hz

theorem generatorWordsDecision_violation_sound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorWordsDecision q r W lower upper eps = .violation)
    {a b0 : F} {φ : ι → F}
    (hbox : (W.meaning q).Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ)
      (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2))
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    eps < |‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2| := by
  rw [generatorWordsDecision_eq_meaning (by rw [h]; decide)] at h
  exact generatorDecision_fields_violation_sound h hbox hz

/-- With `eps ≥ 0`, an admitted precision, at most six generators, admitted words and passing
integer checks, rejection means that the words hold no Gram-like datum. -/
theorem generatorWordsDecision_rejected (h : generatorWordsDecision q r W lower upper eps = .rejected)
    (he : 0 ≤ eps) (hp : Precision q r) (hn : Fintype.card ι ≤ 6) (hW : W.Admitted)
    (hlA : lower.Admitted) (huA : upper.Admitted) (hl : IntLowerChecks q r W lower)
    (hu : IntUpperChecks q r W upper) :
    ¬ ∃ Q g c0, GramLike Q ∧ (W.meaning q).Encloses Q g c0 := by
  rintro ⟨Q, g, c0, hQ, hbox⟩
  have hne : ¬ W.Empty := fun h' =>
    GeneratorBox.not_empty_of_datum hQ.1 hbox ((W.meaning_empty_iff q).mpr h')
  have hin : ¬ W.Inconsistent := fun h' =>
    GeneratorBox.not_inconsistent_of_gramLike hQ hbox ((W.meaning_inconsistent_iff q).mpr h')
  have hmem := generator_mem (lowerChecks_of_int hp.2.1 hl) (upperChecks_of_int hp.2.1 hu) hQ.1
    hbox (z := 0) (by simp)
  unfold generatorWordsDecision at h
  rw [if_neg (by push Not; exact ⟨hp, hn, hW, hlA, huA, hne, hin, hl, hu⟩)] at h
  rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h2 | h2
  · exact absurd (hmem.1.trans hmem.2) (not_le.mpr h2)
  · linarith

/-- The same for sources, under the same premises: no generator class has its terms in the
words' meaning. -/
theorem generatorWordsDecision_rejected_fields {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorWordsDecision q r W lower upper eps = .rejected)
    (he : 0 ≤ eps) (hp : Precision q r) (hn : Fintype.card ι ≤ 6) (hW : W.Admitted)
    (hlA : lower.Admitted) (huA : upper.Admitted) (hl : IntLowerChecks q r W lower)
    (hu : IntUpperChecks q r W upper) :
    ¬ ∃ (a b0 : F) (φ : ι → F), (W.meaning q).Encloses (generatorGram φ)
      (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2) := by
  rintro ⟨a, b0, φ, hbox⟩
  exact generatorWordsDecision_rejected h he hp hn hW hlA huA hl hu
    ⟨_, _, _, generatorGram_gramLike φ, hbox⟩

theorem generatorWordsDecision_nonempty
    (h : generatorWordsDecision q r W lower upper eps ≠ .rejected) :
    ∃ Q g c0, Qᵀ = Q ∧ (W.meaning q).Encloses Q g c0 ∧
      genQuad Q g c0 0 ∈ Icc ((lower.endpoint : ℝ) / 2 ^ q) ((upper.endpoint : ℝ) / 2 ^ q) := by
  rw [generatorWordsDecision_eq_meaning h] at h
  exact generatorDecision_nonempty h

/-- H40 on words: a centered datum in the words excludes a violation. -/
theorem generatorWordsDecision_centered_ne_violation {Q : Matrix ι ι ℝ} {g : ι → ℝ}
    (hQ : Qᵀ = Q) (hbox : (W.meaning q).Encloses Q g 0) :
    generatorWordsDecision q r W lower upper eps ≠ .violation := by
  intro h
  rw [generatorWordsDecision_eq_meaning (by rw [h]; decide)] at h
  exact generatorDecision_centered_ne_violation hQ hbox h

end Words

/-! ### Word ranges and the `i128` width of the row test -/

section Width

variable {ι : Type*} [DecidableEq ι] {W : GeneratorWords ι} {S : SideWords ι}

theorem abs_three_lt {x y z : ℤ} (hx : |x| < 2 ^ 62) (hy : |y| < 2 ^ 62) (hz : |z| < 2 ^ 62) :
    |x - y| < 2 ^ 63 ∧ |x - y - z| < 3 * 2 ^ 62 := by
  have := abs_lt.mp hx
  have := abs_lt.mp hy
  have := abs_lt.mp hz
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Admitted data words, with multiplier and endpoint words below `2^62`, bound every entry of
both `M₊` box ends: off-diagonal below `2^62`, diagonal below `3 · 2^62`. The corner
`U - c₀ - μ` is formed as `(U - c₀) - μ`; both partial differences `U - c₀` are below `2^63`. -/
theorem augUpper_word_bounds (hW : W.Admitted) (hm : |S.multiplier| < 2 ^ 62)
    (he : |S.endpoint| < 2 ^ 62) :
    (∀ a b, a ≠ b →
      |augUpper W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint a b| < 2 ^ 62 ∧
      |augUpper W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint a b| < 2 ^ 62) ∧
    (∀ a, |augUpper W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint a a| < 3 * 2 ^ 62 ∧
      |augUpper W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint a a| < 3 * 2 ^ 62) ∧
    |S.endpoint - W.constantHi| < 2 ^ 63 ∧ |S.endpoint - W.constantLo| < 2 ^ 63 := by
  obtain ⟨hg, hl, hc1, hc2⟩ := hW
  have hdiag : ∀ x : ℤ, |x| < 2 ^ 62 → |S.multiplier - x| < 3 * 2 ^ 62 := fun x hx => by
    have := abs_lt.mp hm
    have := abs_lt.mp hx
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun a b hab => ?_, fun a => ?_, (abs_three_lt he hc2 hm).1, (abs_three_lt he hc1 hm).1⟩
  · rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · simp only [augUpper, bordered_none_some, Pi.neg_apply, abs_neg]
      exact ⟨(hl j).2, (hl j).1⟩
    · simp only [augUpper, bordered_some_none, Pi.neg_apply, abs_neg]
      exact ⟨(hl i).2, (hl i).1⟩
    · have hij : i ≠ j := fun h => hab (h ▸ rfl)
      simp only [augUpper, bordered_some_some, Matrix.sub_apply, diagonal_apply_ne _ hij,
        zero_sub, abs_neg]
      exact ⟨(hg i j).2, (hg i j).1⟩
  · rcases a with _ | i
    · simp only [augUpper, bordered_none_none]
      exact ⟨(abs_three_lt he hc2 hm).2, (abs_three_lt he hc1 hm).2⟩
    · simp only [augUpper, bordered_some_some, Matrix.sub_apply, diagonal_apply_eq]
      exact ⟨hdiag _ (hg i i).2, hdiag _ (hg i i).1⟩

/-- Admitted data words, with multiplier and endpoint words below `2^62`, bound every entry of
both `M₋` box ends: off-diagonal below `2^62`, diagonal below `3 · 2^62`. The corner
`c₀ - λ - L` is formed as `(c₀ - λ) - L`; both partial differences `c₀ - λ` are below `2^63`. -/
theorem augLower_word_bounds (hW : W.Admitted) (hm : |S.multiplier| < 2 ^ 62)
    (he : |S.endpoint| < 2 ^ 62) :
    (∀ a b, a ≠ b →
      |augLower W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint a b| < 2 ^ 62 ∧
      |augLower W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint a b| < 2 ^ 62) ∧
    (∀ a, |augLower W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint a a| < 3 * 2 ^ 62 ∧
      |augLower W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint a a| < 3 * 2 ^ 62) ∧
    |W.constantLo - S.multiplier| < 2 ^ 63 ∧ |W.constantHi - S.multiplier| < 2 ^ 63 := by
  obtain ⟨hg, hl, hc1, hc2⟩ := hW
  have hdiag : ∀ x : ℤ, |x| < 2 ^ 62 → |x + S.multiplier| < 3 * 2 ^ 62 := fun x hx => by
    have := abs_lt.mp hm
    have := abs_lt.mp hx
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun a b hab => ?_, fun a => ?_, (abs_three_lt hc1 hm he).1, (abs_three_lt hc2 hm he).1⟩
  · rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · simp only [augLower, bordered_none_some]
      exact ⟨(hl j).1, (hl j).2⟩
    · simp only [augLower, bordered_some_none]
      exact ⟨(hl i).1, (hl i).2⟩
    · have hij : i ≠ j := fun h => hab (h ▸ rfl)
      simp only [augLower, bordered_some_some, Matrix.add_apply, diagonal_apply_ne _ hij, add_zero]
      exact ⟨(hg i j).1, (hg i j).2⟩
  · rcases a with _ | i
    · simp only [augLower, bordered_none_none]
      exact ⟨(abs_three_lt hc1 hm he).2, (abs_three_lt hc2 hm he).2⟩
    · simp only [augLower, bordered_some_some, Matrix.add_apply, diagonal_apply_eq]
      exact ⟨hdiag _ (hg i i).1, hdiag _ (hg i i).2⟩

/-- The `M₋` box words are ordered when the data words are not empty. -/
theorem augLower_words_ordered (hne : ¬ W.Empty) (lam L : ℤ) (a b : Option ι) :
    augLower W.gramLo W.linearLo W.constantLo lam L a b ≤
      augLower W.gramHi W.linearHi W.constantHi lam L a b := by
  simp only [GeneratorWords.Empty, not_or, not_exists, not_lt] at hne
  obtain ⟨hg, hl, hc⟩ := hne
  rcases a with _ | i <;> rcases b with _ | j
  · simp only [augLower, bordered_none_none]
    linarith
  · simp only [augLower, bordered_none_some]
    exact hl j
  · simp only [augLower, bordered_some_none]
    exact hl i
  · simp only [augLower, bordered_some_some, Matrix.add_apply]
    linarith [(hg i j).1]

/-- The `M₊` box words are ordered when the data words are not empty. -/
theorem augUpper_words_ordered (hne : ¬ W.Empty) (μ U : ℤ) (a b : Option ι) :
    augUpper W.gramHi W.linearHi W.constantHi μ U a b ≤
      augUpper W.gramLo W.linearLo W.constantLo μ U a b := by
  simp only [GeneratorWords.Empty, not_or, not_exists, not_lt] at hne
  obtain ⟨hg, hl, hc⟩ := hne
  rcases a with _ | i <;> rcases b with _ | j
  · simp only [augUpper, bordered_none_none]
    linarith
  · simp only [augUpper, bordered_none_some, Pi.neg_apply]
    linarith [hl j]
  · simp only [augUpper, bordered_some_none, Pi.neg_apply]
    linarith [hl i]
  · simp only [augUpper, bordered_some_some, Matrix.sub_apply]
    linarith [(hg i j).1]

end Width

/-! ### Every intermediate of a row -/

/-- Every intermediate of row `i` of `IntBoxDominant s d lo hi C` is below `B` in magnitude: each
partial sum of `P i j = Σ_k C i k C j k`, over any set of `k` (so each product); for `j ≠ i` the
products `hi i j s` and `lo i j s`, the two differences, their maximum and `d j` times it; each
partial sum over `j`; and `lo i i s`, the diagonal difference and `d i` times it. The two sides of
the final comparison are the full sum over `j` and the last of these. -/
def RowFits {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (B s : ℤ) (d : n → ℤ)
    (lo hi : Matrix n n ℤ) (C : Matrix n κ ℤ) (i : n) : Prop :=
  (∀ j (T : Finset κ), |∑ k ∈ T, C i k * C j k| < B) ∧
    (∀ j, j ≠ i → |hi i j * s| < B ∧ |lo i j * s| < B ∧
      |hi i j * s - (C * Cᵀ) i j| < B ∧ |(C * Cᵀ) i j - lo i j * s| < B ∧
      |max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)| < B ∧
      |d j * max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)| < B) ∧
    (∀ T : Finset n, |∑ j ∈ T, (if j = i then 0 else
      d j * max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s))| < B) ∧
    |lo i i * s| < B ∧ |lo i i * s - (C * Cᵀ) i i| < B ∧ |d i * (lo i i * s - (C * Cᵀ) i i)| < B

/-- With at most seven indices, a row has at most six off-diagonal terms. Helper. -/
theorem sum_off_le {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ 7) (i : n)
    {f : n → ℤ} {K : ℤ} (hK : 0 ≤ K) (hf : ∀ j, j ≠ i → f j ≤ K) :
    ∑ j, (if j = i then 0 else f j) ≤ 6 * K := by
  calc ∑ j, (if j = i then 0 else f j) ≤ ∑ j, (if j = i then (0 : ℤ) else K) :=
        Finset.sum_le_sum fun j _ => by
          split_ifs with h
          · exact le_rfl
          · exact hf j h
    _ = ((Fintype.card n - 1 : ℕ) : ℤ) * K := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i),
          nsmul_eq_mul, Finset.card_univ]
    _ ≤ 6 * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        have : Fintype.card n - 1 ≤ 6 := by omega
        exact_mod_cast this

/-- With at most seven factor columns and factor words below `2^33`, a row of `|C| |C|ᵀ` is at
most `7 (2^33 - 1)²`. Helper. -/
theorem factor_row_le {n κ : Type*} [Fintype κ] (hκ : Fintype.card κ ≤ 7) {C : Matrix n κ ℤ}
    (hC : ∀ i k, |C i k| < 2 ^ 33) (i j : n) :
    ∑ k, |C i k| * |C j k| ≤ 7 * (2 ^ 33 - 1) ^ 2 := by
  have hc : ∀ a k, |C a k| ≤ 2 ^ 33 - 1 := fun a k => by
    have := Int.lt_iff_add_one_le.mp (hC a k)
    linarith
  calc ∑ k, |C i k| * |C j k| ≤ ∑ _k : κ, ((2 : ℤ) ^ 33 - 1) ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [sq]
          exact mul_le_mul (hc i k) (hc j k) (abs_nonneg _) (by norm_num)
    _ = (Fintype.card κ : ℤ) * (2 ^ 33 - 1) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ 7 * (2 ^ 33 - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hκ) (by positivity)

/-- The width of one row from a bound `N (2^33 - 1)²` on its off-diagonal products. Helper for
`rowTest_width` and `rowTest_width_any`. -/
theorem rowFits_of_count {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (hn : Fintype.card n ≤ 7) (hκ : Fintype.card κ ≤ 7) {B N s : ℤ} (hB : 2 ^ 126 ≤ B)
    (hs : 0 ≤ s ∧ s ≤ 2) {d : n → ℤ} (hd : ∀ j, |d j| < 2 ^ 55) {lo hi : Matrix n n ℤ}
    (hoff : ∀ i j, i ≠ j → |lo i j| < 2 ^ 62 ∧ |hi i j| < 2 ^ 62)
    (hdiag : ∀ i, |lo i i| < 3 * 2 ^ 62) {C : Matrix n κ ℤ} (hC : ∀ i k, |C i k| < 2 ^ 33)
    (i : n) (hcount : ∑ j, (if j = i then 0 else ∑ k, |C i k| * |C j k|) ≤ N * (2 ^ 33 - 1) ^ 2)
    (hN : 2 ^ 55 * (6 * 2 ^ 63 + N * (2 ^ 33 - 1) ^ 2) < B) :
    RowFits B s d lo hi C i := by
  set F2 : ℤ := (2 ^ 33 - 1) ^ 2 with hF2
  have hrow7 : ∀ j, ∑ k, |C i k| * |C j k| ≤ 7 * F2 := factor_row_le hκ hC i
  have hP : ∀ j, (C * Cᵀ) i j = ∑ k, C i k * C j k := fun j => by simp [mul_apply]
  have hPT : ∀ j (T : Finset κ), |∑ k ∈ T, C i k * C j k| ≤ ∑ k, |C i k| * |C j k| := by
    intro j T
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun k _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdj : ∀ j, |d j| ≤ 2 ^ 55 := fun j => (hd j).le
  have hB63 : (2 : ℤ) ^ 63 < B := lt_of_lt_of_le (by norm_num) hB
  have hBE : 2 ^ 63 + 7 * F2 < B := lt_of_lt_of_le (by norm_num [hF2]) hB
  have hBD : 2 ^ 55 * (2 ^ 63 + 7 * F2) < B := lt_of_lt_of_le (by norm_num [hF2]) hB
  -- the envelope of an off-diagonal entry
  set env : n → ℤ := fun j => max |hi i j| |lo i j| * s + ∑ k, |C i k| * |C j k| with henv
  have hprods : ∀ j, |hi i j * s| ≤ max |hi i j| |lo i j| * s ∧
      |lo i j * s| ≤ max |hi i j| |lo i j| * s := fun j => by
    constructor
    · rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
    · rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1
  have hms : ∀ j, j ≠ i → max |hi i j| |lo i j| * s ≤ 2 ^ 63 := fun j hj => by
    have h1 := (hoff i j (Ne.symm hj)).1
    have h2 := (hoff i j (Ne.symm hj)).2
    have hm : max |hi i j| |lo i j| ≤ 2 ^ 62 := max_le (by linarith) (by linarith)
    calc max |hi i j| |lo i j| * s ≤ 2 ^ 62 * 2 := mul_le_mul hm hs.2 hs.1 (by norm_num)
      _ = 2 ^ 63 := by norm_num
  have hdiff : ∀ j, |hi i j * s - (C * Cᵀ) i j| ≤ env j ∧ |(C * Cᵀ) i j - lo i j * s| ≤ env j := by
    intro j
    have hPj := hPT j Finset.univ
    rw [← hP] at hPj
    obtain ⟨h1, h2⟩ := hprods j
    exact ⟨(abs_sub _ _).trans (by simp only [henv]; linarith),
      (abs_sub _ _).trans (by simp only [henv]; linarith)⟩
  have hmax : ∀ j, |max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)| ≤ env j := by
    intro j
    obtain ⟨h1, h2⟩ := hdiff j
    rcases le_total (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s) with h | h
    · rw [max_eq_right h]
      exact h2
    · rw [max_eq_left h]
      exact h1
  have henvb : ∀ j, j ≠ i → env j ≤ 2 ^ 63 + 7 * F2 := fun j hj => by
    simp only [henv]
    linarith [hrow7 j, hms j hj]
  have henv0 : ∀ j, 0 ≤ env j := fun j => by
    simp only [henv]
    exact add_nonneg (mul_nonneg (le_max_of_le_left (abs_nonneg _)) hs.1)
      (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum : ∑ j, (if j = i then 0 else |d j| * env j) < B := by
    have hA := sum_off_le hn i (by norm_num : (0 : ℤ) ≤ 2 ^ 63) hms
    calc ∑ j, (if j = i then 0 else |d j| * env j)
        ≤ ∑ j, (if j = i then 0 else 2 ^ 55 * env j) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_right (hdj j) (henv0 j)
      _ = 2 ^ 55 * (∑ j, (if j = i then 0 else max |hi i j| |lo i j| * s) +
            ∑ j, (if j = i then 0 else ∑ k, |C i k| * |C j k|)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · simp
          · simp only [henv]
      _ ≤ 2 ^ 55 * (6 * 2 ^ 63 + N * F2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          linarith
      _ < B := hN
  have hlii : |lo i i * s| ≤ 3 * 2 ^ 62 * 2 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul (hdiag i).le hs.2 hs.1 (by norm_num)
  have hdd : |lo i i * s - (C * Cᵀ) i i| ≤ 3 * 2 ^ 62 * 2 + 7 * F2 := by
    have hPi := hPT i Finset.univ
    rw [← hP] at hPi
    exact (abs_sub _ _).trans (by linarith [hrow7 i])
  refine ⟨fun j T => ?_, fun j hj => ?_, fun T => ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((hPT j T).trans (hrow7 j)) (lt_of_lt_of_le (by norm_num [hF2]) hB)
  · have hb := henvb j hj
    obtain ⟨h1, h2⟩ := hprods j
    refine ⟨by linarith [hms j hj], by linarith [hms j hj],
      lt_of_le_of_lt ((hdiff j).1.trans hb) hBE, lt_of_le_of_lt ((hdiff j).2.trans hb) hBE,
      lt_of_le_of_lt ((hmax j).trans hb) hBE, ?_⟩
    rw [abs_mul]
    calc |d j| * |max (hi i j * s - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j * s)|
        ≤ 2 ^ 55 * (2 ^ 63 + 7 * F2) :=
          mul_le_mul (hdj j) ((hmax j).trans hb) (abs_nonneg _) (by norm_num)
      _ < B := hBD
  · refine lt_of_le_of_lt ?_ hsum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun j _ _ => abs_nonneg _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · simp
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  · exact lt_of_le_of_lt hlii (lt_of_lt_of_le (by norm_num) hB)
  · exact lt_of_le_of_lt hdd (lt_of_lt_of_le (by norm_num [hF2]) hB)
  · rw [abs_mul]
    calc |d i| * |lo i i * s - (C * Cᵀ) i i| ≤ 2 ^ 55 * (3 * 2 ^ 62 * 2 + 7 * F2) :=
          mul_le_mul (hdj i) hdd (abs_nonneg _) (by norm_num)
      _ < B := lt_of_lt_of_le (by norm_num [hF2]) hB

/-- Lower triangular factors meet in at most `21` index pairs across one row at `n = 7`. -/
theorem triangular_count (i : Fin 7) :
    ∑ j, (if j = i then 0 else ∑ k, if k ≤ i ∧ k ≤ j then (1 : ℤ) else 0) ≤ 21 := by
  revert i
  decide

/-- Headroom for lower triangular factors at `n = 7`. With shift `0 ≤ s ≤ 2`, weights
`0 ≤ d < 2^55`, off-diagonal box words below `2^62`, diagonal box words below `3 · 2^62`, factor
words below `2^33` and `C` lower triangular, every intermediate of row `i` (`RowFits`) is below
`2^126` in magnitude. The decision does not test triangularity; its `i128` width for any factor
is `rowTest_width_any`. -/
theorem rowTest_width {s : ℤ} (hs : 0 ≤ s ∧ s ≤ 2) {d : Fin 7 → ℤ}
    (hd : ∀ j, 0 ≤ d j ∧ d j < 2 ^ 55) {lo hi : Matrix (Fin 7) (Fin 7) ℤ}
    (hoff : ∀ i j, i ≠ j → |lo i j| < 2 ^ 62 ∧ |hi i j| < 2 ^ 62)
    (hdiag : ∀ i, |lo i i| < 3 * 2 ^ 62) {C : Matrix (Fin 7) (Fin 7) ℤ}
    (hC : ∀ i k, |C i k| < 2 ^ 33) (htri : ∀ i k, i < k → C i k = 0) (i : Fin 7) :
    RowFits (2 ^ 126) s d lo hi C i := by
  set F2 : ℤ := (2 ^ 33 - 1) ^ 2 with hF2
  have hc : ∀ a k, |C a k| ≤ 2 ^ 33 - 1 := fun a k => by
    have := Int.lt_iff_add_one_le.mp (hC a k)
    linarith
  have hprod : ∀ j k, |C i k| * |C j k| ≤ if k ≤ i ∧ k ≤ j then F2 else 0 := by
    intro j k
    split_ifs with h
    · rw [hF2, sq]
      exact mul_le_mul (hc i k) (hc j k) (abs_nonneg _) (by norm_num)
    · rcases not_and_or.mp h with h | h <;> push Not at h
      · rw [htri i k h, abs_zero, zero_mul]
      · rw [htri j k h, abs_zero, mul_zero]
  have hcount : ∑ j, (if j = i then 0 else ∑ k, |C i k| * |C j k|) ≤ 21 * F2 := by
    calc ∑ j, (if j = i then 0 else ∑ k, |C i k| * |C j k|)
        ≤ ∑ j, (if j = i then 0 else ∑ k, if k ≤ i ∧ k ≤ j then F2 else 0) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_le_sum fun k _ => hprod j k
      _ = F2 * ∑ j, (if j = i then 0 else ∑ k, if k ≤ i ∧ k ≤ j then (1 : ℤ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · simp
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      _ ≤ F2 * 21 := mul_le_mul_of_nonneg_left (triangular_count i) (by positivity)
      _ = 21 * F2 := by ring
  exact rowFits_of_count (by simp) (by simp) le_rfl hs
    (fun j => abs_lt.mpr ⟨by linarith [(hd j).1], (hd j).2⟩) hoff hdiag hC i hcount
    (by norm_num [hF2])

/-- The `i128` width of one row of the integer test, for any factor. With at most seven indices
and factor columns, shift `0 ≤ s ≤ 2`, weights below `2^55` in magnitude, off-diagonal box words
below `2^62`, diagonal box words below `3 · 2^62` and factor words below `2^33`, every
intermediate of row `i` (`RowFits`) is below `2^127` in magnitude, so it fits `i128`. -/
theorem rowTest_width_any {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (hn : Fintype.card n ≤ 7) (hκ : Fintype.card κ ≤ 7) {s : ℤ} (hs : 0 ≤ s ∧ s ≤ 2)
    {d : n → ℤ} (hd : ∀ j, |d j| < 2 ^ 55) {lo hi : Matrix n n ℤ}
    (hoff : ∀ i j, i ≠ j → |lo i j| < 2 ^ 62 ∧ |hi i j| < 2 ^ 62)
    (hdiag : ∀ i, |lo i i| < 3 * 2 ^ 62) {C : Matrix n κ ℤ} (hC : ∀ i k, |C i k| < 2 ^ 33)
    (i : n) : RowFits (2 ^ 127) s d lo hi C i := by
  have hcount : ∑ j, (if j = i then 0 else ∑ k, |C i k| * |C j k|) ≤ 42 * (2 ^ 33 - 1) ^ 2 := by
    have := sum_off_le hn i (by positivity) fun j _ => factor_row_le hκ hC i j
    linarith
  exact rowFits_of_count (N := 42) hn hκ (by norm_num) hs hd hoff hdiag hC i hcount (by norm_num)

/-! ### The width and the factor bound at the words decision -/

section Admitted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q r : ℕ} {W : GeneratorWords ι}
  {S : SideWords ι}

/-- The shift of an admitted precision is `1` or `2`. -/
theorem precision_shift (hp : Precision q r) :
    0 ≤ (2 : ℤ) ^ (2 * r - q) ∧ (2 : ℤ) ^ (2 * r - q) ≤ 2 := by
  obtain ⟨-, h1, h2⟩ := hp
  refine ⟨by positivity, ?_⟩
  calc (2 : ℤ) ^ (2 * r - q) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2 := by norm_num

/-- The `i128` width of the words decision. On an admitted precision, at most six generators,
admitted data words and admitted side words, every intermediate of every row of both integer row
tests is below `2^127` (`RowFits`), and so are the box entries and the partial corner
differences (`augLower_word_bounds`, `augUpper_word_bounds`). The premises are admission guards
only, so the bound covers every admitted input, whether its checks pass or fail. -/
theorem admitted_rows_fit (hp : Precision q r) (hn : Fintype.card ι ≤ 6) (hW : W.Admitted)
    (hS : S.Admitted) (a : Option ι) :
    RowFits (2 ^ 127) (2 ^ (2 * r - q)) S.weights
        (augLower W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint)
        (augLower W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint) S.witness a ∧
      RowFits (2 ^ 127) (2 ^ (2 * r - q)) S.weights
        (augUpper W.gramHi W.linearHi W.constantHi S.multiplier S.endpoint)
        (augUpper W.gramLo W.linearLo W.constantLo S.multiplier S.endpoint) S.witness a := by
  obtain ⟨hm, he, hw, hc⟩ := hS
  have hn7 : Fintype.card (Option ι) ≤ 7 := by
    rw [Fintype.card_option]
    omega
  have hL := augLower_word_bounds hW hm he
  have hU := augUpper_word_bounds hW hm he
  exact ⟨rowTest_width_any hn7 hn7 (precision_shift hp) hw hL.1 (fun a => (hL.2.1 a).1) hc a,
    rowTest_width_any hn7 hn7 (precision_shift hp) hw hU.1 (fun a => (hU.2.1 a).1) hc a⟩

/-- The factor bound of `SideWords.Admitted` is implied by the other guards for the decision's
value: with an admitted precision, admitted data words, multiplier and endpoint words below
`2^62`, data words that are not empty and a passing integer lower check, every factor word is
below `2^33`. The width still needs it as an admission guard (`admitted_rows_fit`). -/
theorem intLowerChecks_factor_lt (hp : Precision q r) (hW : W.Admitted)
    (hm : |S.multiplier| < 2 ^ 62) (he : |S.endpoint| < 2 ^ 62) (hne : ¬ W.Empty)
    (hl : IntLowerChecks q r W S) (a k : Option ι) : |S.witness a k| < 2 ^ 33 :=
  passing_row_factor_lt (precision_shift hp) (fun j => (hl.2.1 j).le)
    (augLower_words_ordered hne _ _) hl.2.2 (hl.2.1 a) ((augLower_word_bounds hW hm he).2.1 a).1 k

/-- The same for the integer upper check. -/
theorem intUpperChecks_factor_lt (hp : Precision q r) (hW : W.Admitted)
    (hm : |S.multiplier| < 2 ^ 62) (he : |S.endpoint| < 2 ^ 62) (hne : ¬ W.Empty)
    (hu : IntUpperChecks q r W S) (a k : Option ι) : |S.witness a k| < 2 ^ 33 :=
  passing_row_factor_lt (precision_shift hp) (fun j => (hu.2.1 j).le)
    (augUpper_words_ordered hne _ _) hu.2.2 (hu.2.1 a) ((augUpper_word_bounds hW hm he).2.1 a).1 k

end Admitted

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_div

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.scaled_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.scaled_factor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.boxDominant_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.boxDominant_of_int

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_int_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_int_box

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.passing_row_factor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.passing_row_factor_lt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorWords.meaning_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorWords.meaning_empty_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.squareLower_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.squareLower_div

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorWords.meaning_inconsistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorWords.meaning_inconsistent_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.scaled_augLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.scaled_augLower

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.scaled_augUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.scaled_augUpper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lowerChecks_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lowerChecks_of_int

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.upperChecks_of_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.upperChecks_of_int

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_eq_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_eq_meaning

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejected_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejected_fields

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_centered_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_centered_ne_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.abs_three_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.abs_three_lt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_word_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_word_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augLower_word_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augLower_word_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.triangular_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.triangular_count

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.rowTest_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.rowTest_width

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejects_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorWordsDecision_rejects_dimension

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augLower_words_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augLower_words_ordered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_words_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_words_ordered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sum_off_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sum_off_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.factor_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.factor_row_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.rowFits_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.rowFits_of_count

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.rowTest_width_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.rowTest_width_any

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.precision_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.precision_shift

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.admitted_rows_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.admitted_rows_fit

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.intLowerChecks_factor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.intLowerChecks_factor_lt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.intUpperChecks_factor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.intUpperChecks_factor_lt
