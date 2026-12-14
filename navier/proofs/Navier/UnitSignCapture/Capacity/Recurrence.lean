import Navier.UnitSignCapture.Bernstein

/-! The kernel's arithmetic as integer recurrences, independent of the extracted code and of the
word width.

`step poly low high factor other` forms, at each of 33 coefficients `k`, five words:
`high · poly_(k-1)`, `low · poly_k`, `factor · other_k`, the first sum and the total
`stepCoef`. On the leaf `(a, s)`, `s = 2^D`, at formal degree `n`, `leaf_controls` runs `n`
rounds; round `m + 1` multiplies the power `(s + s u)^m` by `s + s u`, then sets the
accumulator to `acc · (a + (a + 1) u) + h_(n - m - 1) · (s + s u)^(m + 1)`. `powerCoef` and
`accCoef` are these words over `ℤ`.

Every predicate takes the word range `ok : ℤ → Prop` as a parameter: `Fits` is the current
`i128` range, `Within B` the symmetric range `|x| ≤ B` of a wider word. `StepFits ok` holds when
the shift guard `high = 0 ∨ poly 32 = 0` holds and every slot lies in `ok`; `LeafFits ok` when
`ok (a + 1)` and every round's two steps satisfy `StepFits ok`. The link to the extracted
functions is in `Capacity/Model`. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial

set_option autoImplicit false

/-- The range of the kernel word `i128`. -/
def Fits (x : ℤ) : Prop := -2 ^ 127 ≤ x ∧ x ≤ 2 ^ 127 - 1

/-- The symmetric range `|x| ≤ B` of a signed-magnitude word. -/
def Within (B x : ℤ) : Prop := |x| ≤ B

theorem fits_of_abs {x : ℤ} (h : |x| ≤ 2 ^ 127 - 1) : Fits x := by
  rw [abs_le] at h
  exact ⟨by linarith [h.1], h.2⟩

theorem le_of_fits {x : ℤ} (h : Fits x) : x ≤ 2 ^ 127 - 1 := h.2

/-! One `step`. -/

/-- The coefficient left of `k`, zero at `k = 0`: the word `step` carries as `previous`. -/
def prev (f : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then 0 else f (k - 1)

/-- Coefficient `k` of `poly · (low + high u) + factor · other`. -/
def stepCoef (poly : ℕ → ℤ) (low high factor : ℤ) (other : ℕ → ℤ) (k : ℕ) : ℤ :=
  low * poly k + high * prev poly k + factor * other k

/-- The five words `step` forms at coefficient `k`, in kernel order: `high · previous`,
`low · current`, `factor · other_k`, their first sum and the total, each in `ok`. -/
def SlotFits (ok : ℤ → Prop) (poly : ℕ → ℤ) (low high factor : ℤ) (other : ℕ → ℤ) (k : ℕ) :
    Prop :=
  ok (high * prev poly k) ∧ ok (low * poly k) ∧ ok (factor * other k) ∧
    ok (low * poly k + high * prev poly k) ∧ ok (stepCoef poly low high factor other k)

/-- The shift guard `high = 0 ∨ poly 32 = 0` and, for every `k < 33`, `SlotFits ok` at `k`. -/
def StepFits (ok : ℤ → Prop) (poly : ℕ → ℤ) (low high factor : ℤ) (other : ℕ → ℤ) : Prop :=
  (high = 0 ∨ poly 32 = 0) ∧ ∀ k < 33, SlotFits ok poly low high factor other k

theorem StepFits.mono {ok ok' : ℤ → Prop} (wider : ∀ x, ok x → ok' x) {poly other : ℕ → ℤ}
    {low high factor : ℤ} (fits : StepFits ok poly low high factor other) :
    StepFits ok' poly low high factor other := by
  refine ⟨fits.1, fun k inside => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := fits.2 k inside
  exact ⟨wider _ a1, wider _ a2, wider _ a3, wider _ a4, wider _ a5⟩

/-! The leaf loop. -/

/-- Coefficients of `(s + s u)^m`, as `leaf_controls` builds them. -/
def powerCoef (s : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => stepCoef (powerCoef s m) s s 0 (fun _ => 0) k

/-- The accumulator of `leaf_controls` after `m` rounds on the leaf `(a, s)` at formal
degree `n`. -/
def accCoef (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then h n else 0
  | m + 1, k => stepCoef (accCoef h n a s m) a (a + 1) (h (n - (m + 1))) (powerCoef s (m + 1)) k

/-- `ok (a + 1)` and, for every round `m < n`, `StepFits ok` for the power step and for the
accumulator step, on the leaf `(a, s)` at formal degree `n`. -/
def LeafFits (ok : ℤ → Prop) (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) : Prop :=
  ok (a + 1) ∧ ∀ m < n, StepFits ok (powerCoef s m) s s 0 (fun _ => 0) ∧
    StepFits ok (accCoef h n a s m) a (a + 1) (h (n - (m + 1))) (powerCoef s (m + 1))

theorem LeafFits.mono {ok ok' : ℤ → Prop} (wider : ∀ x, ok x → ok' x) {h : ℕ → ℤ} {n : ℕ}
    {a s : ℤ} (fits : LeafFits ok h n a s) : LeafFits ok' h n a s :=
  ⟨wider _ fits.1, fun m hm => ⟨(fits.2 m hm).1.mono wider, (fits.2 m hm).2.mono wider⟩⟩

/-! Congruence: `step` reads 33 coefficients. -/

theorem prev_congr {f g : ℕ → ℤ} (same : ∀ k < 33, f k = g k) {k : ℕ} (inside : k < 33) :
    prev f k = prev g k := by
  unfold prev
  split_ifs
  · rfl
  · exact same _ (by omega)

theorem stepCoef_congr {p q o o' : ℕ → ℤ} (low high factor : ℤ) (hp : ∀ k < 33, p k = q k)
    (ho : ∀ k < 33, o k = o' k) {k : ℕ} (inside : k < 33) :
    stepCoef p low high factor o k = stepCoef q low high factor o' k := by
  unfold stepCoef
  rw [hp k inside, prev_congr hp inside, ho k inside]

theorem stepFits_congr (ok : ℤ → Prop) {p q o o' : ℕ → ℤ} (low high factor : ℤ)
    (hp : ∀ k < 33, p k = q k) (ho : ∀ k < 33, o k = o' k) :
    StepFits ok p low high factor o ↔ StepFits ok q low high factor o' := by
  have slot (k : ℕ) (inside : k < 33) :
      SlotFits ok p low high factor o k ↔ SlotFits ok q low high factor o' k := by
    unfold SlotFits
    rw [hp k inside, prev_congr hp inside, ho k inside, stepCoef_congr low high factor hp ho inside]
  unfold StepFits
  rw [hp 32 (by norm_num)]
  constructor
  · rintro ⟨shift, slots⟩
    exact ⟨shift, fun k inside => (slot k inside).1 (slots k inside)⟩
  · rintro ⟨shift, slots⟩
    exact ⟨shift, fun k inside => (slot k inside).2 (slots k inside)⟩

/-! Closed forms. -/

theorem powerCoef_eq (s : ℤ) (m k : ℕ) : powerCoef s m k = s ^ m * m.choose k := by
  induction m generalizing k with
  | zero => cases k <;> simp [powerCoef]
  | succ m ih =>
    simp only [powerCoef, stepCoef, prev, ih]
    cases k with
    | zero => simp [pow_succ]; ring
    | succ k =>
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

theorem accCoef_high (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) {m k : ℕ} (above : m < k) :
    accCoef h n a s m k = 0 := by
  induction m generalizing k with
  | zero => simp [accCoef, show k ≠ 0 by omega]
  | succ m ih =>
    simp only [accCoef, stepCoef, prev, powerCoef_eq, Nat.choose_eq_zero_of_lt above,
      Nat.cast_zero, mul_zero, add_zero, ih (show m < k by omega), if_neg (show k ≠ 0 by omega),
      ih (show m < k - 1 by omega)]

private theorem pascal_int (m k : ℕ) :
    ((m + 1).choose k : ℤ) = m.choose k + (if k = 0 then 0 else m.choose (k - 1) : ℕ) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.choose_succ_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    push_cast
    ring

private theorem prev_choose (s : ℤ) (m k : ℕ) :
    prev (powerCoef s m) k = s ^ m * (if k = 0 then 0 else m.choose (k - 1) : ℕ) := by
  unfold prev
  split_ifs <;> simp [powerCoef_eq]

/-- If `∀ x, |x| ≤ B → ok x`, the shift guard `high = 0 ∨ poly 32 = 0` holds, and for every
`k < 33` `|low * poly k| + |high * prev poly k| + |factor * other k| ≤ B`, then
`StepFits ok poly low high factor other`. -/
theorem stepFits_of_abs {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x)
    {poly other : ℕ → ℤ} {low high factor : ℤ} (shift : high = 0 ∨ poly 32 = 0)
    (sum : ∀ k < 33, |low * poly k| + |high * prev poly k| + |factor * other k| ≤ B) :
    StepFits ok poly low high factor other := by
  refine ⟨shift, fun k inside => ?_⟩
  have total := sum k inside
  have a1 := abs_nonneg (low * poly k)
  have a2 := abs_nonneg (high * prev poly k)
  have a3 := abs_nonneg (factor * other k)
  refine ⟨hok _ (by linarith), hok _ (by linarith), hok _ (by linarith),
    hok _ ((abs_add_le _ _).trans (by linarith)), hok _ ?_⟩
  exact (abs_add_three _ _ _).trans total

/-- With `∀ j ≤ n, |h j| ≤ H`, `0 ≤ a`, `a + 1 ≤ s`, `m < n` and
`∀ k, |accCoef h n a s m k| ≤ (m + 1) * H * s ^ m * m.choose k`: the three products of
accumulator step `m + 1` at `k` sum to at most `(m + 2) * H * s ^ (m + 1) * (m + 1).choose k`. -/
theorem acc_terms_le {h : ℕ → ℤ} {n : ℕ} {a s H : ℤ} (bounded : ∀ j ≤ n, |h j| ≤ H)
    (ha : 0 ≤ a) (has : a + 1 ≤ s) {m : ℕ} (hm : m < n)
    (ih : ∀ k, |accCoef h n a s m k| ≤ (m + 1) * H * s ^ m * m.choose k) (k : ℕ) :
    |a * accCoef h n a s m k| + |(a + 1) * prev (accCoef h n a s m) k| +
        |h (n - (m + 1)) * powerCoef s (m + 1) k| ≤
      (m + 2) * H * s ^ (m + 1) * (m + 1).choose k := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (bounded n le_rfl)
  have hs : 0 ≤ s := by linarith
  have hc := bounded (n - (m + 1)) (by omega)
  have h1 : |a * accCoef h n a s m k| ≤ s * ((m + 1) * H * s ^ m * m.choose k) := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul (by linarith) (ih k) (abs_nonneg _) hs
  have h2 : |(a + 1) * prev (accCoef h n a s m) k| ≤
      s * ((m + 1) * H * s ^ m * (if k = 0 then 0 else m.choose (k - 1) : ℕ)) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    refine mul_le_mul has ?_ (abs_nonneg _) hs
    unfold prev
    split_ifs
    · simp
    · exact ih (k - 1)
  have h3 : |h (n - (m + 1)) * powerCoef s (m + 1) k| ≤ H * (s ^ (m + 1) * (m + 1).choose k) := by
    rw [powerCoef_eq, abs_mul,
      abs_of_nonneg (show (0 : ℤ) ≤ s ^ (m + 1) * ((m + 1).choose k : ℤ) by positivity)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc _ ≤ s * ((m + 1) * H * s ^ m * m.choose k) +
          s * ((m + 1) * H * s ^ m * (if k = 0 then 0 else m.choose (k - 1) : ℕ)) +
          H * (s ^ (m + 1) * (m + 1).choose k) := by linarith
    _ = (m + 2) * H * s ^ (m + 1) * (m + 1).choose k := by
        rw [pascal_int]
        ring

/-- With `∀ j ≤ n, |h j| ≤ H`, `0 ≤ a`, `a + 1 ≤ s` and `m ≤ n`:
`|accCoef h n a s m k| ≤ (m + 1) * H * s ^ m * m.choose k`. -/
theorem accCoef_abs_le {h : ℕ → ℤ} {n : ℕ} {a s H : ℤ} (bounded : ∀ j ≤ n, |h j| ≤ H)
    (ha : 0 ≤ a) (has : a + 1 ≤ s) {m : ℕ} (hm : m ≤ n) (k : ℕ) :
    |accCoef h n a s m k| ≤ (m + 1) * H * s ^ m * m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa [accCoef] using bounded n le_rfl
    | succ k => simp [accCoef]
  | succ m ih =>
    have step := acc_terms_le bounded ha has (by omega) (ih (by omega)) k
    simp only [accCoef, stepCoef]
    push_cast
    calc _ ≤ _ := abs_add_three _ _ _
      _ ≤ _ := step
      _ = _ := by ring

/-! Sufficient majorant. -/

/-- The leaf majorant `M(n, s, H) = (n + 1) H s^n C(n, ⌊n/2⌋)`. -/
def leafMajorant (n : ℕ) (s H : ℤ) : ℤ := (n + 1) * H * s ^ n * n.choose (n / 2)

/-- Sufficient condition. With `∀ x, |x| ≤ B → ok x`, `n ≤ 32`, `1 ≤ H`, `∀ j ≤ n, |h j| ≤ H`,
`0 ≤ a`, `a + 1 ≤ s`, `s ≤ B` and `leafMajorant n s H ≤ B`: `LeafFits ok h n a s`. -/
theorem leafFits_of_majorant {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x)
    {h : ℕ → ℤ} {n : ℕ} {a s H : ℤ} (hn : n ≤ 32) (hH : 1 ≤ H)
    (bounded : ∀ j ≤ n, |h j| ≤ H) (ha : 0 ≤ a) (has : a + 1 ≤ s) (hs : s ≤ B)
    (major : leafMajorant n s H ≤ B) : LeafFits ok h n a s := by
  have s1 : 1 ≤ s := by linarith
  have term (c : ℤ) (i j : ℕ) (hc0 : 0 ≤ c) (hc : c ≤ n + 1) (hi : i ≤ n) :
      c * H * s ^ i * i.choose j ≤ B := by
    have p1 : s ^ i ≤ s ^ n := pow_le_pow_right₀ s1 hi
    have p2 : (i.choose j : ℤ) ≤ n.choose (n / 2) := by
      exact_mod_cast (Nat.choose_le_choose j hi).trans (Nat.choose_le_middle j n)
    have : c * H ≤ (n + 1) * H := mul_le_mul_of_nonneg_right hc (by linarith)
    calc c * H * s ^ i * i.choose j ≤ (n + 1) * H * s ^ n * n.choose (n / 2) := by
          gcongr
      _ ≤ _ := major
  refine ⟨hok _ (by rw [abs_of_nonneg (by linarith)]; linarith), fun m hm => ⟨?_, ?_⟩⟩
  · -- the power step
    refine stepFits_of_abs hok
      (Or.inr (by simp [powerCoef_eq, Nat.choose_eq_zero_of_lt (show m < 32 by omega)]))
      fun k _ => ?_
    have e1 : |s * powerCoef s m k| = s * (s ^ m * m.choose k) := by
      rw [powerCoef_eq, abs_of_nonneg (by positivity)]
    have e2 : |s * prev (powerCoef s m) k| =
        s * (s ^ m * ((if k = 0 then 0 else m.choose (k - 1) : ℕ) : ℤ)) := by
      rw [prev_choose, abs_of_nonneg (by positivity)]
    rw [e1, e2, zero_mul, abs_zero, add_zero]
    have bound := term 1 (m + 1) k (by norm_num) (by linarith) (by omega)
    have extra : (0 : ℤ) ≤ (H - 1) * s ^ (m + 1) * (m + 1).choose k := by
      have : (0 : ℤ) ≤ H - 1 := by linarith
      positivity
    have split : s * (s ^ m * m.choose k) +
        s * (s ^ m * ((if k = 0 then 0 else m.choose (k - 1) : ℕ) : ℤ)) =
        1 * H * s ^ (m + 1) * (m + 1).choose k - (H - 1) * s ^ (m + 1) * (m + 1).choose k := by
      rw [pascal_int]
      ring
    linarith
  · -- the accumulator step
    refine stepFits_of_abs hok
      (Or.inr (accCoef_high h n a s (by omega))) fun k _ => ?_
    have ih := accCoef_abs_le bounded ha has (m := m) (by omega)
    have cast : (m : ℤ) + 2 ≤ n + 1 := by
      have : (m : ℤ) + 1 ≤ n := by exact_mod_cast hm
      linarith
    exact (acc_terms_le bounded ha has hm ih k).trans
      (term (m + 2) (m + 1) k (by positivity) cast (by omega))

/-! Necessary conditions under `LeafFits`. -/

/-- Under `LeafFits ok h n a s`, `m < n` and `k < 33`: `ok (s ^ (m + 1) * (m + 1).choose k)`, the
power word of round `m + 1`. -/
theorem leafFits_power {ok : ℤ → Prop} {h : ℕ → ℤ} {n : ℕ} {a s : ℤ}
    (fits : LeafFits ok h n a s) {m : ℕ} (hm : m < n) {k : ℕ} (hk : k < 33) :
    ok (s ^ (m + 1) * (m + 1).choose k) := by
  have slot := ((fits.2 m hm).1.2 k hk).2.2.2.2
  rw [← powerCoef_eq]
  exact slot

/-- Under `LeafFits ok h n a s`, `m < n` and `k < 33`:
`ok (h (n - (m + 1)) * (s ^ (m + 1) * (m + 1).choose k))`, the added word of round `m + 1`. -/
theorem leafFits_added {ok : ℤ → Prop} {h : ℕ → ℤ} {n : ℕ} {a s : ℤ}
    (fits : LeafFits ok h n a s) {m : ℕ} (hm : m < n) {k : ℕ} (hk : k < 33) :
    ok (h (n - (m + 1)) * (s ^ (m + 1) * (m + 1).choose k)) := by
  have slot := ((fits.2 m hm).2.2 k hk).2.2.1
  rw [← powerCoef_eq]
  exact slot

/-- Under `LeafFits ok h n a s`, `1 ≤ n` and `k < 33`: `ok (accCoef h n a s n k)`, a control. -/
theorem leafFits_controls {ok : ℤ → Prop} {h : ℕ → ℤ} {n : ℕ} {a s : ℤ}
    (fits : LeafFits ok h n a s) (hn : 1 ≤ n) {k : ℕ} (hk : k < 33) :
    ok (accCoef h n a s n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ((fits.2 m (by omega)).2.2 k hk).2.2.2.2

/-- Depth cap. With `∀ x, ok x → x ≤ B`, `LeafFits ok h n a (2 ^ D)`, `1 ≤ n` and `n ≤ 32`:
`2 ^ (D * n) * n.choose (n / 2) ≤ B`, for every factor `h`. -/
theorem leafFits_depth_cap {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, ok x → x ≤ B) {h : ℕ → ℤ}
    {n : ℕ} {a : ℤ} {D : ℕ} (fits : LeafFits ok h n a (2 ^ D)) (hn : 1 ≤ n) (hn32 : n ≤ 32) :
    (2 : ℤ) ^ (D * n) * n.choose (n / 2) ≤ B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := hok _ (leafFits_power fits (m := m) (by omega) (k := (m + 1) / 2) (by omega))
  rwa [← pow_mul] at this

/-- For `m ≤ n`: `accCoef (fun _ => H) n (s - 1) s m m = (m + 1) * H * s ^ m`. The factor is the
coefficient list with every entry `H`, the polynomial `H (1 + u + ⋯ + u^n)`. -/
theorem accCoef_constant_top (H s : ℤ) (n : ℕ) {m : ℕ} (hm : m ≤ n) :
    accCoef (fun _ => H) n (s - 1) s m m = (m + 1) * H * s ^ m := by
  induction m with
  | zero => simp [accCoef]
  | succ m ih =>
    simp only [accCoef, stepCoef, prev, powerCoef_eq,
      accCoef_high _ _ _ _ (show m < m + 1 by omega),
      Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, ih (by omega), Nat.choose_self]
    push_cast
    ring

/-- Converse family. With `∀ x, ok x → x ≤ B`, `1 ≤ n`, `n ≤ 32` and
`B < (n + 1) * H * s ^ n`: `¬ LeafFits ok (fun _ => H) n (s - 1) s`. At `n = 1`,
`(n + 1) * H * s ^ n` is `leafMajorant 1 s H`. -/
theorem leafFits_constant_refused {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, ok x → x ≤ B) {n : ℕ}
    {H s : ℤ} (hn : 1 ≤ n) (hn32 : n ≤ 32) (big : B < (n + 1) * H * s ^ n) :
    ¬ LeafFits ok (fun _ => H) n (s - 1) s := by
  intro fits
  have := hok _ (leafFits_controls fits hn (k := n) (by omega))
  rw [accCoef_constant_top H s n le_rfl] at this
  linarith

end Navier.UnitSignCapture.Capacity
