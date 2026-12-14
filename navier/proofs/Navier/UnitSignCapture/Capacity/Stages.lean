import Navier.UnitSignCapture.Capacity.Recurrence

/-! The other word-forming stages of the kernel as integer recurrences, with majorants.

* `k p`: one `step` with `low = k`.
* `convolve left right`: 33 Horner steps `acc ← acc · u + right_j · left`, `j = 32, ..., 0`.
* `power poly low high times`: `times` steps `acc ← acc · (low + high u)`.
* The certified product `u^α (1 - u)^β s² h`: `convolve s s`, `convolve s² h`, then `power` with
  `(1, -1)` `β` times and with `(0, 1)` `α` times.
* `homogeneous_value p n x y` in `refute_unit_sign`: rounds forming `weight · y`, `value · x`,
  `p_j · weight` and their sum.

`ConvolveFits`, `PowerFits` and `ProductFits` are built from `StepFits`, so they include the
shift guard; the support lemmas `convAcc_high` and `powAcc_high` discharge it under degree
hypotheses. Pure. -/

namespace Navier.UnitSignCapture.Capacity

set_option autoImplicit false

/-! `convolve`. -/

/-- The accumulator of `convolve left right` after `t` steps. -/
def convAcc (left right : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | t + 1, k => stepCoef (convAcc left right t) 0 1 (right (32 - t)) left k

/-- `StepFits ok` for every step `t < 33` of `convolve left right`. -/
def ConvolveFits (ok : ℤ → Prop) (left right : ℕ → ℤ) : Prop :=
  ∀ t < 33, StepFits ok (convAcc left right t) 0 1 (right (32 - t)) left

/-- With `∀ i, |left i| ≤ L` and `∀ i, |right i| ≤ R`:
`|convAcc left right t k| ≤ t * (L * R)`. -/
theorem convAcc_abs_le {left right : ℕ → ℤ} {L R : ℤ} (hL : ∀ i, |left i| ≤ L)
    (hR : ∀ i, |right i| ≤ R) (t k : ℕ) : |convAcc left right t k| ≤ t * (L * R) := by
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have R0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  induction t generalizing k with
  | zero => simp [convAcc]
  | succ t ih =>
    simp only [convAcc, stepCoef, zero_mul, zero_add, one_mul]
    have p : |prev (convAcc left right t) k| ≤ t * (L * R) := by
      unfold prev
      split_ifs
      · simp only [abs_zero]; positivity
      · exact ih _
    have q : |right (32 - t) * left k| ≤ L * R := by
      rw [abs_mul, mul_comm L]
      exact mul_le_mul (hR _) (hL _) (abs_nonneg _) R0
    calc _ ≤ |prev (convAcc left right t) k| + |right (32 - t) * left k| := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

/-- With `∀ i, dl < i → left i = 0`, `∀ i, dr < i → right i = 0` and `dl + dr + t < k + 33`:
`convAcc left right t k = 0`. -/
theorem convAcc_high {left right : ℕ → ℤ} {dl dr : ℕ} (hl : ∀ i, dl < i → left i = 0)
    (hr : ∀ i, dr < i → right i = 0) {t k : ℕ} (above : dl + dr + t < k + 33) :
    convAcc left right t k = 0 := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    simp only [convAcc, stepCoef, zero_mul, zero_add, one_mul]
    have p : prev (convAcc left right t) k = 0 := by
      unfold prev
      split_ifs
      · rfl
      · exact ih (by omega)
    have q : right (32 - t) * left k = 0 := by
      by_cases low : 32 - t ≤ dr
      · rw [hl k (by omega), mul_zero]
      · rw [hr _ (by omega), zero_mul]
    rw [p, q, add_zero]

/-- With `∀ x, |x| ≤ B → ok x`, `∀ i, |left i| ≤ L`, `∀ i, |right i| ≤ R`,
`∀ i, dl < i → left i = 0`, `∀ i, dr < i → right i = 0`, `dl + dr ≤ 32` and
`33 * (L * R) ≤ B`: `ConvolveFits ok left right`. -/
theorem convolveFits_of_le {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x)
    {left right : ℕ → ℤ} {L R : ℤ} (hL : ∀ i, |left i| ≤ L) (hR : ∀ i, |right i| ≤ R)
    {dl dr : ℕ} (hl : ∀ i, dl < i → left i = 0) (hr : ∀ i, dr < i → right i = 0)
    (degree : dl + dr ≤ 32) (bound : 33 * (L * R) ≤ B) : ConvolveFits ok left right := by
  intro t ht
  refine stepFits_of_abs hok (Or.inr (convAcc_high hl hr (by omega))) fun k _ => ?_
  simp only [zero_mul, abs_zero, zero_add, one_mul]
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have R0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have p : |prev (convAcc left right t) k| ≤ t * (L * R) := by
    unfold prev
    split_ifs
    · simp only [abs_zero]; positivity
    · exact convAcc_abs_le hL hR t _
  have q : |right (32 - t) * left k| ≤ L * R := by
    rw [abs_mul, mul_comm L]
    exact mul_le_mul (hR _) (hL _) (abs_nonneg _) R0
  have : (t : ℤ) ≤ 32 := by exact_mod_cast (show t ≤ 32 by omega)
  nlinarith [show (0 : ℤ) ≤ L * R by positivity]

/-! `power`. -/

/-- The accumulator of `power poly low high times` after `m` steps. -/
def powAcc (poly : ℕ → ℤ) (low high : ℤ) : ℕ → ℕ → ℤ
  | 0, k => poly k
  | m + 1, k => stepCoef (powAcc poly low high m) low high 0 (fun _ => 0) k

/-- `StepFits ok` for every step `m < times` of `power poly low high times`. -/
def PowerFits (ok : ℤ → Prop) (poly : ℕ → ℤ) (low high : ℤ) (times : ℕ) : Prop :=
  ∀ m < times, StepFits ok (powAcc poly low high m) low high 0 (fun _ => 0)

/-- With `∀ i, d < i → poly i = 0` and `d + m < k`: `powAcc poly low high m k = 0`. -/
theorem powAcc_high {poly : ℕ → ℤ} {low high : ℤ} {d : ℕ} (hp : ∀ i, d < i → poly i = 0)
    {m k : ℕ} (above : d + m < k) : powAcc poly low high m k = 0 := by
  induction m generalizing k with
  | zero => exact hp k above
  | succ m ih =>
    simp only [powAcc, stepCoef, zero_mul, add_zero, ih (show d + m < k by omega)]
    unfold prev
    split_ifs
    · simp
    · rw [ih (by omega)]
      simp

/-- With `∀ i, |poly i| ≤ P` and `|low| + |high| ≤ g`:
`|powAcc poly low high m k| ≤ g ^ m * P`. -/
theorem powAcc_abs_le {poly : ℕ → ℤ} {low high P g : ℤ} (hp : ∀ i, |poly i| ≤ P)
    (hg : |low| + |high| ≤ g) (m k : ℕ) : |powAcc poly low high m k| ≤ g ^ m * P := by
  have P0 : 0 ≤ P := (abs_nonneg _).trans (hp 0)
  have g0 : 0 ≤ g := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hg
  induction m generalizing k with
  | zero => simpa [powAcc] using hp k
  | succ m ih =>
    simp only [powAcc, stepCoef, zero_mul, add_zero]
    have p : |prev (powAcc poly low high m) k| ≤ g ^ m * P := by
      unfold prev
      split_ifs
      · simp only [abs_zero]; positivity
      · exact ih _
    calc _ ≤ |low * powAcc poly low high m k| + |high * prev (powAcc poly low high m) k| :=
          abs_add_le _ _
      _ ≤ |low| * (g ^ m * P) + |high| * (g ^ m * P) := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact ih k
      _ ≤ g ^ (m + 1) * P := by
          rw [pow_succ]
          nlinarith [show (0 : ℤ) ≤ g ^ m * P by positivity]

/-- With `∀ x, |x| ≤ B → ok x`, `∀ i, |poly i| ≤ P`, `|low| + |high| ≤ g`, `1 ≤ g`,
`∀ i, d < i → poly i = 0`, `d + times ≤ 32` and `g ^ times * P ≤ B`:
`PowerFits ok poly low high times`. -/
theorem powerFits_of_le {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x) {poly : ℕ → ℤ}
    {low high P g : ℤ} (hp : ∀ i, |poly i| ≤ P) (hg : |low| + |high| ≤ g) (g1 : 1 ≤ g) {d : ℕ}
    (support : ∀ i, d < i → poly i = 0) {times : ℕ} (degree : d + times ≤ 32)
    (bound : g ^ times * P ≤ B) : PowerFits ok poly low high times := by
  intro m hm
  refine stepFits_of_abs hok (Or.inr (powAcc_high support (by omega))) fun k _ => ?_
  simp only [zero_mul, abs_zero, add_zero]
  have P0 : 0 ≤ P := (abs_nonneg _).trans (hp 0)
  have p : |prev (powAcc poly low high m) k| ≤ g ^ m * P := by
    unfold prev
    split_ifs
    · simp only [abs_zero]; positivity
    · exact powAcc_abs_le hp hg m _
  have step : |low * powAcc poly low high m k| + |high * prev (powAcc poly low high m) k| ≤
      g ^ (m + 1) * P := by
    rw [abs_mul, abs_mul]
    have := powAcc_abs_le hp hg m k
    calc |low| * |powAcc poly low high m k| + |high| * |prev (powAcc poly low high m) k|
        ≤ |low| * (g ^ m * P) + |high| * (g ^ m * P) := by gcongr
      _ ≤ g ^ (m + 1) * P := by
          rw [pow_succ]
          nlinarith [show (0 : ℤ) ≤ g ^ m * P by positivity]
  have mono : g ^ (m + 1) * P ≤ g ^ times * P :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g1 (by omega)) P0
  linarith

/-! The certified product. -/

/-- `s²`, `s² h`, `s² h (1 - u)^β` as `product` builds them. -/
def squareOf (root : ℕ → ℤ) : ℕ → ℤ := convAcc root root 33
def coreOf (root factor : ℕ → ℤ) : ℕ → ℤ := convAcc (squareOf root) factor 33
def rightOf (root factor : ℕ → ℤ) (β : ℕ) : ℕ → ℤ := powAcc (coreOf root factor) 1 (-1) β

/-- `ConvolveFits` for `convolve s s` and `convolve s² h`, `PowerFits` for `(1, -1)` `β` times
and for `(0, 1)` `α` times. -/
def ProductFits (ok : ℤ → Prop) (root factor : ℕ → ℤ) (α β : ℕ) : Prop :=
  ConvolveFits ok root root ∧ ConvolveFits ok (squareOf root) factor ∧
    PowerFits ok (coreOf root factor) 1 (-1) β ∧ PowerFits ok (rightOf root factor β) 0 1 α

/-- With `∀ x, |x| ≤ B → ok x`, `∀ i, |root i| ≤ S`, `∀ i, |factor i| ≤ H`,
`∀ i, ds < i → root i = 0`, `∀ i, dh < i → factor i = 0`, `α + β + 2 * ds + dh ≤ 32`, `1 ≤ H`
and `2 ^ β * (33 * (33 * (S * S) * H)) ≤ B`: `ProductFits ok root factor α β`. -/
theorem productFits_of_le {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x)
    {root factor : ℕ → ℤ} {S H : ℤ} (hS : ∀ i, |root i| ≤ S) (hH : ∀ i, |factor i| ≤ H)
    {ds dh α β : ℕ} (hs : ∀ i, ds < i → root i = 0) (hh : ∀ i, dh < i → factor i = 0)
    (degree : α + β + 2 * ds + dh ≤ 32) (H1 : 1 ≤ H)
    (bound : 2 ^ β * (33 * (33 * (S * S) * H)) ≤ B) : ProductFits ok root factor α β := by
  have S0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have sq : ∀ i, |squareOf root i| ≤ 33 * (S * S) := fun i => by
    have := convAcc_abs_le hS hS 33 i
    push_cast at this
    exact this
  have core : ∀ i, |coreOf root factor i| ≤ 33 * (33 * (S * S) * H) := fun i => by
    have := convAcc_abs_le sq hH 33 i
    push_cast at this
    exact this
  have sqHigh : ∀ i, ds + ds < i → squareOf root i = 0 := fun i hi =>
    convAcc_high hs hs (by omega)
  have coreHigh : ∀ i, ds + ds + dh < i → coreOf root factor i = 0 := fun i hi =>
    convAcc_high sqHigh hh (by omega)
  have pow1 : (1 : ℤ) ≤ 2 ^ β := one_le_pow₀ (by norm_num)
  have c0 : 0 ≤ 33 * (33 * (S * S) * H) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine convolveFits_of_le hok hS hS hs hs (by omega) ?_
    have : 33 * (S * S) ≤ 33 * (33 * (S * S) * H) := by nlinarith [mul_nonneg S0 S0]
    nlinarith
  · refine convolveFits_of_le hok sq hH sqHigh hh (by omega) ?_
    nlinarith
  · exact powerFits_of_le hok core (by norm_num) (by norm_num) coreHigh (by omega) bound
  · have right : ∀ i, |rightOf root factor β i| ≤ 2 ^ β * (33 * (33 * (S * S) * H)) :=
      fun i => powAcc_abs_le core (show |(1 : ℤ)| + |(-1 : ℤ)| ≤ 2 by norm_num) β i
    refine powerFits_of_le hok (g := 1) right (by norm_num) le_rfl
      (d := ds + ds + dh + β) (fun i hi => powAcc_high coreHigh (by omega)) (by omega) ?_
    simpa using bound

/-! `k p`. -/

/-- With `∀ x, |x| ≤ B → ok x`, `∀ i, |p i| ≤ P` and `|k| * P ≤ B`:
`StepFits ok p k 0 0 (fun _ => 0)`, the words of `k p`. -/
theorem scaledFits_of_le {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x) {p : ℕ → ℤ}
    {k P : ℤ} (hp : ∀ i, |p i| ≤ P) (bound : |k| * P ≤ B) :
    StepFits ok p k 0 0 (fun _ => 0) := by
  refine stepFits_of_abs hok (Or.inl rfl) fun i _ => ?_
  simp only [zero_mul, abs_zero, add_zero, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hp i) (abs_nonneg k)).trans bound

/-! `homogeneous_value`. -/

/-- The value of `homogeneous_value p n x y` after `r` rounds,
`∑_(m ≤ r) p_(n - r + m) x^m y^(r - m)`
by Horner's rule. -/
def hornerValue (p : ℕ → ℤ) (n : ℕ) (x y : ℤ) : ℕ → ℤ
  | 0 => p n
  | r + 1 => hornerValue p n x y r * x + p (n - (r + 1)) * y ^ (r + 1)

/-- For every round `r < n` of `homogeneous_value`: `y ^ (r + 1)`, `value · x`,
`p_(n - r - 1) · y ^ (r + 1)` and the new value lie in `ok`. -/
def HornerFits (ok : ℤ → Prop) (p : ℕ → ℤ) (n : ℕ) (x y : ℤ) : Prop :=
  ∀ r < n, ok (y ^ (r + 1)) ∧ ok (hornerValue p n x y r * x) ∧
    ok (p (n - (r + 1)) * y ^ (r + 1)) ∧ ok (hornerValue p n x y (r + 1))

/-- With `∀ i, |p i| ≤ P`, `|x| ≤ Q` and `|y| ≤ Q`:
`|hornerValue p n x y r| ≤ (r + 1) * P * Q ^ r`. -/
theorem hornerValue_abs_le {p : ℕ → ℤ} {n : ℕ} {x y P Q : ℤ} (hp : ∀ i, |p i| ≤ P)
    (hx : |x| ≤ Q) (hy : |y| ≤ Q) (r : ℕ) : |hornerValue p n x y r| ≤ (r + 1) * P * Q ^ r := by
  have P0 : 0 ≤ P := (abs_nonneg _).trans (hp 0)
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans hx
  induction r with
  | zero => simpa [hornerValue] using hp n
  | succ r ih =>
    simp only [hornerValue]
    have t1 : |hornerValue p n x y r * x| ≤ (r + 1) * P * Q ^ r * Q := by
      rw [abs_mul]
      exact mul_le_mul ih hx (abs_nonneg _) (by positivity)
    have t2 : |p (n - (r + 1)) * y ^ (r + 1)| ≤ P * Q ^ (r + 1) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hp _) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) P0
    calc _ ≤ |hornerValue p n x y r * x| + |p (n - (r + 1)) * y ^ (r + 1)| := abs_add_le _ _
      _ ≤ (r + 1) * P * Q ^ r * Q + P * Q ^ (r + 1) := add_le_add t1 t2
      _ = ((r + 1 : ℕ) + 1 : ℤ) * P * Q ^ (r + 1) := by push_cast; ring

/-- With `∀ x, |x| ≤ B → ok x`, `∀ i, |p i| ≤ P`, `|x| ≤ Q`, `|y| ≤ Q`, `1 ≤ P`, `1 ≤ Q` and
`(n + 1) * P * Q ^ n ≤ B`: `HornerFits ok p n x y`. -/
theorem hornerFits_of_le {ok : ℤ → Prop} {B : ℤ} (hok : ∀ x, |x| ≤ B → ok x) {p : ℕ → ℤ}
    {n : ℕ} {x y P Q : ℤ} (hp : ∀ i, |p i| ≤ P) (hx : |x| ≤ Q) (hy : |y| ≤ Q) (P1 : 1 ≤ P)
    (Q1 : 1 ≤ Q) (bound : (n + 1) * P * Q ^ n ≤ B) : HornerFits ok p n x y := by
  intro r hr
  have hrZ : (r : ℤ) + 1 ≤ n := by exact_mod_cast hr
  have mono (c : ℤ) (c0 : 0 ≤ c) (hc : c ≤ n + 1) (e : ℕ) (he : e ≤ n) :
      c * P * Q ^ e ≤ B := by
    calc c * P * Q ^ e ≤ (n + 1) * P * Q ^ n := by
          gcongr
      _ ≤ B := bound
  have v := hornerValue_abs_le hp hx hy (n := n) r
  have n0 : (0 : ℤ) ≤ n := by positivity
  refine ⟨hok _ ?_, hok _ ?_, hok _ ?_, hok _ ?_⟩
  · rw [abs_pow]
    calc |y| ^ (r + 1) ≤ Q ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg _) hy _
      _ ≤ 1 * P * Q ^ (r + 1) := by nlinarith [show (0 : ℤ) < Q ^ (r + 1) by positivity]
      _ ≤ B := mono 1 (by norm_num) (by linarith) _ (by omega)
  · rw [abs_mul]
    calc |hornerValue p n x y r| * |x| ≤ (r + 1) * P * Q ^ r * Q :=
          mul_le_mul v hx (abs_nonneg _) (by positivity)
      _ = (r + 1) * P * Q ^ (r + 1) := by ring
      _ ≤ B := mono (r + 1) (by positivity) (by linarith) _ (by omega)
  · rw [abs_mul, abs_pow]
    calc |p (n - (r + 1))| * |y| ^ (r + 1) ≤ P * Q ^ (r + 1) :=
          mul_le_mul (hp _) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by linarith)
      _ = 1 * P * Q ^ (r + 1) := by ring
      _ ≤ B := mono 1 (by norm_num) (by linarith) _ (by omega)
  · calc |hornerValue p n x y (r + 1)| ≤ ((r + 1 : ℕ) + 1 : ℤ) * P * Q ^ (r + 1) :=
          hornerValue_abs_le hp hx hy (r + 1)
      _ ≤ B := mono _ (by positivity) (by push_cast; linarith) _ (by omega)

end Navier.UnitSignCapture.Capacity
