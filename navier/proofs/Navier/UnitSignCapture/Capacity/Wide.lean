import Navier.UnitSignCapture.Capacity.Stages

/-! Majorants of every word-forming stage at the kernel caps, independent of the word width. Pure.

* `leaf_caps`: `n ≤ 32`, `D ≤ 60`, `0 ≤ a`, `a < 2 ^ D`, `∀ j ≤ n, |h j| ≤ 2 ^ 127` give
  `LeafFits ok h n a (2 ^ D)` for every `ok` containing `[-2^2082, 2^2082]`.
* `product_caps`: `∀ i, |root i| ≤ 2 ^ 127`, `∀ i, |factor i| ≤ 2 ^ 127`, degrees `ds`, `dh` and
  `α + β + 2 * ds + dh ≤ 32` give `ProductFits ok root factor α β` for `ok ⊇ [-2^424, 2^424]`.
* `scaled_caps`: `∀ i, |p i| ≤ 2 ^ 127`, `|k| ≤ 2 ^ 64` give the words of `k p` in
  `[-2^191, 2^191]`.
* `horner_caps`: `n ≤ 32`, `∀ i, |p i| ≤ 2 ^ 127`, `|x|, |y| ≤ 2 ^ 64` give `HornerFits ok p n x y`
  for `ok ⊇ [-2^2181, 2^2181]`.
* `cursor_caps`: `D, D' ≤ 60`, `0 ≤ a < 2 ^ D`, `0 ≤ c ≤ 2 ^ D'` bound the cover-loop words
  `2^i · 2` (`i < D`), `a · 2^D'`, `c · 2^D` and `a + 1` by `2^120` in absolute value.
* `wide_caps`: the first four together at the 35-limb range `Within (2 ^ 2240 - 1)`.

`wide_caps` is the pure half of the claim that `WidthCap` is unreachable at the caps once `Word`
is a 35-limb signed magnitude; the link to the extracted code is proved after that change. -/

namespace Navier.UnitSignCapture.Capacity

set_option autoImplicit false

-- The literals `2^2082`, `2^2181`, `2^2240` are evaluated by `norm_num`.
set_option exponentiation.threshold 2300

/-- The word range of a 35-limb signed magnitude. -/
abbrev wideBound : ℤ := 2 ^ 2240 - 1

private theorem central_le {n : ℕ} (hn : n ≤ 32) : (n.choose (n / 2) : ℤ) ≤ 601080390 := by
  have h1 : n.choose (n / 2) ≤ (32 : ℕ).choose (n / 2) := Nat.choose_le_choose _ hn
  have h2 : (32 : ℕ).choose (n / 2) ≤ (32 : ℕ).choose (32 / 2) := Nat.choose_le_middle _ _
  have h3 : (32 : ℕ).choose (32 / 2) = 601080390 := by decide
  exact_mod_cast (h1.trans h2).trans h3.le

/-- With `∀ x, |x| ≤ 2 ^ 2082 → ok x`, `n ≤ 32`, `D ≤ 60`, `0 ≤ a`, `a < 2 ^ D` and
`∀ j ≤ n, |h j| ≤ 2 ^ 127`: `LeafFits ok h n a (2 ^ D)`. -/
theorem leaf_caps {ok : ℤ → Prop} (hok : ∀ x, |x| ≤ 2 ^ 2082 → ok x) {h : ℕ → ℤ} {n : ℕ}
    {a : ℤ} {D : ℕ} (hn : n ≤ 32) (hD : D ≤ 60) (ha0 : 0 ≤ a) (ha : a < 2 ^ D)
    (bounded : ∀ j ≤ n, |h j| ≤ 2 ^ 127) : LeafFits ok h n a (2 ^ D) := by
  refine leafFits_of_majorant hok hn (by norm_num) bounded ha0 (by linarith) ?_ ?_
  · calc (2 : ℤ) ^ D ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hD
      _ ≤ 2 ^ 2082 := by norm_num
  · unfold leafMajorant
    have e1 : ((n : ℤ) + 1) ≤ 33 := by
      have : (n : ℤ) ≤ 32 := by exact_mod_cast hn
      linarith
    have e2 : ((2 : ℤ) ^ D) ^ n ≤ 2 ^ 1920 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have e3 := central_le hn
    calc ((n : ℤ) + 1) * 2 ^ 127 * (2 ^ D) ^ n * n.choose (n / 2)
        ≤ 33 * 2 ^ 127 * 2 ^ 1920 * 601080390 := by gcongr
      _ ≤ 2 ^ 2082 := by norm_num

/-- With `∀ x, |x| ≤ 2 ^ 424 → ok x`, `∀ i, |root i| ≤ 2 ^ 127`, `∀ i, |factor i| ≤ 2 ^ 127`,
`∀ i, ds < i → root i = 0`, `∀ i, dh < i → factor i = 0` and `α + β + 2 * ds + dh ≤ 32`:
`ProductFits ok root factor α β`. -/
theorem product_caps {ok : ℤ → Prop} (hok : ∀ x, |x| ≤ 2 ^ 424 → ok x) {root factor : ℕ → ℤ}
    (hS : ∀ i, |root i| ≤ 2 ^ 127) (hH : ∀ i, |factor i| ≤ 2 ^ 127) {ds dh α β : ℕ}
    (hs : ∀ i, ds < i → root i = 0) (hh : ∀ i, dh < i → factor i = 0)
    (degree : α + β + 2 * ds + dh ≤ 32) : ProductFits ok root factor α β := by
  refine productFits_of_le hok hS hH hs hh degree (by norm_num) ?_
  have : (2 : ℤ) ^ β ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℤ) ^ β * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 127))
      ≤ 2 ^ 32 * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 127)) := by gcongr
    _ ≤ 2 ^ 424 := by norm_num

/-- With `∀ x, |x| ≤ 2 ^ 191 → ok x`, `∀ i, |p i| ≤ 2 ^ 127` and `|k| ≤ 2 ^ 64`:
`StepFits ok p k 0 0 (fun _ => 0)`. -/
theorem scaled_caps {ok : ℤ → Prop} (hok : ∀ x, |x| ≤ 2 ^ 191 → ok x) {p : ℕ → ℤ} {k : ℤ}
    (hp : ∀ i, |p i| ≤ 2 ^ 127) (hk : |k| ≤ 2 ^ 64) : StepFits ok p k 0 0 (fun _ => 0) :=
  scaledFits_of_le hok hp (by
    calc |k| * 2 ^ 127 ≤ 2 ^ 64 * 2 ^ 127 := by gcongr
      _ = 2 ^ 191 := by norm_num)

/-- With `∀ x, |x| ≤ 2 ^ 2181 → ok x`, `n ≤ 32`, `∀ i, |p i| ≤ 2 ^ 127`, `|x| ≤ 2 ^ 64` and
`|y| ≤ 2 ^ 64`: `HornerFits ok p n x y`. -/
theorem horner_caps {ok : ℤ → Prop} (hok : ∀ x, |x| ≤ 2 ^ 2181 → ok x) {p : ℕ → ℤ} {n : ℕ}
    {x y : ℤ} (hn : n ≤ 32) (hp : ∀ i, |p i| ≤ 2 ^ 127) (hx : |x| ≤ 2 ^ 64)
    (hy : |y| ≤ 2 ^ 64) : HornerFits ok p n x y := by
  refine hornerFits_of_le hok hp hx hy (by norm_num) (by norm_num) ?_
  have e1 : ((n : ℤ) + 1) ≤ 33 := by
    have : (n : ℤ) ≤ 32 := by exact_mod_cast hn
    linarith
  have e2 : ((2 : ℤ) ^ 64) ^ n ≤ 2 ^ 2048 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((n : ℤ) + 1) * 2 ^ 127 * (2 ^ 64) ^ n ≤ 33 * 2 ^ 127 * 2 ^ 2048 := by gcongr
    _ ≤ 2 ^ 2181 := by norm_num

/-- With `D ≤ 60`, `D' ≤ 60`, `0 ≤ a`, `a < 2 ^ D`, `0 ≤ c` and `c ≤ 2 ^ D'`:
`|2 ^ i * 2| ≤ 2 ^ 120` for `i < D`, `|a * 2 ^ D'| ≤ 2 ^ 120`, `|c * 2 ^ D| ≤ 2 ^ 120` and
`|a + 1| ≤ 2 ^ 120`. -/
theorem cursor_caps {D D' : ℕ} (hD : D ≤ 60) (hD' : D' ≤ 60) {a c : ℤ} (ha0 : 0 ≤ a)
    (ha : a < 2 ^ D) (hc0 : 0 ≤ c) (hc : c ≤ 2 ^ D') :
    (∀ i < D, |(2 : ℤ) ^ i * 2| ≤ 2 ^ 120) ∧ |a * 2 ^ D'| ≤ 2 ^ 120 ∧ |c * 2 ^ D| ≤ 2 ^ 120 ∧
      |a + 1| ≤ 2 ^ 120 := by
  have p60 : (2 : ℤ) ^ D ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hD
  have p60' : (2 : ℤ) ^ D' ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hD'
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [abs_of_nonneg (by positivity)]
    calc a * 2 ^ D' ≤ 2 ^ 60 * 2 ^ 60 := by gcongr; linarith
      _ = 2 ^ 120 := by norm_num
  · rw [abs_of_nonneg (by positivity)]
    calc c * 2 ^ D ≤ 2 ^ 60 * 2 ^ 60 := by gcongr; linarith
      _ = 2 ^ 120 := by norm_num
  · rw [abs_of_nonneg (by linarith)]
    linarith [show (2 : ℤ) ^ 60 ≤ 2 ^ 120 by norm_num]

private theorem within_wide {e : ℕ} (he : e ≤ 2239) {x : ℤ} (hx : |x| ≤ 2 ^ e) :
    Within wideBound x := by
  unfold Within wideBound
  have : (2 : ℤ) ^ e ≤ 2 ^ 2239 := pow_le_pow_right₀ (by norm_num) he
  linarith [show (2 : ℤ) ^ 2239 ≤ 2 ^ 2240 - 1 by norm_num]

/-- W1, pure half. With every coefficient of `h`, `root`, `factor`, `p` at most `2 ^ 127` in
absolute value, `|k|, |x|, |y| ≤ 2 ^ 64`, `n ≤ 32`, `D ≤ 60`, `0 ≤ a`, `a < 2 ^ D`, degrees
`ds`, `dh` and `α + β + 2 * ds + dh ≤ 32`: `LeafFits`, `ProductFits`, the `k p` step and
`HornerFits` at `Within (2 ^ 2240 - 1)`. -/
theorem wide_caps {h root factor p : ℕ → ℤ} {n : ℕ} {a k x y : ℤ} {D ds dh α β : ℕ}
    (coefficients : ∀ i, |h i| ≤ 2 ^ 127 ∧ |root i| ≤ 2 ^ 127 ∧ |factor i| ≤ 2 ^ 127 ∧
      |p i| ≤ 2 ^ 127)
    (words : |k| ≤ 2 ^ 64 ∧ |x| ≤ 2 ^ 64 ∧ |y| ≤ 2 ^ 64)
    (hn : n ≤ 32) (hD : D ≤ 60) (ha0 : 0 ≤ a) (ha : a < 2 ^ D)
    (hs : ∀ i, ds < i → root i = 0) (hh : ∀ i, dh < i → factor i = 0)
    (degree : α + β + 2 * ds + dh ≤ 32) :
    LeafFits (Within wideBound) h n a (2 ^ D) ∧ ProductFits (Within wideBound) root factor α β ∧
      StepFits (Within wideBound) p k 0 0 (fun _ => 0) ∧
      HornerFits (Within wideBound) p n x y :=
  ⟨leaf_caps (fun _ hx => within_wide (by norm_num) hx) hn hD ha0 ha
      (fun j _ => (coefficients j).1),
    product_caps (fun _ hx => within_wide (by norm_num) hx) (fun i => (coefficients i).2.1)
      (fun i => (coefficients i).2.2.1) hs hh degree,
    scaled_caps (fun _ hx => within_wide (by norm_num) hx) (fun i => (coefficients i).2.2.2)
      words.1,
    horner_caps (fun _ hx => within_wide (by norm_num) hx) hn (fun i => (coefficients i).2.2.2)
      words.2.1 words.2.2⟩

end Navier.UnitSignCapture.Capacity
