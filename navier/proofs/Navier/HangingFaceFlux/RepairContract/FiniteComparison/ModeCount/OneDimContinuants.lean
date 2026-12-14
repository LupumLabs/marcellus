import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimCondensation

/-! Inertia of five one-dimensional hat and bubble forms by integer continuants, in the kernel.

Integer data (`xForm_integer_continuants`, `3 ≤ p`, `0 < Q`). Position `s` of bubble chain `c` gets
the weight `chainWeight = 12 Q (2 o + 1)(2 o + 5) > 0`, `o` its offset, so the weighted chain has
diagonal `chainWeight² · chainDiag` and off-diagonal `chainWeight s · chainWeight (s + 1) ·
chainOff`; when these have denominator one they are the integers `chainDiagZ`, `chainOffZ`, and
the integer continuants `chainContZ` are the rational ones times `(∏_{i<k} chainWeight i)²`
(`cont_weight`). The hat block after condensation, times `12 Q ∏_c chainContZ c² > 0`, is the
integer tridiagonal matrix `hatDiagZ`, `hatOffZ`, built from `chainContZ`, `12 Q` times the hat
entries (`hatZ`) and the root weight times the root to hat entries (`rootZ`), all integers when
the stated denominators are one; its continuant `k` is the rational one times the `k`-th power of
that factor (`cont_smul`). Positive factors keep every sign (`variations_mul_pos`). So if those
denominators are one, the last integer continuant of every bubble chain and of the hat block is
nonzero, every `hatOffZ i`, `i < 3`, is nonzero, and the integer sign changes add up to `N`
(`intNeg`), then the form of `xForm p Q _` cast to `ℝ` has `sigPos = 3 p + 1 - N`, `sigNeg = N`
and a zero radical. The entries are the closed formulas of `OneDim.xForm`; no integral is
formalized.

Each theorem below checks these conditions with one `decide +kernel`:

| `p` | `Q` | dimension | `(sigPos, radical, sigNeg)` |
|---|---|---|---|
| 12 | 300 | 37 | (12, 0, 25) |
| 36 | 3468 | 109 | (38, 0, 71) |
| 88 | 41025612 = 12 · 43⁴ | 265 | (262, 0, 3) |
| 132 | 214207500 = 3 · 8450² | 397 | (394, 0, 3) |
| 132 | 53551875 = 3 · 4225² | 397 | (389, 0, 8) |

`xForm_12_continuants` recovers the counts `12` and `25` of the integer congruence check
`xForm_12_inertia`, and adds that the radical is zero. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

namespace OneDim

noncomputable section

open Finset Module

/-- Weight `12 Q (2 o + 1)(2 o + 5)` of position `s` of chain `c`, `o = chainOffset p c s`. -/
def chainWeight (p Q c s : ℕ) : ℚ :=
  12 * Q * (((2 * chainOffset p c s + 1) * (2 * chainOffset p c s + 5) : ℕ) : ℚ)

/-- `chainWeight p Q c s ^ 2 * chainDiag p Q hp c s`, read through its numerator. -/
def chainDiagZ (p Q : ℕ) (hp : 0 < p) (c s : ℕ) : ℤ :=
  (chainWeight p Q c s ^ 2 * chainDiag p Q hp c s).num

/-- `chainWeight p Q c s * chainWeight p Q c (s + 1) * chainOff p Q hp c s`, read through its
numerator. -/
def chainOffZ (p Q : ℕ) (hp : 0 < p) (c s : ℕ) : ℤ :=
  (chainWeight p Q c s * chainWeight p Q c (s + 1) * chainOff p Q hp c s).num

/-- Integer continuant `k` of chain `c`. -/
def chainContZ (p Q : ℕ) (hp : 0 < p) (c k : ℕ) : ℤ :=
  cont (chainDiagZ p Q hp c) (chainOffZ p Q hp c) k

/-- `12 Q` times entry `(h, h')` of `xForm` (`xAt`), read through its numerator. -/
def hatZ (p Q : ℕ) (hp : 0 < p) (h h' : ℕ) : ℤ := (12 * Q * xAt p Q hp h h').num

/-- The root weight of chain `c` times its root to `h` entry, read through its numerator. -/
def rootZ (p Q : ℕ) (hp : 0 < p) (c h : ℕ) : ℤ :=
  (chainWeight p Q c (chainLength p c - 1) *
    xAt p Q hp (chainCoord p c (chainLength p c - 1)) h).num

/-- Product of the squared last integer continuants of the six chains. -/
def contProd (p Q : ℕ) (hp : 0 < p) : ℤ :=
  ∏ c ∈ range 6, chainContZ p Q hp c (chainLength p c) ^ 2

/-- Integer hat shift: `∑_c chainContZ c (r - 1) (contProd / chainContZ c r) rootZ c h rootZ c h'`
with `r = chainLength p c`. -/
def hatShiftZ (p Q : ℕ) (hp : 0 < p) (h h' : ℕ) : ℤ :=
  ∑ c ∈ range 6, chainContZ p Q hp c (chainLength p c - 1) *
    (contProd p Q hp / chainContZ p Q hp c (chainLength p c)) * rootZ p Q hp c h * rootZ p Q hp c h'

/-- Diagonal of the integer hat block at `h < 4`, `0` otherwise. -/
def hatDiagZ (p Q : ℕ) (hp : 0 < p) (h : ℕ) : ℤ :=
  if h < 4 then contProd p Q hp * hatZ p Q hp h h - 12 * Q * hatShiftZ p Q hp h h else 0

/-- Entry of the integer hat block between `h` and `h + 1 < 4`, `0` otherwise. -/
def hatOffZ (p Q : ℕ) (hp : 0 < p) (h : ℕ) : ℤ :=
  if h + 1 < 4 then contProd p Q hp * hatZ p Q hp h (h + 1) - 12 * Q * hatShiftZ p Q hp h (h + 1)
  else 0

/-- Sign changes, after deleting zeros, of the integer continuants of the six chains and of the
integer hat block. -/
def intNeg (p Q : ℕ) (hp : 0 < p) : ℕ :=
  ∑ c ∈ range 6, variations ((List.range (chainLength p c + 1)).map (chainContZ p Q hp c)) +
    variations ((List.range 5).map (cont (hatDiagZ p Q hp) (hatOffZ p Q hp)))

theorem num_cast {q : ℚ} (h : q.den = 1) : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one h

/-- If `f k = w k * g k` in `ℚ` with every `w k > 0`, the integer sequence `f` and the rational
sequence `g` have the same sign changes. -/
theorem int_variations {r : ℕ} {f : ℕ → ℤ} {g : ℕ → ℚ} {w : ℕ → ℚ} (hw : ∀ k, 0 < w k)
    (hf : ∀ k, (f k : ℚ) = w k * g k) :
    variations ((List.range r).map f) = variations ((List.range r).map g) := by
  rw [← variations_map ((↑) : ℤ → ℚ) (fun x => by simp) (fun x => by simp), List.map_map]
  rw [show ((↑) : ℤ → ℚ) ∘ f = fun k => w k * g k from funext hf]
  exact variations_mul_pos g w hw r

/-- Inertia from integer continuants. For `3 ≤ p` and `0 < Q`: if every weighted chain entry,
every weighted root to hat entry and `12 Q` times every hat entry `(h, h)`, `h < 4`, and
`(h, h + 1)`, `h < 3`, has denominator one, every `chainContZ c (chainLength p c)`, `c < 6`, is
nonzero, `hatOffZ i ≠ 0` for `i < 3`, the last integer hat continuant is nonzero and
`intNeg p Q hp = N`, then the form of `xForm p Q hp` cast to `ℝ` has `sigPos = 3 p + 1 - N`,
`sigNeg = N` and a zero radical. -/
theorem xForm_integer_continuants (p Q N : ℕ) (hp : 0 < p) (h3 : 3 ≤ p) (hQ : 0 < Q)
    (h : (∀ c < 6, ∀ s < chainLength p c,
        (chainWeight p Q c s ^ 2 * chainDiag p Q hp c s).den = 1 ∧
        (chainWeight p Q c s * chainWeight p Q c (s + 1) * chainOff p Q hp c s).den = 1) ∧
      (∀ c < 6, ∀ h < 4, (chainWeight p Q c (chainLength p c - 1) *
        xAt p Q hp (chainCoord p c (chainLength p c - 1)) h).den = 1) ∧
      (∀ h < 4, (12 * Q * xAt p Q hp h h : ℚ).den = 1) ∧
      (∀ h < 3, (12 * Q * xAt p Q hp h (h + 1) : ℚ).den = 1) ∧
      (∀ c < 6, chainContZ p Q hp c (chainLength p c) ≠ 0) ∧ (∀ i < 3, hatOffZ p Q hp i ≠ 0) ∧
      cont (hatDiagZ p Q hp) (hatOffZ p Q hp) 4 ≠ 0 ∧ intNeg p Q hp = N) :
    sigPos (xReal p Q hp).toQuadraticForm' = 3 * p + 1 - N ∧
      sigNeg (xReal p Q hp).toQuadraticForm' = N ∧
      finrank ℝ (xReal p Q hp).toQuadraticForm'.radical = 0 := by
  obtain ⟨hchain, hroot, hdiag, hoff, hK, hhat, hlast, hN⟩ := h
  have hw : ∀ c s, 0 < chainWeight p Q c s := fun c s => by unfold chainWeight; positivity
  -- integer chain data are the weighted rational data
  have hdz : ∀ c < 6, ∀ s, (chainDiagZ p Q hp c s : ℚ) =
      chainWeight p Q c s ^ 2 * chainDiag p Q hp c s := fun c hc s => by
    by_cases hs : s < chainLength p c
    · exact num_cast (hchain c hc s hs).1
    · simp [chainDiagZ, chainDiag, hs]
  have hez : ∀ c < 6, ∀ s, (chainOffZ p Q hp c s : ℚ) =
      chainWeight p Q c s * chainWeight p Q c (s + 1) * chainOff p Q hp c s := fun c hc s => by
    by_cases hs : s + 1 < chainLength p c
    · exact num_cast (hchain c hc s (by omega)).2
    · simp [chainOffZ, chainOff, hs]
  have hcz : ∀ c < 6, ∀ k, (chainContZ p Q hp c k : ℚ) =
      (∏ i ∈ range k, chainWeight p Q c i) ^ 2 * cont (chainDiag p Q hp c) (chainOff p Q hp c) k :=
    fun c hc k => by
      rw [chainContZ, ← cont_weight, ← eq_intCast (Int.castRingHom ℚ), ← cont_map]
      congr 1 <;> funext s <;> simp [hdz c hc s, hez c hc s]
  have hP : ∀ c k, 0 < (∏ i ∈ range k, chainWeight p Q c i) ^ 2 := fun c k =>
    pow_pos (prod_pos fun i _ => hw c i) 2
  have hcont : ∀ c < 6, cont (chainDiag p Q hp c) (chainOff p Q hp c) (chainLength p c) ≠ 0 :=
    fun c hc h0 => hK c hc (by
      have := hcz c hc (chainLength p c)
      rw [h0, mul_zero] at this
      exact_mod_cast this)
  -- the root ratio in integer continuants
  have hlen : ∀ c, chainLength p c = chainLength p c - 1 + 1 := fun c => by
    have := chainLength_pos (c := c) h3
    omega
  have hratio : ∀ c < 6, chainRatio p Q hp c = (chainContZ p Q hp c (chainLength p c - 1) : ℚ) *
      chainWeight p Q c (chainLength p c - 1) ^ 2 / chainContZ p Q hp c (chainLength p c) :=
    fun c hc => by
      have hprod : ∏ i ∈ range (chainLength p c), chainWeight p Q c i =
          (∏ i ∈ range (chainLength p c - 1), chainWeight p Q c i) *
            chainWeight p Q c (chainLength p c - 1) := by
        conv_lhs => rw [hlen c]
        exact prod_range_succ _ _
      have h1 := (prod_pos fun i (_ : i ∈ range (chainLength p c - 1)) => hw c i).ne'
      have h2 := (hw c (chainLength p c - 1)).ne'
      have h4 := hcont c hc
      rw [chainRatio, rootRatio, if_neg (by have := chainLength_pos (c := c) h3; omega),
        hcz c hc, hcz c hc, hprod]
      field_simp
  -- the hat block in integers
  have hKq : ∀ c < 6, (chainContZ p Q hp c (chainLength p c) : ℚ) ≠ 0 := fun c hc => by
    exact_mod_cast hK c hc
  have hdvd : ∀ c < 6, chainContZ p Q hp c (chainLength p c) ∣ contProd p Q hp := fun c hc =>
    (dvd_pow_self _ two_ne_zero).trans (dvd_prod_of_mem _ (mem_range.mpr hc))
  have hshift : ∀ h h', h < 4 → h' < 4 →
      (hatShiftZ p Q hp h h' : ℚ) = contProd p Q hp * hatShift p Q hp 6 h h' :=
    fun h h' hh hh' => by
    rw [hatShiftZ, hatShift, mul_sum]
    push_cast
    refine sum_congr rfl fun c hc => ?_
    have hc6 := mem_range.mp hc
    rw [Int.cast_div (hdvd c hc6) (hKq c hc6), hratio c hc6]
    simp only [rootZ, num_cast (hroot c hc6 h hh), num_cast (hroot c hc6 h' hh')]
    have := hKq c hc6
    field_simp
  set L : ℚ := 12 * Q * contProd p Q hp with hL
  have hL0 : 0 < L := by
    rw [hL]
    have : 0 < (contProd p Q hp : ℚ) := by
      rw [contProd]
      push_cast
      exact prod_pos fun c hc => by have := hKq c (mem_range.mp hc); positivity
    positivity
  have hhd : ∀ h, (hatDiagZ p Q hp h : ℚ) = L * hatDiag p Q hp h := fun h => by
    unfold hatDiagZ hatDiag
    split_ifs with hh
    · push_cast
      rw [hatZ, num_cast (hdiag h hh), hshift h h hh hh, hL]
      ring
    · simp
  have hho : ∀ h, (hatOffZ p Q hp h : ℚ) = L * hatOff p Q hp h := fun h => by
    unfold hatOffZ hatOff
    split_ifs with hh
    · push_cast
      rw [hatZ, num_cast (hoff h (by omega)), hshift h (h + 1) (by omega) hh, hL]
      ring
    · simp
  have hhz : ∀ k, (cont (K := ℤ) (hatDiagZ p Q hp) (hatOffZ p Q hp) k : ℚ) =
      L ^ k * cont (hatDiag p Q hp) (hatOff p Q hp) k := fun k => by
    rw [← cont_smul, ← eq_intCast (Int.castRingHom ℚ), ← cont_map]
    congr 1 <;> funext s <;> simp [hhd, hho]
  -- the rational hypotheses and counts
  have hhat' : ∀ i < 3, hatOff p Q hp i ≠ 0 := fun i hi h0 => hhat i hi (by
    have := hho i
    rw [h0, mul_zero] at this
    exact_mod_cast this)
  have hnull : chainNull p Q hp = 0 := by
    rw [chainNull, if_neg fun h0 => hlast (by
      have := hhz 4
      rw [h0, mul_zero] at this
      exact_mod_cast this)]
  have hneg : chainNeg p Q hp = N := by
    rw [← hN, chainNeg, intNeg]
    congr 1
    · refine sum_congr rfl fun c hc => ?_
      rw [chainVar, contList, int_variations (hP c) (hcz c (mem_range.mp hc))]
    · rw [contList, int_variations (fun k => pow_pos hL0 k) hhz]
  obtain ⟨n0, z0, s0⟩ := xForm_continuants p Q hp h3 hcont hhat'
  rw [hneg, hnull] at *
  exact ⟨by omega, n0, z0⟩

/-- `xForm 12 300 _`, dimension `37`: `sigPos = 12`, `sigNeg = 25`, radical `0`. -/
theorem xForm_12_continuants :
    sigPos (xReal 12 300 (by norm_num)).toQuadraticForm' = 12 ∧
      sigNeg (xReal 12 300 (by norm_num)).toQuadraticForm' = 25 ∧
      finrank ℝ (xReal 12 300 (by norm_num)).toQuadraticForm'.radical = 0 :=
  xForm_integer_continuants 12 300 25 _ (by norm_num) (by norm_num) (by decide +kernel)

/-- `xForm 36 3468 _`, dimension `109`: `sigPos = 38`, `sigNeg = 71`, radical `0`. -/
theorem xForm_36_continuants :
    sigPos (xReal 36 3468 (by norm_num)).toQuadraticForm' = 38 ∧
      sigNeg (xReal 36 3468 (by norm_num)).toQuadraticForm' = 71 ∧
      finrank ℝ (xReal 36 3468 (by norm_num)).toQuadraticForm'.radical = 0 :=
  xForm_integer_continuants 36 3468 71 _ (by norm_num) (by norm_num) (by decide +kernel)

/-- `xForm 88 41025612 _`, dimension `265`: `sigPos = 262`, `sigNeg = 3`, radical `0`. -/
theorem xForm_88_continuants :
    sigPos (xReal 88 41025612 (by norm_num)).toQuadraticForm' = 262 ∧
      sigNeg (xReal 88 41025612 (by norm_num)).toQuadraticForm' = 3 ∧
      finrank ℝ (xReal 88 41025612 (by norm_num)).toQuadraticForm'.radical = 0 :=
  xForm_integer_continuants 88 41025612 3 _ (by norm_num) (by norm_num) (by decide +kernel)

/-- `xForm 132 214207500 _`, dimension `397`: `sigPos = 394`, `sigNeg = 3`, radical `0`. -/
theorem xForm_132_continuants :
    sigPos (xReal 132 214207500 (by norm_num)).toQuadraticForm' = 394 ∧
      sigNeg (xReal 132 214207500 (by norm_num)).toQuadraticForm' = 3 ∧
      finrank ℝ (xReal 132 214207500 (by norm_num)).toQuadraticForm'.radical = 0 :=
  xForm_integer_continuants 132 214207500 3 _ (by norm_num) (by norm_num) (by decide +kernel)

/-- `xForm 132 53551875 _`, dimension `397`: `sigPos = 389`, `sigNeg = 8`, radical `0`. -/
theorem xForm_132_quarter_continuants :
    sigPos (xReal 132 53551875 (by norm_num)).toQuadraticForm' = 389 ∧
      sigNeg (xReal 132 53551875 (by norm_num)).toQuadraticForm' = 8 ∧
      finrank ℝ (xReal 132 53551875 (by norm_num)).toQuadraticForm'.radical = 0 :=
  xForm_integer_continuants 132 53551875 8 _ (by norm_num) (by norm_num) (by decide +kernel)

end

end OneDim

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
