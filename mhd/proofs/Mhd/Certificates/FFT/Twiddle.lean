import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Sqrt

/-! Integer enclosures of dyadic roots of unity by repeated half angles. -/

namespace Mhd.Certificates.FFT

open Real

private def root (n : ℤ) : ℤ := Nat.sqrt (n.toNat / 2)

private theorem root_spec {n : ℤ} (hn : 0 ≤ n) :
    2 * (root n : ℝ) ^ 2 ≤ n ∧ (n : ℝ) ≤ 2 * ((root n : ℝ) + 1) ^ 2 := by
  have hl := Nat.sqrt_le' (n.toNat / 2)
  have hr := Nat.lt_succ_sqrt' (n.toNat / 2)
  rw [Nat.succ_eq_add_one] at hr
  have h : 2 * (n.toNat / 2).sqrt ^ 2 ≤ n.toNat ∧
      n.toNat ≤ 2 * ((n.toNat / 2).sqrt + 1) ^ 2 := by omega
  unfold root
  have hc : (n : ℝ) = n.toNat := by exact_mod_cast (Int.toNat_of_nonneg hn).symm
  rw [hc]
  exact_mod_cast h

private structure Covers (u : ℤ) (p : ℤ × ℤ) (x : ℝ) : Prop where
  left : -u ≤ p.1
  right : p.2 ≤ u
  lower : (p.1 : ℝ) ≤ x
  upper : x ≤ (p.2 : ℝ)

private def half (u : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (root (u * (u + p.1)), min u (root (u * (u + p.2)) + 1))

private theorem half_spec {u : ℤ} {p : ℤ × ℤ} {x : ℝ} (hu : 0 < u)
    (hp : Covers u p (u * cos (2 * x))) (hx : 0 ≤ cos x) :
    Covers u (half u p) (u * cos x) := by
  have h : p.1 ≤ p.2 := by exact_mod_cast hp.lower.trans hp.upper
  have ha := hp.left
  have hl := (root_spec (mul_nonneg hu.le (show 0 ≤ u + p.1 by omega))).1
  have hr := (root_spec (mul_nonneg hu.le (show 0 ≤ u + p.2 by omega))).2
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu.le
  have he : (u : ℝ) * (u + u * cos (2 * x)) = 2 * (u * cos x) ^ 2 := by
    rw [cos_two_mul]
    ring
  rw [Int.cast_mul, Int.cast_add] at hl hr
  unfold half
  refine ⟨(neg_nonpos.mpr hu.le).trans (Int.natCast_nonneg _), min_le_left _ _, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hu' hx)
    apply le_of_mul_le_mul_left _ (zero_lt_two' ℝ)
    rw [← he]
    exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add_right hp.lower _) hu')
  · rw [Int.cast_min, Int.cast_add, Int.cast_one]
    refine le_min (mul_le_of_le_one_right hu' (cos_le_one _)) ?_
    apply le_of_sq_le_sq _ (by unfold root; positivity)
    apply le_of_mul_le_mul_left _ (zero_lt_two' ℝ)
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hp.upper _) hu').trans hr

private def reflect (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, -p.1)

private theorem Covers.reflect_spec {u : ℤ} {p : ℤ × ℤ} {x : ℝ}
    (h : Covers u p x) : Covers u (reflect p) (-x) := by
  refine ⟨neg_le_neg h.right, neg_le.mp h.left, ?_, ?_⟩
  · simpa [reflect] using neg_le_neg h.upper
  · simpa [reflect] using neg_le_neg h.lower

private noncomputable def halfPhase (k j : ℕ) : ℝ := j * π / 2 ^ k

private theorem halfPhase_sub {i j : ℕ} (k : ℕ) (h : j ≤ i) :
    halfPhase k (i - j) = halfPhase k i - halfPhase k j := by
  rw [halfPhase, halfPhase, halfPhase, Nat.cast_sub h, sub_mul, sub_div]

private theorem halfPhase_pi (k : ℕ) : halfPhase k (2 ^ k) = π := by
  rw [halfPhase, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private theorem halfPhase_half (k j : ℕ) : halfPhase (k + 1) j = halfPhase k j / 2 := by
  rw [halfPhase, halfPhase, pow_succ]
  field_simp

private theorem first_quadrant {k j : ℕ} (hj : j < 2 ^ k) :
    0 ≤ cos (halfPhase (k + 1) j) := by
  have h : halfPhase k j ≤ π := by
    rw [halfPhase, div_le_iff₀ (by positivity), mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) pi_pos.le
  rw [halfPhase_half]
  exact cos_nonneg_of_neg_pi_div_two_le_of_le
    ((neg_nonpos.mpr (by positivity)).trans (by unfold halfPhase; positivity))
    (by linarith)

private def stepCos (u : ℤ) (k : ℕ) (prev : ℕ → ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  let q := 1 <<< k
  if j = 0 then (u, u)
  else if j = q then (0, 0)
  else if j < q then half u (prev j)
  else reflect (half u (prev (2 * q - j)))

private def cosine (u : ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0 => fun _ => (u, u)
  | k + 1 => stepCos u k (cosine u k)

private theorem cosine_spec {u : ℤ} {k j : ℕ} (hu : 0 < u) (hj : j < 2 ^ k) :
    Covers u (cosine u k j) (u * cos (halfPhase k j)) := by
  have one (l : ℕ) : Covers u (u, u) (u * cos (halfPhase l 0)) := by
    simp only [halfPhase, Nat.cast_zero, zero_mul, zero_div, cos_zero, mul_one]
    exact ⟨by dsimp; omega, le_rfl, le_rfl, le_rfl⟩
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    exact one 0
  | succ k ih =>
    have step {i : ℕ} (hi : i < 2 ^ k) :
        Covers u (half u (cosine u k i)) (u * cos (halfPhase (k + 1) i)) := by
      apply half_spec hu _ (first_quadrant hi)
      rw [halfPhase_half, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact ih hi
    rw [cosine]
    simp only [stepCos, Nat.one_shiftLeft]
    split
    · subst j
      exact one _
    split
    · subst j
      rw [halfPhase_half, halfPhase_pi, cos_pi_div_two, mul_zero]
      exact ⟨neg_nonpos.mpr hu.le, hu.le, by simp, by simp⟩
    split
    · exact step (by assumption)
    · have hi : 2 * 2 ^ k - j < 2 ^ k := by rw [pow_succ] at hj; omega
      have h := (step hi).reflect_spec
      rw [← pow_succ', halfPhase_sub _ hj.le, halfPhase_pi, cos_pi_sub, mul_neg, neg_neg] at h
      rw [← pow_succ']
      exact h

private def shiftCos (c : ℕ → ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (0, 0)
  | k + 1, j =>
    let q := 1 <<< k
    c (if j ≤ q then q - j else j - q)

private theorem sine_spec {u : ℤ} {k j : ℕ} (hu : 0 < u) (hj : j < 2 ^ k) :
    Covers u (shiftCos (cosine u k) k j) (u * sin (halfPhase k j)) := by
  cases k with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp only [shiftCos, halfPhase, Nat.cast_zero, zero_mul, zero_div, sin_zero, mul_zero]
    exact ⟨neg_nonpos.mpr hu.le, hu.le, by simp, by simp⟩
  | succ k =>
    have h : halfPhase (k + 1) (2 ^ k) = π / 2 := by rw [halfPhase_half, halfPhase_pi]
    rw [← cos_pi_div_two_sub, ← h]
    simp only [shiftCos, Nat.one_shiftLeft]
    split
    next hj' =>
      rw [← halfPhase_sub _ hj']
      apply cosine_spec hu
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega
    next hj' =>
      rw [← cos_neg, neg_sub, ← halfPhase_sub _ (le_of_not_ge hj')]
      exact cosine_spec hu (by omega)

private def fromCos (c : ℕ → ℤ × ℤ) (k j : ℕ) : (ℤ × ℤ) × ℤ :=
  let x := c j
  let y := shiftCos c k j
  ((x.1, y.1), max (x.2 - x.1) (y.2 - y.1))

/-- Scaled lower endpoints for the positive-sign root and a common width. -/
def twiddle (u : ℤ) (k j : ℕ) : (ℤ × ℤ) × ℤ :=
  fromCos (cosine u k) k j

private theorem Covers.bounds {u w : ℤ} {p : ℤ × ℤ} {x : ℝ}
    (hp : Covers u p x) (hw : p.2 - p.1 ≤ w) :
    |p.1| ≤ u ∧ |x - (p.1 : ℝ)| ≤ (w : ℝ) := by
  have h : p.1 ≤ p.2 := by exact_mod_cast hp.lower.trans hp.upper
  refine ⟨abs_le.mpr ⟨hp.left, h.trans hp.right⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hp.lower)]
  exact (sub_le_sub_right hp.upper _).trans (by exact_mod_cast hw)

theorem twiddle_spec {u : ℤ} {k j : ℕ} (hu : 0 < u) (hj : j < 2 ^ k) :
    let t := twiddle u k j
    let θ := (j : ℝ) * (2 * π) / (2 : ℝ) ^ (k + 1)
    |t.1.1| ≤ u ∧ |t.1.2| ≤ u ∧
    |(u : ℝ) * cos θ - (t.1.1 : ℝ)| ≤ (t.2 : ℝ) ∧
    |(u : ℝ) * sin θ - (t.1.2 : ℝ)| ≤ (t.2 : ℝ) := by
  have hc := (cosine_spec hu hj).bounds
    (le_max_left _ ((shiftCos (cosine u k) k j).2 - (shiftCos (cosine u k) k j).1))
  have hs := (sine_spec hu hj).bounds
    (le_max_right ((cosine u k j).2 - (cosine u k j).1) _)
  have hθ : (j : ℝ) * (2 * π) / (2 : ℝ) ^ (k + 1) = halfPhase k j := by
    rw [halfPhase, pow_succ]
    field_simp
  dsimp only
  rw [hθ]
  exact ⟨hc.1, hs.1, hc.2, hs.2⟩

private def grid (u : ℤ) : ℕ → Array (ℤ × ℤ)
  | 0 => #[(u, u)]
  | k + 1 =>
    let prev := grid u k
    Array.ofFn fun j : Fin (2 ^ (k + 1)) => stepCos u k (fun i => prev.getD i 0) j

private theorem grid_get (u : ℤ) {k j : ℕ} (hj : j < 2 ^ k) :
    (grid u k).getD j 0 = cosine u k j := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp [grid, Array.getD, cosine]
  | succ k ih =>
    rw [grid, cosine]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hj, Option.getD_some]
    simp only [stepCos, Nat.one_shiftLeft]
    split
    · rfl
    split
    · rfl
    split
    · rw [← Array.getD_eq_getD_getElem?, ih (by assumption)]
    · rw [pow_succ] at hj
      rw [← Array.getD_eq_getD_getElem?, ih (by omega)]

/-- Build a stage in linear work, sharing each previous grid across all half angles. -/
def table (u : ℤ) (k : ℕ) : Array ((ℤ × ℤ) × ℤ) :=
  let c := grid u k
  Array.ofFn fun j : Fin (2 ^ k) => fromCos (fun i => c.getD i 0) k j

theorem table_eq (u : ℤ) (k : ℕ) :
    table u k = Array.ofFn fun j : Fin (2 ^ k) => twiddle u k j := by
  unfold table twiddle
  apply congrArg (Array.ofFn (n := 2 ^ k))
  funext j
  have h : shiftCos (fun i => (grid u k).getD i 0) k j = shiftCos (cosine u k) k j := by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [shiftCos, Nat.one_shiftLeft]
      apply grid_get
      split
      · exact (Nat.sub_le _ _).trans_lt (pow_lt_pow_right₀ (by decide) k.lt_succ_self)
      · exact (Nat.sub_le _ _).trans_lt j.isLt
  simp only [fromCos, h, grid_get u j.isLt]

end Mhd.Certificates.FFT
