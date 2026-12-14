import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.Semantics.NearestRounding

/-!
# The flat first-window tie pair

The initial uniform primitive has unit density. At face `j` its normalized flux is
`2 * j - 2 * j^2 / N`. This file uses the rational first-window model and the exact
nearest-even quotient on its nonnegative operands. Its scope is the adjacent first-source
jump at the selected faces.
-/

namespace Navier.ChronologicalCorrelation.ReachedTie

set_option autoImplicit false
set_option warningAsError true

open Navier.Semantics

def width (k : ℕ) : ℕ := 4 ^ k

def rootWidth (k : ℕ) : ℕ := 2 ^ k

def face (k : ℕ) : ℕ := width k / 4 + rootWidth k / 2

def tieWord (k : ℕ) : ℕ := 3 * width k / 8 + rootWidth k / 2

/-- The numerator of the exact normalized uniform flux at faces `j ≤ N`. -/
def fluxNumerator (N j : ℕ) : ℕ := 2 * j * (N - j)

def phase (N j : ℕ) : ℚ := (fluxNumerator N j : ℚ) / N

def word (N j : ℕ) : ℕ :=
  NearestRounding.quotient (fluxNumerator N j / N) (fluxNumerator N j % N) N

def residual (N j : ℕ) : ℚ := (word N j : ℚ) - phase N j

def spacing (N : ℕ) : ℚ := 1 / (N : ℚ)

def source (N j : ℕ) : ℚ := -spacing N * residual N j / 4

theorem width_pos (k : ℕ) : 0 < width k := by
  unfold width
  positivity

theorem spacing_pos {N : ℕ} (hN : 0 < N) : 0 < spacing N := by
  unfold spacing
  positivity

theorem rootWidth_sq (k : ℕ) : rootWidth k ^ 2 = width k := by
  calc
    rootWidth k ^ 2 = 2 ^ k * 2 ^ k := by rw [rootWidth, pow_two]
    _ = (2 * 2) ^ k := (mul_pow 2 2 k).symm
    _ = width k := rfl

private theorem rootWidth_ge {k : ℕ} (hk : 3 ≤ k) : 8 ≤ rootWidth k :=
  pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) hk

private theorem width_ge {k : ℕ} (hk : 3 ≤ k) : 64 ≤ width k :=
  pow_right_mono₀ (by decide : (1 : ℕ) ≤ 4) hk

/-- The selected faces and the two neighboring stencil columns are interior. -/
theorem selected_faces_interior {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ face k ∧ face k + 2 < width k := by
  have hs := rootWidth_ge hk
  have hN := width_ge hk
  have hm : 4 * rootWidth k ≤ width k := by
    rw [← rootWidth_sq k, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold face
  omega

private theorem selected_arithmetic {k : ℕ} (hk : 3 ≤ k) :
    (face k : ℚ) = (width k : ℚ) / 4 + (rootWidth k : ℚ) / 2 ∧
    (tieWord k : ℚ) = 3 * (width k : ℚ) / 8 + (rootWidth k : ℚ) / 2 ∧
    tieWord k % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hN : width (3 + m) = 64 * 4 ^ m := by rw [width, pow_add]; rfl
  have hs : rootWidth (3 + m) = 8 * 2 ^ m := by rw [rootWidth, pow_add]; rfl
  have hi : face (3 + m) = 16 * 4 ^ m + 4 * 2 ^ m := by
    unfold face
    rw [hN, hs]
    omega
  have hH : tieWord (3 + m) = 24 * 4 ^ m + 4 * 2 ^ m := by
    unfold tieWord
    rw [hN, hs]
    omega
  rw [hi, hH, hN, hs]
  refine ⟨?_, ?_, by omega⟩
  · push_cast
    ring
  · push_cast
    ring

theorem tieWord_even {k : ℕ} (hk : 3 ≤ k) : tieWord k % 2 = 0 :=
  (selected_arithmetic hk).2.2

theorem phase_eq {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    phase N j = 2 * (j : ℚ) - 2 * (j : ℚ) ^ 2 / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  simp only [phase, fluxNumerator, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj]
  field_simp [ne_of_gt hNq]

theorem phase_face {k : ℕ} (hk : 3 ≤ k) :
    phase (width k) (face k) = (tieWord k : ℚ) - 1 / 2 := by
  obtain ⟨hi, hH, _⟩ := selected_arithmetic hk
  have hpos : (0 : ℚ) < rootWidth k := by unfold rootWidth; positivity
  have hsq : (rootWidth k : ℚ) ^ 2 = (width k : ℚ) := by exact_mod_cast rootWidth_sq k
  have hface := (selected_faces_interior hk).2
  rw [phase_eq (width_pos k) (by omega), hi, hH, ← hsq]
  field_simp [ne_of_gt hpos]
  ring

theorem phase_next {k : ℕ} (hk : 3 ≤ k) :
    phase (width k) (face k + 1) =
      (tieWord k : ℚ) + 1 / 2 - 2 / (rootWidth k : ℚ) - 2 / (width k : ℚ) := by
  obtain ⟨hi, hH, _⟩ := selected_arithmetic hk
  have hpos : (0 : ℚ) < rootWidth k := by unfold rootWidth; positivity
  have hsq : (rootWidth k : ℚ) ^ 2 = (width k : ℚ) := by exact_mod_cast rootWidth_sq k
  have hface := (selected_faces_interior hk).2
  rw [phase_eq (width_pos k) (by omega), Nat.cast_succ, hi, hH, ← hsq]
  field_simp [ne_of_gt hpos]
  ring

private theorem correction_bounds {k : ℕ} (hk : 3 ≤ k) :
    0 < 2 / (rootWidth k : ℚ) + 2 / (width k : ℚ) ∧
    2 / (rootWidth k : ℚ) + 2 / (width k : ℚ) ≤ 9 / 32 := by
  have hs : (8 : ℚ) ≤ rootWidth k := by exact_mod_cast rootWidth_ge hk
  have hN : (64 : ℚ) ≤ width k := by exact_mod_cast width_ge hk
  constructor
  · positivity
  · have hs' : (2 : ℚ) / rootWidth k ≤ 2 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    have hN' : (2 : ℚ) / width k ≤ 2 / 64 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
    linarith only [hs', hN']

/-- The second operand lies strictly above the selected word and below the next midpoint. -/
theorem phase_next_bounds {k : ℕ} (hk : 3 ≤ k) :
    (tieWord k : ℚ) < phase (width k) (face k + 1) ∧
      phase (width k) (face k + 1) < (tieWord k : ℚ) + 1 / 2 := by
  rw [phase_next hk]
  obtain ⟨pos, bound⟩ := correction_bounds hk
  constructor <;> linarith only [pos, bound]

theorem word_nearestEven {N j : ℕ} (hN : 0 < N) :
    NearestRounding.NearestEven (fluxNumerator N j) N (word N j) := by
  unfold word
  exact NearestRounding.quotient_spec
    (by simpa only [Nat.mul_comm] using (Nat.div_add_mod (fluxNumerator N j) N).symm)
    (Nat.mod_lt _ hN)

private theorem nearestEven_of_even_distance {n d w : ℕ} (hd : 0 < d) (even : w % 2 = 0)
    (near : |(n : ℚ) / d - w| ≤ 1 / 2) : NearestRounding.NearestEven n d w := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hdiff : (n : ℚ) / d - w = ((n : ℚ) - (↑(w * d) : ℚ)) / d := by
    push_cast
    field_simp [ne_of_gt hdq]
  rw [hdiff, abs_div, abs_of_pos hdq] at near
  have hm := (div_le_iff₀ hdq).mp near
  have hdist : (Nat.dist n (w * d) : ℚ) = |(n : ℚ) - (↑(w * d) : ℚ)| := by
    rcases le_total n (w * d) with hlo | hhi
    · rw [Nat.dist_eq_sub_of_le hlo, Nat.cast_sub hlo,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlo))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hhi, Nat.cast_sub hhi,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hhi))]
  refine ⟨?_, fun _ => even⟩
  exact_mod_cast (show (2 : ℚ) * (Nat.dist n (w * d) : ℚ) ≤ d by
    rw [hdist]
    linarith only [hm])

theorem selected_words {k : ℕ} (hk : 3 ≤ k) :
    word (width k) (face k) = tieWord k ∧ word (width k) (face k + 1) = tieWord k := by
  have hN := width_pos k
  have hH := tieWord_even hk
  constructor
  · apply NearestRounding.unique hN (word_nearestEven hN)
    apply nearestEven_of_even_distance hN hH
    change |phase (width k) (face k) - (tieWord k : ℚ)| ≤ 1 / 2
    rw [phase_face hk, show (tieWord k : ℚ) - 1 / 2 - tieWord k = -(1 / 2) by ring]
    norm_num
  · apply NearestRounding.unique hN (word_nearestEven hN)
    apply nearestEven_of_even_distance hN hH
    change |phase (width k) (face k + 1) - (tieWord k : ℚ)| ≤ 1 / 2
    obtain ⟨lower, upper⟩ := phase_next_bounds hk
    rw [abs_of_nonneg (sub_nonneg.mpr lower.le)]
    linarith only [upper]

theorem selected_residuals {k : ℕ} (hk : 3 ≤ k) :
    residual (width k) (face k) = 1 / 2 ∧
      residual (width k) (face k + 1) =
        -1 / 2 + 2 / (rootWidth k : ℚ) + 2 / (width k : ℚ) := by
  obtain ⟨first, next⟩ := selected_words hk
  constructor
  · rw [residual, first, phase_face hk]
    ring
  · rw [residual, next, phase_next hk]
    ring

theorem residual_next_negative {k : ℕ} (hk : 3 ≤ k) :
    residual (width k) (face k + 1) < 0 := by
  rw [(selected_residuals hk).2]
  linarith only [(correction_bounds hk).2]

theorem source_jump_signed {k : ℕ} (hk : 3 ≤ k) :
    source (width k) (face k + 1) - source (width k) (face k) =
      spacing (width k) / 4 * (1 - 2 / (rootWidth k : ℚ) - 2 / (width k : ℚ)) := by
  obtain ⟨first, next⟩ := selected_residuals hk
  simp only [source, first, next]
  ring

theorem source_jump {k : ℕ} (hk : 3 ≤ k) :
    |source (width k) (face k) - source (width k) (face k + 1)| =
      spacing (width k) / 4 * (1 - 2 / (rootWidth k : ℚ) - 2 / (width k : ℚ)) := by
  rw [abs_sub_comm, source_jump_signed hk]
  apply abs_of_nonneg
  exact mul_nonneg (div_nonneg (spacing_pos (width_pos k)).le (by norm_num))
    (by linarith only [(correction_bounds hk).2])

theorem normalized_source_jump {k : ℕ} (hk : 3 ≤ k) :
    |source (width k) (face k) - source (width k) (face k + 1)| / spacing (width k) =
      (1 - 2 / (rootWidth k : ℚ) - 2 / (width k : ℚ)) / 4 := by
  rw [source_jump hk]
  apply (div_eq_iff (ne_of_gt (spacing_pos (width_pos k)))).2
  ring

theorem normalized_source_jump_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    (23 / 128 : ℚ) ≤
      |source (width k) (face k) - source (width k) (face k + 1)| / spacing (width k) := by
  rw [normalized_source_jump hk]
  linarith only [(correction_bounds hk).2]

theorem n64_exact :
    phase 64 20 = 55 / 2 ∧ phase 64 21 = 903 / 32 ∧
    word 64 20 = 28 ∧ word 64 21 = 28 ∧
    residual 64 20 = 1 / 2 ∧ residual 64 21 = -7 / 32 ∧
    |source 64 20 - source 64 21| = 23 / 8192 := by decide +kernel

end Navier.ChronologicalCorrelation.ReachedTie
