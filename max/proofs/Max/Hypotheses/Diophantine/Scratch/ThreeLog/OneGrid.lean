import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneZero
import Mathlib.Tactic.LinearCombination

/-! # A line added to an asymmetric square

For a primitive pair, the additive coordinate is injective in a square
whose side does not exceed the larger absolute coefficient. Adding a
vertical line of length L gives a rectangle with side lengths q and
q + L - 1. The positive rational bases may be below one.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrid

open OneZero

set_option autoImplicit false
noncomputable section

abbrev Pair := ℤ × ℤ

abbrev Index := ℕ × ℕ

abbrev Square (q : ℕ) := Fin q × Fin q

abbrev Box (L q : ℕ) := Fin q × Fin (q + L - 1)

abbrev Selection (K L q : ℕ) := Row K L ↪ Box L q

def norm (b : Pair) := max b.1.natAbs b.2.natAbs

def coord (b : Pair) (j : Index) : ℤ := b.2 * j.1 - b.1 * j.2

def project (b : Pair) (α β : ℚ) (j : Index) : Node :=
  (coord b j, α ^ j.1 * β ^ j.2)

def base (b : Pair) (α β : ℚ) {q : ℕ} (j : Square q) :=
  project b α β (j.1, j.2)

def shift (b : Pair) (α β : ℚ) {L : ℕ} (i : Fin L) :=
  project b α β (0, i)

def index {L q : ℕ} (i : Box L q) : Index := (i.1, i.2)

def column (b : Pair) (α β : ℚ) {L q : ℕ} (j : Box L q) :=
  project b α β (index j)

variable {K L q : ℕ} {b : Pair} {α β : ℚ}

theorem parallel (hb : IsCoprime b.1 b.2) {r t : ℤ} (e : b.2 * r = b.1 * t) :
    ∃ k : ℤ, r = k * b.1 ∧ t = k * b.2 := by
  obtain ⟨u, v, h⟩ := hb
  refine ⟨u * r + v * t, ?_, ?_⟩
  · linear_combination v * e - r * h
  linear_combination -u * e - t * h

theorem injective (hb : IsCoprime b.1 b.2) (large : q ≤ norm b) :
    Function.Injective (fun i : Square q => coord b (i.1, i.2)) := by
  rintro ⟨r, j⟩ ⟨t, k⟩ h
  simp only [coord] at h
  have e : b.2 * ((r.val : ℤ) - t.val) = b.1 * ((j.val : ℤ) - k.val) := by linarith
  obtain ⟨a, ha, hc⟩ := parallel hb e
  by_cases hz : a = 0
  · simp only [hz, zero_mul, sub_eq_zero, Int.natCast_inj] at ha hc
    exact Prod.ext (Fin.ext ha) (Fin.ext hc)
  have ha' := congrArg Int.natAbs ha
  have hc' := congrArg Int.natAbs hc
  rw [Int.natAbs_mul] at ha' hc'
  have l := Nat.le_mul_of_pos_left b.1.natAbs (Int.natAbs_pos.mpr hz)
  have g := Nat.le_mul_of_pos_left b.2.natAbs (Int.natAbs_pos.mpr hz)
  unfold norm at large
  omega

theorem sample (hα : 0 < α) (hβ : 0 < β) (hne : β ≠ 1) (hb : IsCoprime b.1 b.2)
    (large : q ≤ norm b) (size : L * (K - 1) < q * q) :
    Samples K L (shift b α β) (base b α β (q := q)) := by
  refine ⟨fun i => ?_, ?_, fun j => ?_, ?_, ?_⟩
  · simp only [shift, project, pow_zero, one_mul]
    exact pow_pos hβ _
  · simpa only [shift, project, pow_zero, one_mul, Function.comp_def] using
      (pow_right_injective₀ hβ hne).comp (Fin.val_injective (n := L))
  · exact (mul_pos (pow_pos hα _) (pow_pos hβ _)).ne'
  · exact Int.cast_injective.comp (injective hb large)
  simpa only [Square, Fintype.card_prod, Fintype.card_fin] using size

theorem covers (b : Pair) (α β : ℚ) (i : Fin L) (j : Square q) :
    ∃ k : Box L q, column b α β k = join (shift b α β i) (base b α β j) := by
  refine ⟨(j.1, ⟨i.val + j.2.val, by omega⟩), ?_⟩
  ext <;> simp only [column, base, shift, project, join, coord, index, Nat.cast_add,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add, Nat.cast_zero,
    pow_add, pow_zero] <;> ring

def matrix (b : Pair) (α β : ℚ) (e : Selection K L q) : Matrix (Row K L) (Row K L) ℚ :=
  Matrix.of fun r j => entry r (column b α β (e j))

theorem minor (hα : 0 < α) (hβ : 0 < β) (hne : β ≠ 1) (hb : IsCoprime b.1 b.2)
    (large : q ≤ norm b) (size : L * (K - 1) < q * q) :
    ∃ e : Selection K L q, (matrix b α β e).det ≠ 0 :=
  OneZero.minor (sample hα hβ hne hb large size) (covers b α β)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrid
