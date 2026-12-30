import Max.Hypotheses.PolyMax.Packing.Incidence.Path
import Mathlib.Data.Int.Interval

/-! # A common lattice of coordinate lines

Use shifts (a,b,a+b) instead of three independent translations. Any two
transverse shifts determine a and b. Once the lattice line and its two
coordinate labels are given, the shift is therefore unique.
-/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Metric Finset

set_option autoImplicit false
noncomputable section

abbrev Axis := Fin 3 × ℤ × ℤ

def grid (R h : ℝ) : Finset Axis :=
  let I := Icc (-⌊R/h⌋) ⌊R/h⌋
  univ ×ˢ (I ×ˢ I)

/-- The two integer coordinates of a lattice line are listed cyclically
after the axis of the line. -/
def Hits (c : Space) (h : ℝ) (u : Space → ℝ) (E : Set Space) (l : Axis) : Prop :=
  ∃ y ∈ E, u y = 0 ∧
    y (l.1+1) = c (l.1+1) + h * l.2.1 ∧ y (l.1+2) = c (l.1+2) + h * l.2.2

variable {c x : Space} {R h s w : ℝ} {u : Space → ℝ}

theorem grid_card (hh : 0 < h) (small : h ≤ R) :
    ((grid R h).card : ℝ) ≤ 27 * (R / h) ^ 2 := by
  have lo : 1 ≤ R / h := (one_le_div hh).mpr small
  have e : (0:ℤ) ≤ ⌊R/h⌋ := Int.floor_nonneg.mpr (by linarith)
  have bound : ((Icc (-⌊R/h⌋) ⌊R/h⌋).card : ℝ) ≤ 3 * (R/h) := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (R/h)]
  simp only [grid, card_product, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  rw [← sq]
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2]

private def shifts (w h : ℝ) : Finset (ℕ × ℕ) :=
  let K := ⌈w / (64*h)⌉₊
  range K ×ˢ range K

private def offset (t : ℕ × ℕ) (i : Fin 3) : ℤ :=
  ![(t.1:ℤ), (t.2:ℤ), (t.1:ℤ) + (t.2:ℤ)] i

private theorem offset_inj (i : Fin 3) {t v : ℕ × ℕ}
    (one : offset t (i+1) = offset v (i+1))
    (two : offset t (i+2) = offset v (i+2)) : t = v := by
  fin_cases i
  · change (t.2:ℤ) = v.2 at one
    change (t.1:ℤ) + t.2 = (v.1:ℤ) + v.2 at two
    exact Prod.ext (by omega) (by omega)
  · change (t.1:ℤ) + t.2 = (v.1:ℤ) + v.2 at one
    change (t.1:ℤ) = v.1 at two
    exact Prod.ext (by omega) (by omega)
  · change (t.1:ℤ) = v.1 at one
    change (t.2:ℤ) = v.2 at two
    exact Prod.ext (by omega) (by omega)

private def index (c : Space) (h : ℝ) (t : ℕ × ℕ) (i : Fin 3) (z : ℝ) : ℤ :=
  ⌊(z - c i) / h⌋ + offset t i

private theorem round_close (hh : 0 < h) (small : h ≤ w/32)
    (c : Space) {t : ℕ × ℕ} (ht : t ∈ shifts w h) (i : Fin 3) (z : ℝ) :
    |c i + h * index c h t i z - z| ≤ w/32 := by
  obtain ⟨ha, hb⟩ := mem_product.mp ht
  have ta := Nat.lt_ceil.mp (mem_range.mp ha)
  have tb := Nat.lt_ceil.mp (mem_range.mp hb)
  have bd : 0 ≤ (offset t i : ℝ) ∧ (offset t i : ℝ) < w / (32*h) := by
    have a := Nat.cast_nonneg (α := ℝ) t.1
    have b := Nat.cast_nonneg (α := ℝ) t.2
    rw [show w / (32*h) = w / (64*h) + w / (64*h) by ring]
    fin_cases i
    · change 0 ≤ ((t.1:ℤ):ℝ) ∧ ((t.1:ℤ):ℝ) < _
      push_cast
      constructor <;> linarith
    · change 0 ≤ ((t.2:ℤ):ℝ) ∧ ((t.2:ℤ):ℝ) < _
      push_cast
      constructor <;> linarith
    · change 0 ≤ (((t.1:ℤ) + t.2:ℤ):ℝ) ∧ (((t.1:ℤ) + t.2:ℤ):ℝ) < _
      push_cast
      constructor <;> linarith
  have hi := (le_div_iff₀ hh).mp (Int.floor_le ((z-c i)/h))
  have lo := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((z-c i)/h))
  rw [index, Int.cast_add]
  apply abs_le.mpr
  constructor <;> linarith [(lt_div_iff₀ (by positivity : 0 < 32*h)).mp bd.2,
    mul_nonneg hh.le bd.1]

private theorem index_mem (hh : 0 < h) {y : Space} (hy : y ∈ ball c R)
    {i : Fin 3} {m : ℤ} (eq : y i = c i + h * m) :
    m ∈ Icc (-⌊R/h⌋) ⌊R/h⌋ := by
  have d := (PiLp.dist_apply_le y c i).trans (mem_ball.mp hy).le
  rw [Real.dist_eq, eq, add_sub_cancel_left] at d
  rw [mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, le_div_iff₀ hh, le_div_iff₀ hh]
  obtain ⟨lo, hi⟩ := abs_le.mp d
  constructor <;> linarith

open scoped Classical in
/-- The shell alone forces at least (w/(64h))²/9 different incidences.
The factor nine permits three labels in each transverse coordinate. -/
theorem Signs.lower (signs : Signs u x s w) (hh : 0 < h) (small : h ≤ w/32)
    (inside : shell x s w ⊆ ball c R)
    (cont : ∀ y ∈ shell x s w, ContinuousAt u y) :
    (w / (64*h))^2 ≤ 9 * (((grid R h).filter (Hits c h u (shell x s w))).card : ℝ) := by
  classical
  obtain ⟨v, cross⟩ := signs.cross (by linarith) cont
  let B := (grid R h).filter (Hits c h u (shell x s w))
  let tags := B ×ˢ (univ : Finset (Fin 3 × Fin 3))
  let key (t : ℕ × ℕ) (i j : Fin 3) := index c h t i (v i j)
  have pick (t) (ht : t ∈ shifts w h) :
      ∃ a ∈ tags, a.1.2.1 = key t (a.1.1+1) a.2.1 ∧ a.1.2.2 = key t (a.1.1+2) a.2.2 := by
    obtain ⟨y, hy, zero, i, transverse⟩ :=
      cross (fun k z => c k + h * index c h t k z) (round_close hh small c ht)
    obtain ⟨j, ej⟩ := transverse (i+1) (by fin_cases i <;> decide)
    obtain ⟨k, ek⟩ := transverse (i+2) (by fin_cases i <;> decide)
    let l : Axis := (i, key t (i+1) j, key t (i+2) k)
    refine ⟨(l, j, k), mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, mem_univ _⟩, rfl, rfl⟩
    · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
        ⟨index_mem hh (inside hy) ej, index_mem hh (inside hy) ek⟩⟩
    exact ⟨y, hy, zero, ej, ek⟩
  let f (t : ℕ × ℕ) := if e : t ∈ shifts w h then (pick t e).choose else default
  have spec (t) (ht : t ∈ shifts w h) :
      f t ∈ tags ∧ (f t).1.2.1 = key t ((f t).1.1+1) (f t).2.1 ∧
        (f t).1.2.2 = key t ((f t).1.1+2) (f t).2.2 := by
    rw [show f t = _ from dif_pos ht]
    exact (pick t ht).choose_spec
  have card : (shifts w h).card ≤ tags.card := by
    refine card_le_card_of_injOn f (fun t ht => (spec t ht).1) ?_
    intro t ht z hz e
    have a := (spec t ht).2
    have b := (spec z hz).2
    rw [e] at a
    exact offset_inj (f z).1.1 (add_left_cancel (a.1.symm.trans b.1))
      (add_left_cancel (a.2.symm.trans b.2))
  have hw : 0 < w := by linarith
  have low := pow_le_pow_left₀ (by positivity)
    (Nat.le_ceil (w/(64*h))) 2
  refine low.trans ?_
  simp only [shifts, tags, card_product, card_range, card_univ, Fintype.card_prod,
    Fintype.card_fin] at card
  rw [sq, mul_comm 9]
  exact_mod_cast card

end
end Max.Hypotheses.PolyMax.Packing.Incidence
