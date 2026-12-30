import Max.Hypotheses.PolyMax.Annulus.Dominant.Fixed

/-! # Exact signed count with one dominant label

If the geometry and size are bounded by M as in `Dominant`, and all
other charges are smaller by a factor of at least M^24, each active
weak label accounts for one regular equilibrium. Inactive labels and
an arbitrary choice of signs are allowed.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}

/-- Every equilibrium is regular, including for mixed signs. -/
theorem dominant_regular (h : Dominant p q o M) {x : Space} (hx : Equilibrium p q x) :
    Nondegenerate p q x := by
  obtain ⟨i, hi, near⟩ := h.localize hx
  exact h.regular hi near hx

/-- The exact number of equilibria is the number of active weak labels. -/
theorem dominant_count (h : Dominant p q o M) :
    {x | Equilibrium p q x}.encard =
      (((univ.erase o).filter fun i => q i ≠ 0).card : ℕ∞) := by
  let s := (univ.erase o).filter fun i => q i ≠ 0
  have one (i) (hi : i ∈ s) := h.unique (mem_erase.mp (mem_filter.mp hi).1).1
    (mem_filter.mp hi).2
  choose! z near root unique using one
  have inj : Set.InjOn z (s : Set (Fin n)) := by
    intro i hi j hj eq
    by_contra ne
    have e := h.separated (near i hi) j (Ne.symm ne)
    rw [eq] at e
    exact e.not_ge (mem_closedBall.mp (near j hj))
  have all : {x | Equilibrium p q x} = z '' (s : Set (Fin n)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hnear⟩ := h.localize hx
      have mem : i ∈ s := mem_filter.mpr
        ⟨mem_erase.mpr ⟨hi, mem_univ _⟩, (h.of_root hi hnear hx).1⟩
      exact ⟨i, mem, (unique i mem x hnear hx).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact root i hi
  rw [all, inj.encard_image, Set.encard_coe_eq_coe_finsetCard]

theorem dominant_bound (h : Dominant p q o M) :
    {x | Equilibrium p q x}.encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
  rw [dominant_count h, ENat.coe_le_coe]
  exact (card_filter_le _ _).trans_eq (by simp)

end Max.Hypotheses.PolyMax.Annulus
