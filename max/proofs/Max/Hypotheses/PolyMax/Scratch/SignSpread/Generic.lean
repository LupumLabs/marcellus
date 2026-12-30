import Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericField

/-! # Simple singular events on an entire strength line

Only the moving strength and the total strength can violate the
nonvanishing assumptions along the line. The remaining charges
provide independent site motion at these two exceptional times.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Generic

open Challenge Electrostatics MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def axis (i : Fin n) (t : ℝ) : Path.P n := (0, Pi.single i t)

theorem smooth (i : Fin n) : ContDiff ℝ 1 (axis i) := by
  apply ContDiff.prodMk contDiff_const
  refine contDiff_pi.mpr fun j => ?_
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same]
    exact contDiff_id
  simp only [Pi.single_eq_of_ne e]
  exact contDiff_const

theorem sites (a : Path.P n) (i : Fin n) (t : ℝ) : (a + axis i t).1 = a.1 :=
  add_zero _

theorem charge (a : Path.P n) (i j : Fin n) (t : ℝ) (ne : j ≠ i) :
    (a + axis i t).2 j = a.2 j := by
  simp [axis, Pi.single_eq_of_ne ne]

theorem mass (a : Path.P n) (i : Fin n) (t : ℝ) :
    ∑ j, (a + axis i t).2 j = (∑ j, a.2 j) + t := by
  simp [axis, Finset.sum_add_distrib]

theorem scheduled (hn : 2 ≤ n) (i : Fin n) {t : (Fin n → ℝ) → ℝ} (sm : ContDiff ℝ 1 t) :
    ∀ᵐ a : Path.P n ∂volume, (∀ j, a.2 j ≠ 0) →
      ∀ x, Equilibrium (a + axis i (t a.2)).1 (a + axis i (t a.2)).2 x →
        Nondegenerate (a + axis i (t a.2)).1 (a + axis i (t a.2)).2 x := by
  let b (q : Fin n → ℝ) := q + (axis i (t q)).2
  have sb : ContDiff ℝ 1 b := contDiff_id.add ((smooth i).comp sm).snd
  obtain ⟨j, ne⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; omega) i
  filter_upwards [GenericField.regular sb] with a ok active
  have live : b a.2 j ≠ 0 := (charge a i j _ ne).trans_ne (active j)
  rw [sites]
  exact ok ⟨j,live⟩

theorem ae_regular (hn : 2 ≤ n) :
    ∀ᵐ a : Path.P n ∂volume, (∀ j, a.2 j ≠ 0) →
      ∀ i t, t = -a.2 i ∨ t = -∑ j, a.2 j →
        ∀ x, Equilibrium (a + axis i t).1 (a + axis i t).2 x →
          Nondegenerate (a + axis i t).1 (a + axis i t).2 x := by
  have erase (i : Fin n) := scheduled hn i (t := fun q => -q i)
    (contDiff_apply ℝ ℝ i).neg
  have neutral (i : Fin n) := scheduled hn i (t := fun q => -∑ j, q j)
    (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j).neg
  filter_upwards [ae_all_iff.mpr erase, ae_all_iff.mpr neutral] with a e r active i t ht
  rcases ht with rfl | rfl
  · exact e i active
  exact r i active

theorem simple_of_regular {p : ℝ → Path.P n} {t : ℝ}
    (reg : ∀ x, Equilibrium (p t).1 (p t).2 x → Nondegenerate (p t).1 (p t).2 x) :
    Folds.Simple p t := by
  have none (x v : Space) (h : Folds.Critical (p t) x v) : False := by
    have inj := (reg x h.root).2.1
    rw [fderiv_field h.root.1] at inj
    exact h.ne (inj (h.ker.trans (map_zero _).symm))
  exact ⟨fun x v h => (none x v h).elim, fun x v _ _ h => (none x v h).elim⟩

/-- All times on every translated line, including both exceptional parameters.
The initial strength sum may vanish. -/
theorem ae_simple (hn : 2 ≤ n) :
    ∀ᵐ a : Path.P n ∂volume, Function.Injective a.1 → (∀ j, a.2 j ≠ 0) →
      (affineSpan ℝ (Set.range a.1) = ⊤ ∨ AffineIndependent ℝ a.1) →
        ∀ i t, Folds.Simple (fun u => a + axis i u) t := by
  have all := ae_all_iff.mpr fun i : Fin n => Folds.ae_simple_one (axis i) (smooth i)
  filter_upwards [all, ae_regular hn] with a generic boundary inj active span i t
  by_cases special : t = -a.2 i ∨ t = -∑ j, a.2 j
  · exact simple_of_regular (boundary active i t special)
  apply generic i t
  refine ⟨by rwa [sites], ?_, ?_, by rwa [sites]⟩
  · intro j
    by_cases e : j = i
    · subst j
      have ne := not_or.mp special |>.1
      simpa [axis, add_comm, ← eq_neg_iff_add_eq_zero] using ne
    exact (charge a i j t e).trans_ne (active j)
  rw [mass,add_comm, Ne, ← eq_neg_iff_add_eq_zero]
  exact (not_or.mp special).2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Generic
