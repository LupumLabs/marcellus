import Max.Arithmetic.DyadicPencilColumns

/-! A relation that kills any shear must kill the quadratic iterate at
the same step. This is an exact test for equality of the two costs. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

set_option autoImplicit false

variable {n : ℕ} {h : ℤ}

def Dominates (n : ℕ) (h : ℤ) : Prop :=
  ∀ {k : ℕ} (b : ℤ), (delta n h ^ k) (alpha n h + b • beta n h) = 0 →
    (delta n h ^ k) (beta n h) = 0

theorem shear_length (dom : Dominates n h) (b : ℤ) :
    length (delta n h) (alpha n h + b • beta n h) = p n h := by
  have ha : Dies (delta n h) (alpha n h) := ⟨_, kill_alpha n h⟩
  have hb : Dies (delta n h) (b • beta n h) :=
    ⟨n, by rw [map_zsmul, kill_beta, show b • (0 : Q n h) = 0 from smul_zero b]⟩
  have hc : Dies (delta n h) (alpha n h + b • beta n h) := ⟨_, dies_add _ _ ha hb⟩
  unfold p
  apply le_antisymm
  · rw [length_le_iff _ _ hc]
    have hz := dies_at _ _ ha
    have hq := dom (k := length (delta n h) (alpha n h)) 0 (by simpa using hz)
    rw [map_add, map_zsmul, hq, show b • (0 : Q n h) = 0 from smul_zero b, hz, add_zero]
  · rw [length_le_iff _ _ ha]
    have hz := dies_at _ _ hc
    have hq := dom b hz
    rwa [map_add, map_zsmul, hq, show b • (0 : Q n h) = 0 from smul_zero b, add_zero] at hz

theorem shear_cost (dom : Dominates n h) : simplified n h = coupled n h := by
  have he := shear_length dom 1
  rw [one_smul] at he
  have := simplified_add n h
  have := coupled_add n h
  omega

theorem shear_iff : Dominates n h ↔ simplified n h = coupled n h := by
  refine ⟨shear_cost, fun cost k b hz => ?_⟩
  apply (length_le_iff _ _ ⟨_, kill_beta n h⟩ _).mp
  apply ((deletion_iff n h).mp cost).1.trans
  rcases Int.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [add_smul, double_zero, add_zero] at hz
    exact (length_le_iff _ _ ⟨_, kill_alpha n h⟩ _).mpr hz
  rw [two_mul, add_smul, add_smul, double_zero, zero_add, one_smul] at hz
  have hl := (length_le_iff _ _ ⟨_, hz⟩ k).mpr hz
  have := simplified_add n h
  have := coupled_add n h
  omega

end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
