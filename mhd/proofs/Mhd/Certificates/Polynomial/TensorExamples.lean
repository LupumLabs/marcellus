import Mhd.Certificates.Polynomial.TensorBinomial

/-! Sharp thresholds, global uniqueness and vacuous caps on empty blocks. -/

namespace Mhd.Certificates.Polynomial.Product.Tests

example (z : Fin 3 → Fin 2 → Bool) (η : ℝ) :
    (∃ f, Separate (fun _ => 1) f ∧ f z = 1 ∧
      ∀ (s : Finset (Fin 3)) x, Pattern z x s → 2 ≤ s.card → |f x| ≤ η) ↔
      1 / 9 ≤ η := by
  rw [threshold_iff (n := 2) (k := 1) z (by decide) (by simp) η, blockError_succ 1]
  norm_num

example (z : (i : Fin 2) → Fin (i.val+2) → Bool) :
    ∃! f, Separate (fun i => i.val + 1) f ∧ f z = 1 ∧ ∀ x, (∀ i, x i ≠ z i) →
      |f x| ≤ 1 / 21 := by
  have h := unique_binomial_pattern (ι := Fin 2) (n := fun i => i.val+2) (k := fun i => i.val+1)
    z (fun i => rfl)
  norm_num [Fin.prod_univ_two] at h ⊢
  exact h

example (z : Fin 3 → Fin 0 → Bool) :
    ∃ f, Separate (fun _ => 0) f ∧ f z = 1 ∧
      ∀ (s : Finset (Fin 3)) x, Pattern z x s → s.Nonempty → |f x| < 0 := by
  rw [pattern_strict_iff z (fun s => s.Nonempty) (fun _ => 0)]
  rintro s hs ⟨i,hi⟩
  exact (lt_irrefl _ (hs i hi)).elim

end Mhd.Certificates.Polynomial.Product.Tests
