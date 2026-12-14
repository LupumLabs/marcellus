import Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

/-! Finite prefixes for the emitted eight-shape reconstruction loop. -/

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Prefix

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def sum (f : Fin 8 → ℝ) (count : ℕ) : ℝ := ∑ i, if i.val < count then f i else 0

theorem zero (f : Fin 8 → ℝ) : sum f 0 = 0 := by simp [sum]

theorem step (f : Fin 8 → ℝ) (index : ℕ) (inside : index < 8) :
    sum f (index + 1) = sum f index + f ⟨index, inside⟩ := by
  have terms (i : Fin 8) : (if i.val < index + 1 then f i else 0) =
      (if i.val < index then f i else 0) +
        (if i = ⟨index, inside⟩ then f ⟨index, inside⟩ else 0) := by
    by_cases same : i = ⟨index, inside⟩
    · subst i
      simp
    · have different : i.val ≠ index := by intro equal; exact same (Fin.ext equal)
      by_cases before : i.val < index
      · simp [before, same, show i.val < index + 1 by omega]
      · simp [before, same, show ¬i.val < index + 1 by omega]
  simp only [sum, terms, Finset.sum_add_distrib]
  simp

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Prefix
