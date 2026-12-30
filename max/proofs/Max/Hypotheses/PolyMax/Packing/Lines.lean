import Max.Hypotheses.PolyMax.Meridian.Dual
import Max.Hypotheses.PolyMax.Packing.Incidence.Basic

/-! # Parametrizing coordinate lines for the incidence estimate -/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

theorem Incidence.of_parametric (count : ∀ (k : Fin 3) (a : Space) (T : Finset ℝ),
    let e := EuclideanSpace.basisFun (Fin 3) ℝ k
    (∀ s ∈ T, (∀ i, a + s • e ≠ p i) ∧ ⟪field p q (a + s • e),v⟫ = 0) →
      T.card ≤ L) :
    Incidence.Lines p (fun x => ⟪field p q x,v⟫) L := by
  intro k a T zeros
  let e := EuclideanSpace.basisFun (Fin 3) ℝ k
  let t (y : Space) := y k - a k
  have back (y : Space) (hy : y ∈ T) : a + t y • e = y := by
    ext l
    by_cases hl : l = k
    · subst l
      simp [e, t]
    simp [e, hl, (zeros y hy).2.2 l hl]
  have unique : Set.InjOn t (↑T : Set Space) := fun y hy z hz h =>
    (back y hy).symm.trans (by rw [h, back z hz])
  rw [← card_image_iff.mpr unique]
  have roots (s : ℝ) (hs : s ∈ T.image t) :
      (∀ i, a + s • e ≠ p i) ∧ ⟪field p q (a + s • e),v⟫ = 0 := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    rw [back y hy]
    exact ⟨(zeros _ hy).1, (zeros _ hy).2.1⟩
  exact count k a _ roots

theorem component_lines [NeZero n] (p : Fin n → Space) (pos : ∀ i, 0 < q i)
    (hv : ∀ i, 0 < v i) :
    Incidence.Lines p (fun x => ⟪field p q x,v⟫) (2*n - 1) := by
  apply Incidence.of_parametric
  intro k a T e roots
  have he : 0 < ⟪e,v⟫ := by simpa [e, EuclideanSpace.inner_single_left] using hv k
  exact Meridian.count_component pos a (by simp [e]) he T roots

/-- Local constant obtained from 2n−1 projected zeros per line. -/
def spatialConstant (n : ℕ) : ℝ := 203843174400 * n * ((2*n - 1 : ℕ) : ℝ)

end
end Max.Hypotheses.PolyMax.Packing
