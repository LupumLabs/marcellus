import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRestrict

/-! # A bound on any named subpopulation using the original unpaid region

A fresh accounting on the selected labels could expose different
exceptional directions. Instead intersect the angular output of the
original sample with the positions reached from the selected labels.
All pre-existing fees are retained in full.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSample

open Electrostatics Level Challenge RayIntegral RayAtlas JointTailSlice
open JointTailPrice JointTailGrid JointTailDebit JointTailSparse JointTailRoster
open JointWeakFloor JointTailNamed JointPolynomialPrice JointPolynomialCrowd
open RayReached Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m l d t r u : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {w : Fin l → Space} {τ : ℝ}

omit [NeZero n] in
theorem sub (s : Sample p q 0 z) (a : Sample p q 0 w)
    (old : Set.range w ⊆ Set.range z) : ends a ⊆ ends s := by
  intro y hy
  obtain ⟨dom,j,arr⟩ := (RayReached.iff a).mp hy
  obtain ⟨i,eq⟩ := old ⟨j,rfl⟩
  exact (RayReached.iff s).mpr ⟨dom,i,by rwa [eq]⟩

theorem restricted (s : Sample p q 0 z) (a : Sample p q 0 w)
    (old : Set.range w ⊆ Set.range z) (d : ℕ) :
    tail a d = tail s d ∩ ends a := by
  ext y
  exact ⟨fun h => ⟨⟨sub s a old h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem balance (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (a : Sample p q 0 w)
    (old : Set.range w ⊆ Set.range z) (ht : 3 ≤ t) (r u d : ℕ) :
    (2:ℝ≥0∞)^t * l ≤ 32*m + 2^t * JointTailCrowd.cost n d t (light s r u).card +
      2 * 2^t * RayApart.charge p q (JointTailCrowd.left s τ d t r u ∩ ends a) := by
  let D : ℝ≥0∞ := 2^t
  let R := RayApart.charge p q (JointTailCrowd.left s τ d t r u ∩ ends a)
  have bound := JointMixedRestrict.debit hn hp hq h s (RayReached.measurable hp hq a) d t r u
  rw [← restricted s a old] at bound
  have val := (JointCoulomb.actual hp hq a d).2
  have angle := JointTailPrice.total hp hq s τ d t ht
  have small := val.trans (add_le_add le_rfl
    (mul_le_mul_right (add_le_add le_rfl bound) 2))
  calc
    _ ≤ _ := mul_le_mul_right small D
    _ = 2*(D * amount s τ d t t) + D*JointTailFee.loss n d +
        2*D*(↑(4*n^2 : ℕ) + ((light s r u).card : ℝ≥0∞) + R) := by
      unfold JointTailFee.loss R
      push_cast
      ring
    _ ≤ 2*(16*m + D*bill n t t) + D*JointTailFee.loss n d +
        2*D*(↑(4*n^2 : ℕ) + ((light s r u).card : ℝ≥0∞) + R) :=
      add_le_add (add_le_add (mul_le_mul_right angle 2) le_rfl) le_rfl
    _ = _ := by unfold JointTailCrowd.cost D R; push_cast; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSample
