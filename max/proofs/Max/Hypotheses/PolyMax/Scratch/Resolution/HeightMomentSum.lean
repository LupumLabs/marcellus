import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLoss
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube

/-! # A shared quadratic population bound on all signings

Assign disjoint samples of regular roots to transverse charts. The
centres can be singular, the charts can overlap, and the widths can
vary. Equal locations on different signings are still distinct labels.
The only disjointness requirement concerns assigned labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSum

open Electrostatics LiftInteger HeightLabels HeightDistortion BranchChartPlane
open HeightMomentLoss HeightMomentBox Finset

set_option autoImplicit false
noncomputable section

variable {n C h : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}

def charge (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (C : ℕ) (z : Label n) :=
  loss n C (magnitude a q z)

theorem total (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    {t : Finset (Label n)} (reg : ∀ z ∈ t, Regular a q z) (C : ℕ) :
    ∑ z ∈ t, charge a q C z ≤ h * 2 ^ HeightCube.scale n := by
  rw [← sum_filter_of_ne (p := fun z => charge a q C z ≠ 0) (fun _ _ h => h)]
  apply HeightCube.total H live (fun z hz => reg z (mem_filter.mp hz).1)
  exact fun z hz => low (mem_filter.mp hz).2

variable [NeZero n]

structure Chart (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) where
  s : Sheet.Signs n
  c : Space
  e : Space
  B : Space →L[ℝ] Space
  L : ℕ
  g : ℕ
  T : Finset Space
  root : Equilibrium (sites a) (Sheet.charges (charges q) s) c
  inv : Inverse (sites a) (Sheet.charges (charges q) s) c e L B
  reg : ∀ x ∈ T, Nondegenerate (sites a) (Sheet.charges (charges q) s) x
  close : ∀ x ∈ T, near (sites a) c L g x

def labels (A : Chart a q) : Finset (Label n) :=
  A.T.image (Prod.mk A.s)

theorem regular (A : Chart a q) : ∀ z ∈ labels A, Regular a q z := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact A.reg x hx

theorem local_cost (live : ∃ i, q i ≠ 0) (A : Chart a q) (cap : A.g*A.T.card ≤ C) :
    A.g*A.T.card^2 ≤ 2*(∑ z ∈ labels A, charge a q C z) + (A.g+2*(9*n+43))*A.T.card := by
  have inj : Function.Injective (Prod.mk A.s : Space → Label n) :=
    fun _ _ e => congrArg Prod.snd e
  rw [labels,sum_image inj.injOn]
  simp only [charge,HeightDistortion.magnitude]
  exact square (LiftNormalizer.active live A.s) A.root A.inv A.reg A.close cap

theorem sum {ι : Type} (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (I : Finset ι) (A : ι → Chart a q) (disj : (I : Set ι).PairwiseDisjoint (labels ∘ A)) :
    ∑ i ∈ I, (A i).g*(A i).T.card^2 ≤ 2*(h * 2 ^ HeightCube.scale n) +
      ∑ i ∈ I, ((A i).g+2*(9*n+43))*(A i).T.card := by
  let C := I.sup fun i => (A i).g * (A i).T.card
  have reg : ∀ z ∈ I.biUnion (labels ∘ A), Regular a q z := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact regular (A i) z hi
  have all := total H live reg C
  rw [sum_biUnion disj] at all
  have bound := sum_le_sum (s := I) fun i hi =>
    local_cost live (A i) (C := C) (le_sup (f := fun k => (A k).g*(A k).T.card) hi)
  rw [sum_add_distrib,← mul_sum] at bound
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 all) _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSum
