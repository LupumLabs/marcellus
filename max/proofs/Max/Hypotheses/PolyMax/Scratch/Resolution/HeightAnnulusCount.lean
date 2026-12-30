import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCone

/-! # A full annulus with a strong exterior derivative

Both directions of one common weak axis suffice. After the inverse is
selected from the exterior derivative, the angular condition disappears.
The centre need not be an equilibrium or even a regular observation for
the original field. Only the suppressed array must avoid the centre.
Its derivative may be singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCount

open HeightAnnulusOuter HeightAnnulusCone HeightMomentFrame
open Electrostatics Conditioned BranchChartPlane BranchSpectrum Finset LiftProject
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {p r : Fin n → Space} {q w : Fin n → ℝ} {c e : Space}
  {U T β : ℝ} {D : Space →L[ℝ] Space} {S : Finset Space}

theorem half (h : Regime p q c U T β r w L) (inv : Inverse r w c e L D)
    (roots : ∀ x ∈ S, Equilibrium p q x)
    (band : ∀ x ∈ S, 8*U ≤ dist x c ∧ 8*dist x c ≤ T)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|)
    (sign : ∀ x ∈ S, 0 ≤ ⟪e,x-c⟫) : S.card ≤ 2*(K+53) := by
  obtain ⟨A,ax⟩ := place inv.unit
  obtain ⟨B,ai⟩ := inverse A h.off inv
  rw [ax] at ai
  have rot := h.rotate A
  rw [← card_image_of_injective S A.injective]
  apply HeightLaurentCount.count h.up h.tp (rot.control ai)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact root A (roots x hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply region rot (root A (roots x hx)) ai
    · rw [A.isometry.dist_eq]
      exact (band x hx).1
    · rw [A.isometry.dist_eq]
      exact (band x hx).2
    have pos := sign x hx
    rw [← A.inner_map_map,ax,map_sub] at pos
    simpa [HeightMomentFrame.axis,EuclideanSpace.inner_single_left] using pos
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [invariant A (roots x hx).1]
  exact low x hx

theorem flip (inv : Inverse r w c e L D) : Inverse r w c (-e) L D := by
  refine ⟨by rw [norm_neg,inv.unit],by rw [map_neg,inv.zero,neg_zero],?_,?_,?_,inv.bound⟩
  · intro v
    rw [inner_neg_left,inv.ortho,neg_zero]
  · intro v
    simp [inv.left,BranchCone.perp]
  intro v
  simp [inv.right,BranchCone.perp]

theorem count (h : Regime p q c U T β r w L) (gain : ¬Flat r w c L)
    (roots : ∀ x ∈ S, Equilibrium p q x)
    (band : ∀ x ∈ S, 8*U ≤ dist x c ∧ 8*dist x c ≤ T)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) : S.card ≤ 4*(K+53) := by
  classical
  have live : ∃ i, w i ≠ 0 := by
    by_contra! zero
    have b := h.positive
    simp [Conditioned.slope,zero] at b
  obtain ⟨e,axis,trans⟩ := (alternative h.off w L).resolve_left gain
  obtain ⟨B,inv⟩ := exists_inverse live h.off axis trans
  have block {A : Finset Space} (sub : A ⊆ S) {v : Space} (i : Inverse r w c v L B)
      (pos : ∀ x ∈ A, 0 ≤ ⟪v,x-c⟫) : A.card ≤ 2*(K+53) :=
    half h i (fun x hx => roots x (sub hx)) (fun x hx => band x (sub hx))
      (fun x hx => low x (sub hx)) pos
  let test := fun x => 0 ≤ ⟪e,x-c⟫
  rw [← card_filter_add_card_filter_not (s := S) test]
  refine (Nat.add_le_add (block (filter_subset _ _) inv fun _ hx => (mem_filter.mp hx).2)
    (block (filter_subset _ _) (flip inv) ?_)).trans (by omega)
  intro x hx
  rw [inner_neg_left]
  exact neg_nonneg.mpr (le_of_not_ge (mem_filter.mp hx).2)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCount
