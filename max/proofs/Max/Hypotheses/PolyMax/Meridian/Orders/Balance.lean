import Max.Hypotheses.PolyMax.Meridian.Orders.Data

/-! # The full collinear Maxwell budget

Every equilibrium contributes its order as a zero of the spatial field.
An equilibrium circle is met twice. The missing orders are exactly the
vanishing moments at infinity.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Orders

open Electrostatics Layers Winding Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ}

/-- All active poles, all meridian equilibria and the first nonzero
charge moment, with no transversality or exterior assumptions. -/
theorem balance (S : Orders a q) (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) :
    (∑ z ∈ S.roots, S.order z) + S.infinity + 1 = n := by
  classical
  let pole (i : Fin n) : ℂ := a i
  let P := univ.image pole
  let w (z : ℂ) : ℤ := if z ∈ P then 1 else -(S.order z : ℤ)
  have inject : Function.Injective pole := Complex.ofReal_injective.comp ha
  have avoid_sites (z : ℂ) : z ∉ P ↔ ∀ i, z ≠ (a i : ℂ) := by
    simp [P,pole,eq_comm]
  have dis : Disjoint P S.roots := by
    exact disjoint_left.mpr fun z hp hz =>
      ((avoid_sites z).mpr (embed_away.mp ((S.mem_iff z).mp hz).1)) hp
  have good (z : ℂ) (h : z ∉ P ∪ S.roots) :
      ContinuousAt (forceC a q) z ∧ forceC a q z ≠ 0 := by
    have away := (avoid_sites z).mp fun hp => h (mem_union_left _ hp)
    exact ⟨continuousAt_forceC q away, fun zero => h (mem_union_right _
      ((S.mem_iff _).mpr ⟨embed_away.mpr away,field_zero.mpr zero⟩))⟩
  have branches (z : ℂ) (hz : z ∈ P ∪ S.roots) :
      HasLog (𝓝[≠] z) (fun y => forceC a q y / (y-z)^w z) := by
    by_cases pole : z ∈ P
    · rw [show w z = 1 from if_pos pole]
      obtain ⟨i,_,rfl⟩ := mem_image.mp pole
      exact pole_branch ha nz i
    · have h := (mem_union.mp hz).resolve_left pole
      obtain ⟨H,lead⟩ := S.principal z h
      rw [show w z = -(S.order z : ℤ) from if_neg pole]
      exact root_branch ((avoid_sites z).mp pole) lead
  have h := Winding.balance _ w _ good branches (outer_branch S.lower S.active)
  have wp : ∑ z ∈ P, w z = (n : ℤ) := by
    calc
      _ = ∑ _ ∈ P, (1:ℤ) := sum_congr rfl fun _ hz => if_pos hz
      _ = _ := by simp [P,card_image_of_injective _ inject]
  have wr : ∑ z ∈ S.roots, w z = -((∑ z ∈ S.roots, S.order z : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun z hz => if_neg fun hp => disjoint_left.mp dis hp hz
  rw [sum_union dis,wp,wr] at h
  omega

/-- The exact budget using the axial analytic order at infinity. -/
theorem projective (S : Orders a q) (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) :
    (∑ z ∈ S.roots, (S.order z : ℕ∞)) + analyticOrderAt (Axial.atInfinity univ a q 2) 0 + 1 =
      (n : ℕ∞) := by
  rw [S.infinity_order]
  exact_mod_cast S.balance ha nz

end
end Max.Hypotheses.PolyMax.Meridian.Orders
