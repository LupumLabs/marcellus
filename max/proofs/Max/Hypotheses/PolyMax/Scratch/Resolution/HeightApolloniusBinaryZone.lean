import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNeighborhood
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRefusal

/-! # The finite-sample price on a nonempty open family

This first bound uses all spatial polynomials at the cleared
degree. The bill is one below the dimension at that degree.
Later subsets and their choices
of rational fits need no common sign assignment.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryZone

open Electrostatics HeightApolloniusBinaryOpenTest HeightApolloniusBinaryRepeat
open HeightApolloniusBinaryFloor HeightApolloniusBinaryStrong HeightApolloniusBinaryTolerance
open HeightApolloniusBinaryError HeightApolloniusBinaryCloud HeightApolloniusBinaryNeighborhood
open HeightApolloniusBinaryRefusal (tol)
open HeightApolloniusBinary (Bits)
open HeightApolloniusRatio (cost)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r m L b : ℕ} {p : Fin (count k 0 m) → Space}
  {x : Fin (m+1) → Space} {Y : Finset Space}

theorem live (kp : 0 < k) (m : ℕ) : ∃ w ∈ code k 0 m, w ≠ 0 := by
  let v : Bits k := fun _ => 1
  refine ⟨paste k 0 m v,⟨v,rfl⟩,fun e => ?_⟩
  have h := injective k 0 m (show paste k 0 m v = paste k 0 m 0 by rw [map_zero]; exact e)
  exact one_ne_zero (congrFun h ⟨0,kp⟩)

theorem price (kp : 0 < k) (fits : Fits k m (tol L) p x) (sub : ↑Y ⊆ Set.range x)
    (ok : Strong p Y r b (code k 0 m)) (large : b < Y.card) :
    ¬AtMost p Y r b (code k 0 m) L := by
  obtain ⟨w,wc,nz⟩ := live kp m
  have ep : 0 < tol L := by unfold tol; positivity
  have act : Active Y 1 1 := by
    obtain ⟨y,hy⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt large)
    exact ⟨y,hy,Or.inl (by rw [map_one]; exact one_ne_zero)⟩
  have all : (Y : Set Space) ⊆ {y ∈ (Y : Set Space) | Close p w 1 1 (tol L) y} := by
    intro y hy
    obtain ⟨i,rfl⟩ := sub hy
    exact ⟨hy,close fits ep wc i⟩
  have pay := needed ok wc nz (by simp) (by simp) act ep.le
    (lt_of_lt_of_le (by simpa using large) (Set.encard_mono all))
  intro cheap
  have h := pay.trans (mul_le_mul_of_nonneg_left cheap ep.le)
  rw [tol,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul,pow_succ] at h
  linarith [show 0 < (2:ℝ)^L by positivity]

theorem sample (kp : 0 < k) {A} (a : A ∈ zone k r m (tol L)) :
    ∃ T : Finset Space, T.card = m+1 ∧ (∀ y ∈ T, Nondegenerate A.1 A.2 y) ∧
      ∀ Y ⊆ T, Strong A.1 Y r (bill (cost r k)) (code k 0 m) ∧
        (bill (cost r k) < Y.card → ¬AtMost A.1 Y r (bill (cost r k)) (code k 0 m) L) := by
  obtain ⟨inj,_,x,⟨sep,rank,fit⟩,reg⟩ := a
  refine ⟨Finset.univ.image x,by rw [Finset.card_image_of_injective _ sep]; simp,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact reg _
  intro Y sub
  have inside : ↑Y ⊆ Set.range x := by simpa using Finset.coe_subset.mpr sub
  have ok := HeightApolloniusBinaryDetect.strong rank inside inj
  exact ⟨ok,price kp fit inside ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryZone
