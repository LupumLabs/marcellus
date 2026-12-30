import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBoundary

/-! # Two distinct force-level crossings on an external pair

Every positive level through 2^−(L+16) of the original force
in original scale units is hit in each of the two initial cells.
The two moving times need not agree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeparture

open Electrostatics Conditioned Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedNetwork
open JointMixedMate JointMixedComponent JointMixedLocus JointMixedStationary JointMixedRegularTest
open JointMixedRepeat JointMixedScaleBudget JointMixedScales

set_option autoImplicit false
noncomputable section

variable {n k l a L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {τ : ℝ} {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)}

def Visit (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (τ : ℝ) (x z : Space) :=
  z ∈ cell p q L x ∧ ‖field p q z‖ = τ * scale p q z ∧
    ∃ t ∈ Ioo (0:ℝ) 1, (t,z) ∈ component p q i j x ∧ Equilibrium p (load q (merge q i j) t) z

theorem one (r : Ready p q) (d : Directed q i j) (paired : Paired p q i j x y)
    (quiet : ∀ w ∈ component p q i j x,
      let b := load q (merge q i j) w.1
      |(fderiv ℝ (field p b) w.2).det| < tol L / 1024 * slope p b w.2 ^ 3)
    (apart : cell p q L y ≠ cell p q L x) (tp : 0 < τ) (le : τ ≤ tol (L+16)) :
    ∃ z, Visit p q i j L τ x z := by
  let K := component p q i j x
  let S := Prod.snd '' K
  have live : ∃ k, q k ≠ 0 := ⟨i,r.prepared.active i⟩
  obtain ⟨start,stop⟩ := JointMixedMate.ends r d paired
  have actual := (exhausted r d start (other paired) stop).2
  have con : IsPreconnected S := (complete r d start).2.2.image _ continuous_snd.continuousOn
  have first : x ∈ S := mem_image_of_mem Prod.snd (seated start i j)
  have last : y ∈ S := mem_image_of_mem Prod.snd stop
  have clear : ∀ z ∈ S, ∀ k, z ≠ p k := by
    rintro _ ⟨w,hw,rfl⟩
    exact (actual w hw).2.1
  have low : ‖field p q x‖ < τ * scale p q x := by
    rw [start.2,norm_zero]
    exact mul_pos tp (Resolution.Component.scale_positive live start.1)
  have fine : τ < tol L / 32768 := by
    apply le.trans_lt
    rw [tol,tol,pow_add,mul_inv]
    linarith only [show 0 < ((2:ℝ)^L)⁻¹ by positivity]
  have small : ∀ z ∈ S, ‖field p q z‖ ≤ τ * scale p q z →
      z ∈ JointMixedTolerance.near p q (tol L) := by
    rintro _ ⟨w,hw,rfl⟩ h
    obtain ⟨lt,root⟩ := actual w hw
    exact JointMixedReturn.original d (connectedComponentIn_subset _ _ hw).1.1 lt.le (pos L)
      root (quiet w hw) (h.trans_lt (mul_lt_mul_of_pos_right fine
        (Resolution.Component.scale_positive live root.1)))
  obtain ⟨_,⟨⟨t,z⟩,hw,rfl⟩,inside,eq⟩ :=
    JointMixedBoundary.hit con first last clear low small apart
  obtain ⟨lt,root⟩ := actual _ hw
  refine ⟨z,inside,eq,t,⟨lt_of_le_of_ne (connectedComponentIn_subset _ _ hw).1.1 ?_,lt⟩,hw,root⟩
  intro e
  subst t
  have plus := mul_pos tp (Resolution.Component.scale_positive live (zero hw).1)
  exact plus.ne ((by rw [(zero hw).2,norm_zero] : (0:ℝ) = ‖field p q z‖).trans eq)

theorem both (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n a) F) (le : l ≤ a) (use : i ∈ donors T x F)
    (apart : cell p q (bits n l) (mate p q i j x) ≠ cell p q (bits n l) x)
    (tp : 0 < τ) (lt : τ ≤ tol (bits n l+16)) :
    ∃ z w, Visit p q i j (bits n l) τ x z ∧
      Visit p q i j (bits n l) τ (mate p q i j x) w ∧ z ≠ w := by
  obtain ⟨paired,_,_,_,edge⟩ := used r big (h.mixed.trans (sub hi)) use
  have dir : Directed q i j :=
    ⟨(Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed edge)).1)).1,big i⟩
  have quiet (w) (hw : w ∈ component p q i j x) :
      let b := load q (merge q i j) w.1
      |(fderiv ℝ (field p b) w.2).det| < tol (bits n l) / 1024 * slope p b w.2 ^ 3 := by
    have same : tol (10*n^l+86) = tol (bits n l)/1024 := by
      rw [tol,tol,show 10*n^l+86 = bits n l + 10 by unfold bits; omega,pow_add,mul_inv]
      norm_num [div_eq_mul_inv]
    simpa only [probe,same] using JointMixedCorridor.thin h edge (includes n le)
      (pow_pos (NeZero.pos n) _) hw
  obtain ⟨z,hz⟩ := one r dir paired quiet apart tp lt
  have eq : component p q i j x = component p q i j (mate p q i j x) :=
    connectedComponentIn_eq (JointMixedMate.ends r dir paired).2
  obtain ⟨w,hw⟩ := one r dir (reverse paired) (by rw [← eq]; exact quiet) apart.symm tp lt
  refine ⟨z,w,hz,hw,?_⟩
  rintro rfl
  exact apart ((connectedComponentIn_eq hw.1).trans (connectedComponentIn_eq hz.1).symm)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeparture
