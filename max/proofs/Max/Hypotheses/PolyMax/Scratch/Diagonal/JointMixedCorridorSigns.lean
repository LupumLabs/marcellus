import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridor
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleTarget

/-! # Minority populations in the remaining approximate regions

Actual moving components have minority one. Each larger approximate
region below contains many such whole components. The lower bound on
both signs uses only initial labels with the required donor reuse.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridorSigns

open Electrostatics Index JointWeakDeletePairs JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointMixedNetwork JointMixedScales JointMixedMinority JointMixedStar
open JointMixedLocus JointMixedComponent JointMixedCorridor JointMixedScaleBudget
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {S : Tests} {F : Finset (Edge n)}
  {e : Edge n} {a : ℕ × ℕ} {w : ℝ × Space}

theorem upper (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :
    JointMixedPacking.count p q i j T ≤ minorityCount p q T := by
  obtain ⟨b⟩ := JointMixedPacking.maximum p q i j T
  have left (u) : b.pos u ∈ T.filter (fun x => 0 < jac p q x) :=
    Finset.mem_filter.mpr ⟨(b.keep u).1,(b.link u).2.2.1⟩
  have right (u) : b.neg u ∈ T.filter (fun x => jac p q x < 0) :=
    Finset.mem_filter.mpr ⟨(b.keep u).2,(b.link u).2.2.2.1⟩
  change _ ≤ min (T.filter (fun x => 0 < jac p q x)).card (T.filter (fun x => jac p q x < 0)).card
  refine le_min ?_ ?_
  · simpa using Fintype.card_le_of_injective (fun u => (⟨b.pos u,left u⟩ :
      T.filter (fun x => 0 < jac p q x))) (fun _ _ h => b.left (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective (fun u => (⟨b.neg u,right u⟩ :
    T.filter (fun x => jac p q x < 0))) (fun _ _ h => b.right (congrArg Subtype.val h))

variable [NeZero n]

def reused (T : Finset Space) (k : ℕ) (F : Finset (Edge n)) :=
  T.filter fun x => k < (donors T x F).card

theorem signs (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2)
    (hw : w ∈ e.2) :
    let U := connectedComponentIn (band p q (merge q e.1 j) a.1) w
    a.2 < minorityCount p q (starts (reused T k F) U) := by
  let U := connectedComponentIn (band p q (merge q e.1 j) a.1) w
  have d : Directed q e.1 j :=
    ⟨(Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed he)).1)).1,big _⟩
  have many := (common r big hi h he ha pos hw).2
  refine many.trans_le (le_trans ?_ (upper p q e.1 j (starts (reused T k F) U)))
  rw [cardinality r d]
  refine Finset.card_le_card ?_
  intro C hc
  obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hc
  have edge : (⟨e.1,C⟩ : Edge n) ∈ F := in_slice.mp mem
  have yes : C ∈ mixed p q e.1 j T := (Finset.mem_sigma.mp (h.mixed edge)).2
  obtain ⟨x,hx,y,hy,linkxy,eq⟩ := (member r d).mp yes
  have keep (z) (hz : z ∈ T) (inside : ((0:ℝ),z) ∈ C) : z ∈ starts (reused T k F) U :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hz,h.roots _ edge z (Finset.mem_filter.mpr ⟨hz,inside⟩)⟩,sub inside⟩
  exact (member r d).mpr ⟨x,keep x hx (eq.symm ▸ seated linkxy.1 _ _),
    y,keep y hy (eq.symm ▸ ((link r d).mp linkxy).2.2.2),linkxy,eq⟩

theorem profile (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n 18) F) (he : e ∈ F) (hw : w ∈ e.2) :
    let N := fun m => minorityCount p q (starts (reused T k F)
      (connectedComponentIn (band p q (merge q e.1 j) m) w))
    n^51 < N (JointPolynomialPrice.linear n) ∧ n^15 < N (10*n^13+86) ∧
      n^3 < N (10*n^17+86) ∧ 1 < N (10*n^18+86) := by
  have np := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨signs r big hi h he (base n 18) (pow_pos np _) hw,
    signs r big hi h he (includes n (by decide : 13 ≤ 18)) (pow_pos np _) hw,
    signs r big hi h he (includes n (by decide : 17 ≤ 18)) (pow_pos np _) hw,
    signs r big hi h he (includes n (le_refl 18)) (pow_pos np _) hw⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridorSigns
