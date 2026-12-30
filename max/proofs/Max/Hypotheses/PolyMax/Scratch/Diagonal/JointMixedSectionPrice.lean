import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedConfinement
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroupPrice

/-! # One common spatial section plus the initial minority sum

On one surviving family use any of the original cell precisions.
Components crossing above the chosen level have distinct spatial
representatives there. Charge the others only to the minority in
initial cells that exceed the simultaneous occupancy threshold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSectionPrice

open Electrostatics Index Level Challenge RaySurface
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedNetwork JointMixedStar
open JointMixedScales JointMixedMinority JointMixedRepeat JointMixedGroupPrice JointMixedScaleBudget
open JointMixedExcursion JointMixedSection JointMixedConfinement JointMixedKept
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k a l m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {τ : ℝ}

def charge (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (a l : ℕ) :=
  ∑ U ∈ crowded p q T a l, minorityCount p q (inCell T U)

def high (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (F : Finset (Edge n)) :=
  F.filter (fun e => above p q τ e.2)

omit [NeZero n] in
theorem local_bound (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (T : Finset Space) :
    (pairs p q j T I).card ≤ I.card * minorityCount p q T := by
  rw [pairs,Finset.card_sigma]
  calc
    _ ≤ ∑ _i ∈ I, minorityCount p q T := by
      refine Finset.sum_le_sum fun i mem => ?_
      have d : Directed q i j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
      rw [← cardinality r d]
      exact JointMixedCorridorSigns.upper ..
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

theorem low (r : Ready p q) (big : Hub q j)
    (hi : I ⊆ senders j) (h : JointMixedWalk.Family p q j T I k a (m+1) F) (le : l ≤ a)
    (small : τ ≤ level n l) :
    (F \ high p q τ F).card ≤ I.card * charge p q T a l := by
  let P (U) := pairs p q j (inCell T U) I
  have cover : F \ high p q τ F ⊆ (crowded p q T a l).biUnion P := by
    intro e he
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp he
    obtain ⟨U,name,_,hit⟩ := confined r big hi h le mem small
      (fun above => no (Finset.mem_filter.mpr ⟨mem,above⟩))
    exact Finset.mem_biUnion.mpr ⟨U,name,Finset.mem_sigma.mpr
      ⟨(Finset.mem_sigma.mp (h.mixed mem)).1,(JointMixedNetwork.member.mp hit).2⟩⟩
  rw [charge,Finset.mul_sum]
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => local_bound r big hi _))

theorem split (r : Ready p q) (big : Hub q j)
    (hi : I ⊆ senders j) (h : JointMixedWalk.Family p q j T I k a (m+1) F) (le : l ≤ a)
    (tp : 0 < τ) (small : τ ≤ level n l) :
    ∃ S, Represented p q j τ (high p q τ F) S ∧
      (∀ z ∈ S, z ∈ JointMixedTolerance.near p q (JointMixedRegularTest.tol (bits n l))) ∧
      F.card ≤ S.card + I.card * charge p q T a l := by
  have sub : high p q τ F ⊆ F := Finset.filter_subset ..
  obtain ⟨S,rep,eq⟩ := exists_set r big
    (sub.trans (h.mixed.trans (JointMixedScales.sub hi))) tp
    (fun _ he => (Finset.mem_filter.mp he).2)
  refine ⟨S,rep,?_,?_⟩
  · intro z hz
    obtain ⟨force,e,he,_,t,_,hw,root⟩ := on_level rep z hz
    exact original r big hi h.toAtScales le (sub he) hw
      (force.trans_le (mul_le_mul_of_nonneg_right small
        (Resolution.Component.scale_positive ⟨j,r.prepared.active _⟩ root.1).le))
  have total := Finset.card_sdiff_add_card_eq_card sub
  have pay := low r big hi h le small
  omega

theorem star (m R : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (b : ℝ) (u : Plane) (k : ℕ),
      let T := kept s b 8 u
      ∃ F, Rich p q j T k (m+1) R F ∧ ∀ l ≤ 18, ∀ τ : ℝ, 0 < τ → τ ≤ level n l →
        ∃ S, Represented p q j τ (high p q τ F) S ∧
          (∀ z ∈ S, z ∈ JointMixedTolerance.near p q (JointMixedRegularTest.tol (bits n l))) ∧
          JointMixedMatch.total s b j 8 u ≤
            S.card + (n-1)*charge p q T 18 l + (k*maxCount n + B*n^56) := by
  obtain ⟨B,fee⟩ := JointMixedGroupPrice.star (m+1) R
  refine ⟨B,?_⟩
  intro n _ p q z j r big s b u k
  obtain ⟨F,h,pay⟩ := fee r big s b u k
  refine ⟨F,h,?_⟩
  intro l le τ tp small
  obtain ⟨S,rep,where',lim⟩ := split r big (Finset.Subset.refl _) h.family le tp small
  rw [JointMixedStar.count] at lim
  exact ⟨S,rep,where',pay.trans (Nat.add_le_add_right lim _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSectionPrice
