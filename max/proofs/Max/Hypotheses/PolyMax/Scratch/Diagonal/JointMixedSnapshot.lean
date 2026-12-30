import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSectionPrice

/-! # A test on spatial points with no continuation data

The observation is an original relative force level and a bound on
the original determinant. For a candidate donor the time is recovered
from the two field values. Check a zero and all four normalized minors
there. No mate, lift or component of the moving zero set enters Spot.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshot

open Electrostatics Conditioned Level Challenge RaySurface SignSpread EventModel
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
open JointWeakDeleteClock JointMixedStar JointMixedNetwork JointMixedScales
open JointMixedScaleBudget JointMixedRepeat JointMixedRegularTest JointMixedSliceChannel
open JointMixedConfinement JointMixedSection JointMixedSectionPrice JointMixedKept
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T S : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {τ : ℝ}

def Check (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (z : Space) (t : ℝ) :=
  let Q := merge q i j
  let a := load q Q t
  let b := tol (10*n^18+86) * slope p a z ^ 3
  t ∈ Set.Ioo (0:ℝ) 1 ∧ Equilibrium p a z ∧ |(fderiv ℝ (field p a) z).det| < b ∧
    ∀ v : Axis, |minor p q Q v (t,z)| < b

def Spot (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (I : Finset (Fin n))
    (l : ℕ) (τ : ℝ) (z : Space) :=
  ‖field p q z‖ = τ * scale p q z ∧ z ∈ JointMixedTolerance.near p q (tol (bits n l)) ∧
    ∃ i ∈ I, Check p q i j z (clock p q (merge q i j) z)

theorem pointwise (r : Ready p q) (big : Hub q j)
    (hi : I ⊆ senders j) (h : AtScales p q j T I 0 (tests n 18) F)
    (rep : Represented p q j τ (high p q τ F) S)
    (near : ∀ z ∈ S, z ∈ JointMixedTolerance.near p q (tol (bits n l))) :
    ∀ z ∈ S, Spot p q j I l τ z := by
  intro z hz
  obtain ⟨force,e,he,_,t,ht,hw,root⟩ := on_level rep z hz
  have edge := (Finset.mem_filter.mp he).1
  have mem := (Finset.mem_sigma.mp (h.mixed edge)).1
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  have time : clock p q (merge q e.1 j) z = t := by
    rw [clock,if_pos root.1]
    exact JointWeakDeleteTrace.unique (Set.Ioo_subset_Icc_self ht)
      ((field_load ..).symm.trans root.2) (live r.prepared.inj d.ne (r.prepared.active e.1) root.1)
  refine ⟨force,near z hz,e.1,mem,?_⟩
  rw [time]
  have name := includes n (le_refl 18)
  have many : 0 < (probe n 18 18).2 := pow_pos (NeZero.pos n) _
  refine ⟨ht,root,?_,?_⟩
  · simpa only [probe] using JointMixedCorridor.thin h edge name many hw
  simpa only [probe] using
    JointMixedCorridor.time_thin r big hi h edge name many hw ht.1

/-- Any donor subset has the same polynomial fee per donor. -/
theorem subset :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space), ∀ l ≤ 18, ∀ τ : ℝ, 0 < τ → τ ≤ level n l →
        ∃ S : Finset Space, (∀ x ∈ S, Spot p q j I l τ x) ∧
          (∑ i ∈ I, JointMixedPacking.count p q i j T) ≤
            S.card + I.card * charge p q T 18 l + I.card * (K*n^55) := by
  obtain ⟨K,cost⟩ := JointMixedWalk.price 18 1
  refine ⟨K,?_⟩
  intro n _ p q j I r big hi T l le τ tp small
  obtain ⟨F,h,pay⟩ := cost r big hi T 0
  obtain ⟨S,rep,near,bound⟩ := JointMixedSectionPrice.split r big hi h le tp small
  refine ⟨S,pointwise r big hi h.toAtScales rep near,?_⟩
  have eq : (∑ i ∈ I, JointMixedPacking.count p q i j T) = (pairs p q j T I).card := by
    rw [pairs,Finset.card_sigma]
    exact Finset.sum_congr rfl fun i mem =>
      JointMixedMinority.cardinality r ⟨(Finset.mem_erase.mp (hi mem)).1,big i⟩ _
  rw [eq]
  rw [zero_mul,zero_add,show order 18 + 1 = 55 by decide] at pay
  exact pay.trans (Nat.add_le_add_right bound _)

theorem star :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (b : ℝ) (u : Plane),
      let T := kept s b 8 u
      ∀ l ≤ 18, ∀ τ : ℝ, 0 < τ → τ ≤ level n l →
        ∃ S : Finset Space, (∀ x ∈ S, Spot p q j (senders j) l τ x) ∧
          JointMixedMatch.total s b j 8 u ≤
            S.card + (n-1)*charge p q T 18 l + K*n^56 := by
  obtain ⟨K,cost⟩ := JointMixedSectionPrice.star 0 1
  refine ⟨K,?_⟩
  intro n _ p q z j r big s b u T l le τ tp small
  obtain ⟨F,h,pay⟩ := cost r big s b u 0
  obtain ⟨S,rep,near,bound⟩ := pay l le τ tp small
  refine ⟨S,pointwise r big (Finset.Subset.refl _) h.family.toAtScales rep near,?_⟩
  simpa only [zero_mul,zero_add] using bound

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshot
