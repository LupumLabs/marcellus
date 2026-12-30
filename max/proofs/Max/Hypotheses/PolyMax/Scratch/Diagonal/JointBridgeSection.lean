import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSection

/-! # A single actual pairing supplies a signed interval for another donor

There is no assumption that the second donor uses x or y. Matching
Cramer signs imply a positive excursion from x back to y in the
unrestricted load. Its height in physical time is still to be tested.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSection

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {x y : Space} {k : Axis}

structure Arc (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (x y : Space)
    (k : Axis) (m : ℕ) (h : ℝ → Point) : Prop where
  cont : ContinuousOn h (Icc 0 1)
  first : h 0 = (0,x)
  last : h 1 = (0,y)
  ordered : ∀ u ∈ Icc (0:ℝ) 1, progress k x y (h u) = u
  zero : ∀ u ∈ Icc (0:ℝ) 1, Equilibrium p (load q (merge q l j) (h u).1) (h u).2
  regular : ∀ u ∈ Icc (0:ℝ) 1, JointMixedEnds.Coordinate
    (graph p q (merge q l j)) (h u) (height k)
  small : ∀ u ∈ Icc (0:ℝ) 1, (h u).2 ∈ smallField p q (tol m)
  positive : ∀ u ∈ Ioo (0:ℝ) 1, 0 < (h u).1

def Agree (p : Fin n → Space) (q : Fin n → ℝ) (i l j : Fin n)
    (x : Space) (k : Axis) (m : ℕ) :=
  Visible p q (merge q i j) k m x ∧ Visible p q (merge q l j) k m x ∧
    0 < minor p q (merge q i j) k x * minor p q (merge q l j) k x

theorem comparison (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      K ⊆ zone p q (merge q i j) k m ∧ K ⊆ zone p q (merge q l j) k m ∧
      JointMixedLocus.component p q i j x ⊆ curve p q (merge q i j) k m K ∧
      ∃ h, Arc p q l j x y k m h ∧ ∀ u ∈ Icc (0:ℝ) 1,
        h u ∈ curve p q (merge q l j) k m K := by
  have hi : i ∈ senders j := Finset.mem_erase.mpr ⟨di.ne,Finset.mem_univ _⟩
  have hl : l ∈ senders j := Finset.mem_erase.mpr ⟨dl.ne,Finset.mem_univ _⟩
  obtain ⟨K,cp,pc,hx,a,b,ci,h,g,cl⟩ := JointBatchSection.lift r di (live r dl)
    pair tx (misses out hi hl k) same
  exact ⟨K,cp,pc,hx,a,b,ci,h,⟨g.cont,g.first,g.last,g.ordered,g.zero,g.regular,
    fun _ hu => JointOrderField.along ⟨i,r.prepared.active i⟩ b le_rfl _ (cl _ hu),
    g.positive⟩,cl⟩

theorem build (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) :
    ∃ h, Arc p q l j x y k m h := by
  obtain ⟨_,_,_,_,_,_,_,h,arc,_⟩ := comparison r di dl pair tx out same
  exact ⟨h,arc⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSection
