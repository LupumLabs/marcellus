import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCarry
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseThrough
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseInventory
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCommon
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSides

/-! # Saved starts require a physically weak target

The common section gives visibility at both original ends, including
the end from which no comparison was requested. Thus through saves
outside a polynomial fee require both the slope and the size of the
dipole force to be small relative to the original array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseWeak

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedLocus JointOrderScale JointOrderStar
open JointBridgeSection JointBridgeRequest JointDoseInventory JointDoseStrong
open JointDoseLong JointMixedRegularTest Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i l : Fin n} {T : Finset Space} {F : Finset (Edge n)}
  {x y z : Space} {e : Name n} {k : Axis}

theorem endpoints (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (d : Directed q l j) (a : asks p q j T F m l x y) :
    ∃ k, Visible p q (merge q l j) k (m+26) x ∧ Visible p q (merge q l j) k (m+26) y := by
  obtain ⟨i,hi,k,same⟩ := a
  obtain ⟨act,rfl⟩ := mem_filter.mp hi
  obtain ⟨tx,out⟩ := good.start act
  have di := JointOrderSides.direction big sub act
  obtain ⟨f,h,arc,_,_,along⟩ := JointDoseCommon.sections r di d
    (used r big sub act).1 tx out same
  have pass (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      Visible p q (merge q l j) k (m+26) (f u).2 := by
    obtain ⟨_,w,_,inZone,near,_⟩ := along u hu
    exact JointDoseCarry.visible ⟨i,r.prepared.active i⟩ (JointOrderPhysical.live r d) inZone near
  exact ⟨k,by simpa only [arc.first] using pass 0 ⟨le_rfl,zero_le_one⟩,
    by simpa only [arc.last] using pass 1 ⟨zero_le_one,le_rfl⟩⟩

theorem visible (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (he : e ∈ requests p q j T F m) (hx : x ∈ endsOf e)
    (hl : m+26 ≤ L) : ∃ k, Visible p q (merge q e.1 j) k L x := by
  obtain ⟨k,a,b⟩ : ∃ k, Visible p q (merge q e.1 j) k (m+26) e.2.1 ∧
      Visible p q (merge q e.1 j) k (m+26) e.2.2 := by
    rcases (mem_filter.mp he).2.2.2 with h|h
    · exact endpoints r big sub good (direct big he) h
    obtain ⟨k,b,a⟩ := endpoints r big sub good (direct big he) h
    exact ⟨k,a,b⟩
  have v : Visible p q (merge q e.1 j) k (m+26) x := by
    simp only [endsOf,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact a
    exact b
  exact ⟨k,(mul_le_mul_of_nonneg_right (JointOrderPivot.mono hl)
    (pow_nonneg (JointMixedLinear.slope_nonneg p q x) 3)).trans v⟩

theorem incidence (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hl : m+26 ≤ L) (hx : x ∈ saved p q j T F m l)
    (strong : Strong p q (merge q l j) L x) :
    x ∈ travelers p q (merge q l j) L T := by
  obtain ⟨z,path,_⟩ := reach r big sub good hx
  have tx := kept _ _ _ _ _ _ _ hx
  obtain ⟨e,he,rfl,mem⟩ := JointDoseInventory.mem.mp hx
  have a := (mem_filter.mp he).1
  obtain ⟨k,hk⟩ := visible r big sub good a mem hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨tx,k,path.first,hk,strong⟩,
    (JointDoseThrough.both r (direct big a) path).1⟩

theorem weak (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hl : m+26 ≤ L) (hx : x ∈ saved p q j T F m l)
    (out : x ∉ travelers p q (merge q l j) L T) :
    slope p (merge q l j - q) x < tol L * slope p q x ∧
    ‖field p (merge q l j - q) x‖ < tol L * (gap p x * slope p q x) := by
  have no := fun h => out (incidence r big sub good hl hx h)
  obtain ⟨z,path,_⟩ := reach r big sub good hx
  exact ⟨lt_of_not_ge (fun le => no (of_slope path.first.1 le)),
    lt_of_not_ge (fun le => no (of_field le))⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j l : Fin n}
      {T : Finset Space} {F : Finset (Edge n)} {m L : ℕ},
      Ready p q → Hub q j → F ⊆ pool p q j T → Good p q j T m F → m+26 ≤ L →
      ((saved p q j T F m l).filter (Strong p q (merge q l j) L)).card ≤ K*n*(L+1)^3 := by
  obtain ⟨K,h⟩ := JointDoseLong.count
  refine ⟨K,?_⟩
  intro n _ p q j l T F m L r big sub good hl
  by_cases eq : l = j
  · apply le_trans (b := 0) _ (Nat.zero_le _)
    rw [nonpos_iff_eq_zero,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨e,he,a,_⟩ := JointDoseInventory.mem.mp (mem_filter.mp hx).1
      exact (direct big (mem_filter.mp he).1).ne (a.trans eq)
  exact (card_le_card fun x hx => incidence r big sub good hl
    (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
    (h ⟨l,r.prepared.active l⟩ (JointOrderPhysical.live r
      (show Directed q l j from ⟨eq,big _⟩)) L T)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseWeak
