import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderField
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMate

/-! # From a signed interval to the entire physical pair

The hypothesis Paired supplies an actual compact connection in the
physical transfer. A lift of unrestricted signed time alone does not
give this hypothesis. When two original roots flank the first end,
minimality includes that physical connection in the lift.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPhysical

open Electrostatics Conditioned SignSpread EventModel Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointMixedSliceMap JointMixedRegularTest JointOrderScale JointOrderCurve JointOrderCoord
open JointMixedMate JointMixedContinuum JointMixedLocus JointMixedComponent

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {K U : Set Space} {a b x y : Space} {k : Axis}

theorem bridge (op : IsOpen U) (hx : x ∈ U) (ha : a ∈ connectedComponentIn U x)
    (hb : b ∈ connectedComponentIn U x) :
    ∃ K ⊆ U, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ a ∈ K ∧ b ∈ K := by
  have path := op.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hx)
  have get {z} (hz : z ∈ connectedComponentIn U x) : JoinedIn U x z :=
    (path.joinedIn x (mem_connectedComponentIn hx) z hz).mono (connectedComponentIn_subset ..)
  obtain ⟨f,hf⟩ := get ha
  obtain ⟨g,hg⟩ := get hb
  have fx : x ∈ range f := ⟨0,f.source⟩
  have gx : x ∈ range g := ⟨0,g.source⟩
  exact ⟨range f ∪ range g,union_subset (range_subset_iff.mpr hf) (range_subset_iff.mpr hg),
    (isCompact_range f.continuous).union (isCompact_range g.continuous),
    IsPreconnected.union x fx gx (isPreconnected_range f.continuous)
      (isPreconnected_range g.continuous),
    Or.inl fx,Or.inl ⟨1,f.target⟩,Or.inr ⟨1,g.target⟩⟩

theorem minimal (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y) :
    MinimalJoin ((0:ℝ),x) (0,y) (component p q i j x) := by
  obtain ⟨rx,hy⟩ := ends r d pair
  obtain ⟨cp,con⟩ := complete r d rx
  refine ⟨cp,con.2,seated rx _ _,hy,?_⟩
  intro A sub ca pa hx hy
  exact (JointMixedComponent.pair r d (other pair)
    (sub.trans (connectedComponentIn_subset ..)) ca ⟨⟨_,hx⟩,pa⟩ hx hy).1.symm.subset

theorem live (r : Ready p q) (d : Directed q i j) :
    ∃ l, (merge q i j - q) l ≠ 0 := by
  exact ⟨i,by rw [Pi.sub_apply,JointWeakDeleteMerge.zero q d.ne,zero_sub]
              exact neg_ne_zero.mpr (r.prepared.active _)⟩

variable [NeZero n]

def Confined (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (m : ℕ) (x : Space) :=
  InjOn (height k) (component p q i j x) ∧
    ∀ w ∈ component p q i j x, w.2 ∈ smallField p q (tol m)

theorem trapped (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (cp : IsCompact K) (pc : IsPreconnected K) (sub : K ⊆ zone p q (merge q i j) k m)
    (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (ra : Equilibrium p q a) (rb : Equilibrium p q b) (lo : a k < x k) (hi : x k < b k) :
    component p q i j x ⊆ curve p q (merge q i j) k m K ∧ Confined p q i j k m x := by
  obtain ⟨rx,hy⟩ := ends r d pair
  have act : ∃ l, q l ≠ 0 := ⟨i,r.prepared.active i⟩
  obtain ⟨cc,conn,inj⟩ := lifted act (live r d) cp pc sub hx rx
  obtain ⟨inc,coord⟩ := follows act (live r d) sub
  obtain ⟨only,phys⟩ := exhausted r d rx (other pair) hy
  have sa : a ≠ x := fun e => lo.ne (e ▸ rfl)
  have sb : b ≠ x := fun e => hi.ne' (e ▸ rfl)
  have inside := JointOrderTrap.trap (minimal r d pair) cc conn (JointOrderCoord.continuous k)
    inc (fun w hw => (phys w hw).2) coord (start sub hx rx) (start sub ha ra) (start sub hb rb)
    lo hi (fun h => Prod.ext rfl ((only _ h).resolve_left sa))
    (fun h => Prod.ext rfl ((only _ h).resolve_left sb))
  exact ⟨inside,inj.mono inside,fun _ h => JointOrderField.along act sub le_rfl _ (inside h)⟩

theorem confined (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (vis : Visible p q (merge q i j) k m x)
    (ha : a ∈ connectedComponentIn (zone p q (merge q i j) k m) x)
    (hb : b ∈ connectedComponentIn (zone p q (merge q i j) k m) x)
    (ra : Equilibrium p q a) (rb : Equilibrium p q b) (lo : a k < x k) (hi : x k < b k) :
    Confined p q i j k m x := by
  have hx := inside ⟨i,r.prepared.active i⟩ (ends r d pair).1 vis
  obtain ⟨K,sub,cp,pc,mem,ma,mb⟩ := bridge (opened (live r d) _ _ _) hx ha hb
  exact (trapped r d pair cp pc sub mem ma mb ra rb lo hi).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPhysical
