import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSwitch

/-! # The signed arc is independent of the comparison that found it

Take the nonnegative part of the unrestricted zero graph at points
having some local real coordinate. The whole arc is one component of
this set. Hence different height coordinates, comparison donors and
detector precisions cannot produce different arcs at the same end.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeUnique

open Electrostatics SignSpread.EventModel Set Filter Topology
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteSpine JointMixedEnds
open JointMixedSliceMap JointOrderCoord JointBridgeSection JointBridgeEnd

set_option autoImplicit false
noncomputable section

variable {n m a : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y z : Space} {k b : Axis} {h g : ℝ → Point}

def region (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  {w : Point | 0 ≤ w.1 ∧ w ∈ graph p q Q ∧ ∃ f, Coordinate (graph p q Q) w f}

theorem charts (p : Fin n → Space) (q Q : Fin n → ℝ) :
    ∀ w ∈ region p q Q, ∃ f, Coordinate (region p q Q) w f := by
  rintro w ⟨_,_,f,ct,U,hu,inj⟩
  refine ⟨f,ct,U,hu,inj.mono ?_⟩
  exact fun _ h => ⟨h.1.2.1,h.2⟩

theorem tip (r : Ready p q) (rx : Equilibrium p q x) (Q : Fin n → ℝ) :
    Tip (region p q Q) (0,x) := by
  have c : Coordinate (surface p q Q) (0,x) Prod.fst :=
    JointMixedCoordinates.regular (by simpa [load] using r.prepared.initial x rx)
  obtain ⟨ct,U,hu,inj⟩ := c
  have nb : {w : Point | w.1 < 1} ∈ 𝓝 ((0:ℝ),x) :=
    continuous_fst.continuousAt (gt_mem_nhds zero_lt_one)
  refine ⟨Prod.fst,⟨ct,U ∩ _,inter_mem hu nb,inj.mono ?_⟩,fun _ hw => hw.1⟩
  rintro w ⟨⟨pos,root,_⟩,mem,lt⟩
  exact ⟨⟨⟨pos,le_of_lt lt⟩,Or.inl root⟩,mem⟩

def Full (p : Fin n → Space) (q Q : Fin n → ℝ) (x y : Space) (K : Set Point) :=
  x ≠ y ∧ Equilibrium p q x ∧ Equilibrium p q y ∧ K ⊆ region p q Q ∧
    IsCompact K ∧ IsConnected K ∧ ((0:ℝ),x) ∈ K ∧ ((0:ℝ),y) ∈ K

def Joined (p : Fin n → Space) (q Q : Fin n → ℝ) (x y : Space) :=
  ∃ K, Full p q Q x y K

variable {K : Set Point}

theorem component (r : Ready p q) (s : Full p q Q x y K) :
    K = connectedComponentIn (region p q Q) (0,x) ∧
      ∀ u, ((0:ℝ),u) ∈ K → u = x ∨ u = y := by
  obtain ⟨ne,rx,ry,sub,cp,cn,l,r'⟩ := s
  obtain ⟨eq,only,_⟩ := JointMixedEnds.pair (charts p q Q)
    (fun e => ne (congrArg Prod.snd e)) (tip r rx Q) (tip r ry Q) sub cp cn l r'
  refine ⟨eq,?_⟩
  intro u hu
  have root : Equilibrium p q u := by
    have val := (sub hu).2.1
    change Equilibrium p (load q Q 0) u at val
    simpa [load] using val
  exact (only _ hu (tip r root _)).imp (congrArg Prod.snd) (congrArg Prod.snd)

theorem Joined.reverse (s : Joined p q Q x y) : Joined p q Q y x := by
  obtain ⟨K,ne,rx,ry,sub,cp,cn,hx,hy⟩ := s
  exact ⟨K,ne.symm,ry,rx,sub,cp,cn,hy,hx⟩

theorem unique (r : Ready p q) (s : Joined p q Q x y) (t : Joined p q Q x z) : y = z := by
  obtain ⟨U,hu⟩ := s
  obtain ⟨V,hv⟩ := t
  have eq := (component r hu).1.trans (component r hv).1.symm
  exact ((component r hv).2 _ (eq ▸ hu.2.2.2.2.2.2.2)).resolve_left hu.1.symm

variable [NeZero n] {i j : Fin n}

theorem full (arc : Arc p q i j x y k m h) :
    Full p q (merge q i j) x y (h '' Icc 0 1) := by
  have a := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have b' := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨?_,?_,?_,?_,isCompact_Icc.image_of_continuousOn arc.cont,
    isConnected_Icc zero_le_one |>.image h arc.cont,⟨0,a,arc.first⟩,⟨1,b',arc.last⟩⟩
  · intro eq
    have same := arc.ordered 1 b'
    rw [arc.last,← eq,JointBridgeDeparture.start] at same
    exact zero_ne_one same
  · simpa [arc.first,load] using arc.zero _ a
  · simpa [arc.last,load] using arc.zero _ b'
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨nonnegative arc hu,arc.zero _ hu,_,arc.regular _ hu⟩

theorem same (r : Ready p q) (one : Arc p q i j x y k m h)
    (two : Arc p q i j x z b a g) :
    y = z ∧ h '' Icc (0:ℝ) 1 = g '' Icc (0:ℝ) 1 :=
  ⟨unique r ⟨_,full one⟩ ⟨_,full two⟩,
    (component r (full one)).1.trans (component r (full two)).1.symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeUnique
