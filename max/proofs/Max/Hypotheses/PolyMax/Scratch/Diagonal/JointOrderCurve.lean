import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSection

/-! # Ordered signed lifts with a common zero slice

A connected base in the two good regions gives two compact connected
lifts. Their zero-time sets coincide exactly, including roots that
need not have been in the base. This uses the common comparison
radius and the unmodified initial field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCurve

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceGain JointOrderScale
open JointOrderCoord JointOrderSection JointMixedEnds

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ}
  {K : Set Space} {x u : Space} {k : Axis}

def curve (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) (K : Set Space) :=
  {w : Point | ∃ y ∈ K, ∃ u, Solves p q Q k m y u ∧ atPoint k (base p q Q y) u = w}

theorem start (sub : K ⊆ zone p q Q k m) (hx : x ∈ K) (root : Equilibrium p q x) :
    ((0:ℝ),x) ∈ curve p q Q k m K :=
  ⟨x,hx,0,zero (sub hx) root,JointMixedSliceChannel.center ..⟩

theorem common (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (sub : K ⊆ zone p q Q k m) (hit : ((0:ℝ),x) ∈ curve p q Q k m K) :
    ((0:ℝ),x) ∈ curve p q R k m K := by
  obtain ⟨y,hy,v,hv,ev⟩ := hit
  have sp := (safety (sub hy).1.1 live act).pos
  have read : v k = 0 := by
    have eq := congrArg Prod.fst ev
    simpa [base,atPoint,sp.ne'] using eq
  have same : atPoint k (base p q R y) v = atPoint k (base p q Q y) v := by
    simp [atPoint,base,read]
  have hv' := hv.2
  rw [model,ev] at hv'
  exact ⟨y,hy,v,⟨hv.1,by rw [model,same,ev]; simpa [load] using hv'⟩,same.trans ev⟩

theorem follows (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (sub : K ⊆ zone p q Q k m) :
    curve p q Q k m K ⊆ graph p q Q ∧
      ∀ w ∈ curve p q Q k m K, Coordinate (graph p q Q) w (height k) := by
  have both (w) (hw : w ∈ curve p q Q k m K) :
      w ∈ graph p q Q ∧ Coordinate (graph p q Q) w (height k) := by
    obtain ⟨y,hy,v,hv,rfl⟩ := hw
    obtain ⟨off,b⟩ := control live act (sub hy) hv.1
    have mem : atPoint k (base p q Q y) v ∈ graph p q Q := ⟨off,hv.2⟩
    exact ⟨mem,local_height (safety (sub hy).1.1 live act).pos.ne' mem b⟩
  exact ⟨fun _ h => (both _ h).1,fun _ h => (both _ h).2⟩

theorem lifted (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (cp : IsCompact K) (pc : IsPreconnected K) (sub : K ⊆ zone p q Q k m)
    (hx : x ∈ K) (root : Equilibrium p q x) :
    IsCompact (curve p q Q k m K) ∧ IsPreconnected (curve p q Q k m K) ∧
      InjOn (height k) (curve p q Q k m K) := by
  obtain ⟨g,cg,good⟩ := section_exists live act cp pc sub hx root
  haveI := isCompact_iff_compactSpace.mp cp
  haveI := isPreconnected_iff_preconnectedSpace.mp pc
  let V := fun y : K => base p q Q y.val
  let f := fun y : K => atPoint k (V y) (g y)
  have cv : Continuous V := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (continuousAt_const.prodMk_nhds continuous_subtype_val.continuousAt).prodMk_nhds
      ((cont (sub y.property).1.1 act q).comp continuous_subtype_val.continuousAt)
  have cf : Continuous f := (JointMixedSliceLift.eval_cont k).comp (cv.prodMk cg)
  have eq : curve p q Q k m K = range f := by
    ext w
    constructor
    · rintro ⟨y,hy,v,hv,rfl⟩
      exact ⟨⟨y,hy⟩,by unfold f; rw [(good ⟨y,hy⟩ v).mp hv]⟩
    rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,g y,(good y _).mpr rfl,rfl⟩
  have compact : IsCompact (curve p q Q k m K) := by rw [eq]; exact isCompact_range cf
  have pre : IsPreconnected (curve p q Q k m K) := by rw [eq]; exact isPreconnected_range cf
  obtain ⟨inc,coord⟩ := follows live act sub
  exact ⟨compact,pre,JointOrderTrap.ordered compact pre (JointOrderCoord.continuous k) inc coord⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCurve
