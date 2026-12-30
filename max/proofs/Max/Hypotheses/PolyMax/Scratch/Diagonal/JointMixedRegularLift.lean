import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularDetector
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMinority

/-! # A connected channel of approximate regular observations has one lift

Use the spatial comparison ball in each time slice. A true zero
in that ball lies strictly inside and is regular. Thus meeting a
specified compact component is simultaneously open and closed in
the channel. There is no time subdivision and no lower bound on
the duration of the visit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularLift

open Electrostatics SignSpread Graph Resolution Resolution.SplitScale Conditioned Set
open JointMixedRegularTest JointMixedTube JointWeakDeleteSpine

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y : Space} {C : Set (ℝ × Space)} {w z : ℝ × Space}

theorem regular (live : ∃ i, q i ≠ 0) (small : x ∈ smallField p q (tol (depth m)))
    (gain : Gain p q x (scaleBits m)) (root : Equilibrium p q y)
    (close : dist x y ≤ reach p x (scaleBits m)) :
    dist x y < reach p x (scaleBits m) ∧ Nondegenerate p q y := by
  have strict : dist x y < reach p x (scaleBits m) :=
    lt_of_le_of_ne close fun e => SplitTrap.boundary live gain small le_rfl e
      (Barrier.root_mem live root (pos _))
  have inj : Function.Injective (fderiv ℝ (field p q) y).toLinearMap := by
    intro u v e
    have eq : fderiv ℝ (field p q) y u = fderiv ℝ (field p q) y v := e
    have h := SplitGain.nearby live small.1 gain close (u-v)
    rw [map_sub,eq,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right h (slope_pos live small.1)))
  exact ⟨strict,root,inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem unique (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (gain : Gain p q x m)
    (other : Equilibrium p q y) (close : dist x y ≤ reach p x m) : x = y := by
  have e := SplitGain.relative live root.1 gain
    (show dist x x ≤ reach p x m by rw [dist_self]; exact (reach_pos root.1 m).le) close
  rw [root.2,other.2,sub_zero,zero_sub,norm_neg] at e
  have f : ‖fderiv ℝ (field p q) x (y-x)‖ ≤ 0 := by linarith
  have le := (gain (y-x)).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) f)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right le (slope_pos live root.1)))).symm

def carries (p : Fin n → Space) (C : Set (ℝ × Space)) (L : ℕ) :=
  {w : ℝ × Space | ∃ y, (w.1,y) ∈ C ∧ dist w.2 y ≤ reach p w.2 L}

theorem continuous_reach (p : Fin n → Space) (L : ℕ) :
    Continuous (fun x => reach p x L) := (RayLayers.gap_cont p).div_const _

theorem closed (p : Fin n → Space) (cp : IsCompact C) (L : ℕ) :
    IsClosed (carries p C L) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp cp
  let V := {a : (ℝ × Space) × C | a.2.val.1 = a.1.1 ∧
    dist a.1.2 a.2.val.2 ≤ reach p a.1.2 L}
  have cl : IsClosed V :=
    (isClosed_eq (continuous_subtype_val.comp continuous_snd).fst continuous_fst.fst).inter
      (isClosed_le (continuous_fst.snd.dist (continuous_subtype_val.comp continuous_snd).snd)
        ((continuous_reach p L).comp continuous_fst.snd))
  have eq : carries p C L = Prod.fst '' V := by
    ext w
    constructor
    · rintro ⟨y,h,g⟩
      exact ⟨(w,⟨(w.1,y),h⟩),⟨rfl,g⟩,rfl⟩
    rintro ⟨⟨w,⟨⟨t,y⟩,h⟩⟩,⟨e,b⟩,rfl⟩
    change t = w.1 at e
    exact ⟨y,e ▸ h,b⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

def point (w : channel p q Q m) : unitInterval × Space :=
  (⟨w.val.1,w.property.1.1.le,w.property.1.2.le⟩,w.val.2)

theorem point_cont : Continuous (point (p := p) (q := q) (Q := Q) (m := m)) :=
  (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd

theorem opened (live : ActiveLine q Q) (a : ℝ × Space) (m : ℕ) :
    IsOpen {w : channel p q Q m | w.val ∈ carries p (connectedComponentIn (surface p q Q) a)
      (scaleBits m)} := by
  let C := connectedComponentIn (surface p q Q) a
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro w ⟨y,h,close⟩
  have root : Equilibrium p (load q Q w.val.1) y :=
    (connectedComponentIn_subset _ _ h).2.resolve_right fun e => w.property.1.2.ne e.1
  obtain ⟨strict,reg⟩ := regular (live _ w.property.1) w.property.2.1 w.property.2.2 root close
  let W := solutions p (JointWeakDeleteRoute.w q Q)
  let b : W := ⟨((point w).1,y),reg⟩
  let F (u : W) : ℝ × Space := ((time u : ℝ),u.val.2)
  have ct : Continuous F := (continuous_subtype_val.comp Graph.cont).prodMk continuous_subtype_val.snd
  have sub : F '' connectedComponent b ⊆ surface p q Q := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨(time u).property,Or.inl u.property.1⟩
  have here : F '' connectedComponent b ⊆ C := by
    rw [show C = connectedComponentIn (surface p q Q) (F b) from connectedComponentIn_eq h]
    exact (isPreconnected_connectedComponent.image F ct.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F mem_connectedComponent) sub
  have chart := Graph.chart (p := p) (JointWeakDeleteRoute.cont q Q)
  let V := {u : W × Space | u.1 ∈ connectedComponent b ∧
    dist u.2 u.1.val.2 < reach p u.2 (scaleBits m)}
  have op : IsOpen V := ((Interval.components chart b).preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.dist (continuous_subtype_val.comp continuous_fst).snd)
      ((continuous_reach p _).comp continuous_snd))
  have idOpen : IsOpenMap (id : Space → Space) := fun U g => by simpa using g
  let H : W × Space → unitInterval × Space := Prod.map time id
  have openImage : IsOpen (H '' V) := (chart.isOpenMap.prodMap idOpen) _ op
  refine ⟨point ⁻¹' (H '' V),?_,openImage.preimage point_cont,⟨(b,w.val.2),⟨mem_connectedComponent,
    strict⟩,rfl⟩⟩
  rintro v ⟨⟨u,x⟩,⟨hu,small⟩,e⟩
  have t : (time u : ℝ) = v.val.1 := congrArg (fun a : unitInterval × Space => (a.1:ℝ)) e
  have l : x = v.val.2 := congrArg Prod.snd e
  have mem : ((time u : ℝ),u.val.2) ∈ C := here (mem_image_of_mem _ hu)
  exact ⟨u.val.2,t ▸ mem,l ▸ small.le⟩


theorem separator (live : ActiveLine q Q) {a : ℝ × Space}
    (cp : IsCompact (connectedComponentIn (surface p q Q) a))
    (hw : w ∈ visible p q Q m) (inside : w ∈ connectedComponentIn (surface p q Q) a)
    (hz : z ∈ visible p q Q m) (near : z ∈ connectedComponentIn (channel p q Q m) w) :
    z ∈ connectedComponentIn (surface p q Q) a := by
  let C := connectedComponentIn (surface p q Q) a
  have clop : IsClopen {v : channel p q Q m | v.val ∈ carries p C (scaleBits m)} :=
    ⟨(closed p cp _).preimage continuous_subtype_val,opened live a m⟩
  have start : w ∈ channel p q Q m := JointMixedRegularTest.inside live hw
  have here : w ∈ carries p C (scaleBits m) :=
    ⟨w.2,inside,by rw [dist_self]; exact (reach_pos hw.2.1.1 _).le⟩
  rw [connectedComponentIn_eq_image start] at near
  obtain ⟨v,hv,rfl⟩ := near
  obtain ⟨y,hy,close⟩ := clop.connectedComponent_subset
    (show (⟨w,start⟩ : channel p q Q m).val ∈ carries p C (scaleBits m) from here) hv
  have root : Equilibrium p (load q Q v.val.1) y :=
    (connectedComponentIn_subset _ _ hy).2.resolve_right fun e => hz.1.2.ne e.1
  have eq := unique (live _ hz.1) hz.2.1 v.property.2.2 root close
  exact (show (v.val.1,v.val.2) ∈ C from eq.symm ▸ hy)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularLift
