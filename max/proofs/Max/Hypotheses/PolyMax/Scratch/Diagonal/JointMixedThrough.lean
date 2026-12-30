import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrementRoot
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialContact
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContinuation

/-! # A through trajectory is isolated inside the full moving zero set

A continuous inverse of time gives compactness when a regular
component covers both boundary times. The component is also relatively
open among all actual zeros, including singular zeros and the removed
pole. A connected set meeting it cannot contain another initial root.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThrough

open Electrostatics Challenge SignSpread Graph Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteInventory JointWeakDeleteSafe
open JointWeakDeletePolynomialContact JointMixedReached JointWeakDeletePairs
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {K : Set (ℝ × Space)}

theorem complete {h : Nondegenerate p q x} (endpt : (1,y) ∈ arc h Q) :
    IsCompact (arc h Q) := by
  let a := base h Q
  let U := connectedComponent a
  letI : Nonempty (solutions p (w q Q)) := ⟨a⟩
  have ch := chart (p := p) (JointWeakDeleteRoute.cont q Q)
  have patch : Sheet.Patch time U :=
    ⟨Interval.components ch a,isPreconnected_connectedComponent,Sheet.injective ch a⟩
  have cover : time '' U = univ := by
    obtain ⟨b,hb,eq⟩ := endpt
    have fin : time b = 1 := congrArg Prod.fst eq
    refine eq_univ_of_forall fun t => ?_
    apply patch.con.intermediate_value (show a ∈ U from mem_connectedComponent)
      hb ch.continuous.continuousOn
    rw [fin]
    exact ⟨unitInterval.nonneg t,unitInterval.le_one t⟩
  have cp : IsCompact (time '' U) := cover ▸ isCompact_univ
  have eq : Function.invFunOn time U '' (time '' U) = U := by
    rw [image_image]
    exact (patch.inj.leftInvOn_invFunOn.eqOn.image_eq).trans (image_id _)
  have cu : IsCompact U := eq ▸ cp.image_of_continuousOn (Sheet.inverse ch patch)
  exact cu.image continuous_subtype_val

theorem no_other {z : Space} {h : Nondegenerate p q x} (endpt : (1,z) ∈ arc h (merge q i j))
    (sub : K ⊆ surface p q (merge q i j)) (con : IsConnected K)
    (left : ((0:ℝ),x) ∈ K) (right : ((0:ℝ),y) ∈ K) : x = y := by
  let A := arc h (merge q i j)
  let f (a : K) : unitInterval × Space := (⟨a.val.1,(sub a.property).1⟩,a.val.2)
  have ct : Continuous f :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  have op : IsOpen (f ⁻¹' A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have on : At p q i j (f a).1 x (f a).2 := ⟨h,ha⟩
    have off := (JointWeakDeleteRoute.regular (show f a ∈ A from ha)).1.1
    have near : ∀ᶠ b in 𝓝 a, ∀ k, (f b).2 ≠ p k :=
      eventually_all.mpr fun k => ct.snd.continuousAt.eventually_ne (off k)
    filter_upwards [near,ct.continuousAt.eventually (JointWeakDeleteContinuation.nearby on)]
      with b clear localize
    rcases (sub b.property).2 with root|⟨_,k,eq,_⟩
    · obtain ⟨_,mem⟩ := localize root
      exact mem
    exact False.elim (clear k eq)
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp con
  have both : IsClopen (f ⁻¹' A) := ⟨(complete endpt).isClosed.preimage ct,op⟩
  have eq := both.eq_univ ⟨⟨_,left⟩,JointWeakDeleteRoute.initial h _⟩
  have last : ((0:unitInterval),y) ∈ A :=
    show (⟨_,right⟩ : K) ∈ f ⁻¹' A by rw [eq]; trivial
  exact congrArg Prod.snd (JointWeakDeleteFirst.unique (JointWeakDeleteRoute.initial h _) last rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThrough
