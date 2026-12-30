import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMultiplicity

/-! # One regular branch through the whole directed transfer

A fixed closed ball must avoid the sites. At every time each zero in
that ball must be regular and in its interior. Compactness then applies
to the component through the specified initial root, including time one.
Different starts have disjoint images at every common time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlight

open Electrostatics Set Filter Topology SignSpread Graph Metric
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteMultiplicity

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {R : ℝ} {h : Nondegenerate p q x}

structure Guarded (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (R : ℝ) : Prop where
  pos : 0 < R
  clear : ∀ y, dist x y ≤ R → ∀ k, y ≠ p k
  strict : ∀ t : unitInterval, ∀ y, dist x y ≤ R → field p (w q Q t) y = 0 →
    dist x y < R ∧ Function.Bijective (fderiv ℝ (field p (w q Q t)) y)

theorem interior (g : Guarded p q Q x R)
    {a : unitInterval × Space} (mem : a ∈ arc h Q) : dist x a.2 < R := by
  have pre : IsPreconnected (arc h Q) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  by_contra! bad
  have ct : Continuous (fun z : unitInterval × Space => dist x z.2) :=
    continuous_const.dist continuous_snd
  obtain ⟨b,hb,e⟩ := pre.intermediate_value (initial h Q) mem ct.continuousOn
    (show R ∈ Icc (dist x x) (dist x a.2) from ⟨by simpa using g.pos.le,bad⟩)
  exact ne_of_lt (g.strict _ _ e.le (regular hb).1.2).1 e

theorem regular_limit (g : Guarded p q Q x R)
    {a : unitInterval × Space} (mem : a ∈ closure (arc h Q)) :
    Nondegenerate p (w q Q a.1) a.2 := by
  have ct : Continuous (fun z : unitInterval × Space => dist x z.2) :=
    continuous_const.dist continuous_snd
  have near : dist x a.2 ≤ R :=
    closure_minimal (fun _ hz => (interior g hz).le) (isClosed_le ct continuous_const) mem
  have off := g.clear _ near
  have zero : field p (w q Q a.1) a.2 = 0 := by
    by_contra nz
    have far := (Transport.smooth (w q Q a.1) off).continuousAt.eventually_ne nz
    have ct : Continuous (fun z : unitInterval × Space => (w q Q z.1,z.2)) :=
      ((cont q Q).comp continuous_fst).prodMk continuous_snd
    obtain ⟨b,hb,no⟩ := ((mem_closure_iff_frequently.mp mem).and_eventually
      ((ct.continuousAt (x := a)).eventually far)).exists
    exact no (regular hb).1.2
  exact ⟨⟨off,zero⟩,(g.strict _ _ near zero).2⟩

theorem compact (g : Guarded p q Q x R) (h : Nondegenerate p q x) : IsCompact (arc h Q) := by
  have closed : IsClosed (arc h Q) :=
    isClosed_of_closure_subset fun _ a => JointWeakDeleteFirst.closed a (regular_limit g a)
  apply (isCompact_univ.prod (isCompact_closedBall x R)).of_isClosed_subset closed
  intro a ha
  exact ⟨mem_univ _,mem_closedBall.mpr ((dist_comm ..).trans_le (interior g ha).le)⟩

theorem trajectory (g : Guarded p q Q x R) (h : Nondegenerate p q x) :
    ∃ γ : unitInterval → Space, Continuous γ ∧ γ 0 = x ∧ ∀ t,
      dist x (γ t) < R ∧ (t,γ t) ∈ arc h Q ∧ Nondegenerate p (w q Q t) (γ t) := by
  obtain ⟨f,cf,init,lift⟩ := Interval.section_of_compact (chart (p := p) (cont q Q))
    (show time (base h Q) = 0 from rfl) (Subtype.isCompact_iff.mpr (compact g h))
  have sub := (isPreconnected_range cf).subset_connectedComponent
    (show base h Q ∈ range f from ⟨0,init⟩)
  refine ⟨fun t => (f t).val.2,(continuous_subtype_val.comp cf).snd,
    congrArg (fun z => z.val.2) init,fun t => ?_⟩
  have mem : (t,(f t).val.2) ∈ arc h Q :=
    ⟨_,sub (mem_range_self t),Prod.ext (lift t) rfl⟩
  have lt := interior g mem
  have good := regular mem
  exact ⟨lt,mem,good⟩

theorem avoids (g : Guarded p q (merge q i j) x R) : ¬∃ t y, Hits p q i j t y x := by
  rintro ⟨t,y,h,hit⟩
  exact JointWeakDeleteFirst.not_reg hit (regular_limit g hit.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlight
