import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRoute

/-! # First loss of a regular branch

Every original observation either reaches the terminal slice through
regular points or has an actual closure point at a positive time t
with regular time domain exactly [0,t). This statement is per start,
so no common observation time is presupposed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFirst

open Electrostatics Set Filter Topology SignSpread Graph
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x y : Space}
  {h : Nondegenerate p q x} {t : unitInterval}

def First (h : Nondegenerate p q x) (Q : Fin n → ℝ) (t : unitInterval) (y : Space) :=
  (t,y) ∈ closure (arc h Q) ∧ Prod.fst '' arc h Q = Iio t

theorem unique {a b : unitInterval × Space} (ha : a ∈ arc h Q) (hb : b ∈ arc h Q)
    (same : a.1 = b.1) : a = b := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact congrArg Subtype.val (Sheet.injective (chart (JointWeakDeleteRoute.cont q Q))
    (base h Q) hu hv same)

theorem separate {g : Nondegenerate p q y} {a : unitInterval × Space}
    (ha : a ∈ arc h Q) (hb : a ∈ arc g Q) : x = y := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,e⟩ := hb
  have pair := (connectedComponent_eq hu).trans (connectedComponent_eq
    (show u ∈ connectedComponent (base g Q) from (show v = u from Subtype.ext e) ▸ hv)).symm
  have same : base h Q = base g Q := Sheet.injective (chart (JointWeakDeleteRoute.cont q Q))
    (base h Q) mem_connectedComponent (pair.symm ▸ mem_connectedComponent) rfl
  exact congrArg (fun z => z.val.2) same

theorem closed {a : unitInterval × Space} (lim : a ∈ closure (arc h Q))
    (reg : Nondegenerate p (w q Q a.1) a.2) : a ∈ arc h Q := by
  let y : solutions p (w q Q) := ⟨a,reg⟩
  exact ⟨y,(IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent) y lim,rfl⟩

theorem pos (f : First h Q t y) : 0 < t :=
  show 0 ∈ Iio t from f.2 ▸ (show 0 ∈ Prod.fst '' arc h Q from ⟨_,initial h Q,rfl⟩)

theorem not_reg (f : First h Q t y) : ¬ Nondegenerate p (w q Q t) y := by
  intro reg
  have bad : t ∈ Prod.fst '' arc h Q := ⟨_,closed f.1 reg,rfl⟩
  rw [f.2] at bad
  exact lt_irrefl t bad

theorem later {a : unitInterval × Space} (ha : a ∈ arc h Q) (ht : a.1 < 1) :
    ∃ z ∈ arc h Q, a.1 < z.1 := by
  obtain ⟨u,hu,rfl⟩ := ha
  have cw := JointWeakDeleteRoute.cont q Q
  have op := open_time cw _ (Interval.components (chart cw) (base h Q))
  have near := op.mem_nhds (mem_image_of_mem _ hu)
  obtain ⟨v,hv,sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
    (show time u < 1 from ht)).mp (mem_nhdsWithin_of_mem_nhds near)
  obtain ⟨s,l,r⟩ := exists_between (show time u < v from hv)
  obtain ⟨z,hz,rfl⟩ := sub ⟨l,r⟩
  exact ⟨_,⟨z,hz,rfl⟩,l⟩

theorem reach (f : (t,y) ∈ closure (arc h Q)) {s : unitInterval} (lt : s < t) :
    s ∈ Prod.fst '' arc h Q := by
  have near : ∀ᶠ z : unitInterval × Space in 𝓝 (t,y), s < z.1 :=
    (continuous_fst.continuousAt).eventually (lt_mem_nhds lt)
  obtain ⟨z,hz,gt⟩ := ((mem_closure_iff_frequently.mp f).and_eventually near).exists
  have pre : IsPreconnected (arc h Q) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  exact pre.intermediate_value (initial h Q) hz continuous_fst.continuousOn
    (show s ∈ Icc (0:unitInterval) z.1 from ⟨unitInterval.nonneg s,gt.le⟩)

theorem classify (h : Nondegenerate p q x) (cp : IsCompact (closure (arc h Q))) :
    (∃ y, (1,y) ∈ arc h Q) ∨ ∃ t y, First h Q t y := by
  by_cases ends : ∃ y, (1,y) ∈ arc h Q
  · exact .inl ends
  obtain ⟨⟨t,y⟩,fin,mx⟩ := cp.exists_isMaxOn ⟨_,subset_closure (initial h Q)⟩
    continuous_fst.continuousOn
  refine .inr ⟨t,y,fin,Subset.antisymm ?_ (fun _ lt => reach fin lt)⟩
  rintro _ ⟨z,hz,rfl⟩
  have under : z.1 < 1 := lt_of_le_of_ne z.1.2.2 fun e =>
    ends ⟨z.2,by rw [← e]; exact hz⟩
  obtain ⟨a,ha,gt⟩ := later hz under
  exact gt.trans_le (mx (subset_closure ha))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFirst
