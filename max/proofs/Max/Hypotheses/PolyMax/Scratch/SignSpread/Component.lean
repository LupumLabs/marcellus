import Max.Hypotheses.PolyMax.Scratch.SignSpread.Graph
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Interval

/-! # Regular transport is equivalent to compactness of a component

Components are taken in the space of regular solutions along the
one-charge path. A compact component through the initial slice admits
a full lift. Conversely a continuous lift has compact open range in
that space. Thus noncompactness is exact, even if other roots on the
same path are singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Component

open Electrostatics Set Topology Graph Transport

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def base (h : Nondegenerate p q x) (i : Fin n) : solutions p (move q i) :=
  ⟨(0,x),by change Nondegenerate p (move q i 0) x; rwa [start]⟩

def arc (h : Nondegenerate p q x) (i : Fin n) : Set (unitInterval × Space) :=
  Subtype.val '' connectedComponent (base h i)

theorem initial (h : Nondegenerate p q x) (i : Fin n) : (0,x) ∈ arc h i :=
  ⟨base h i,mem_connectedComponent,rfl⟩

theorem member (h : Nondegenerate p q x) (i : Fin n) :
    arc h i ⊆ solutions p (move q i) :=
  fun _ hz => by obtain ⟨z,_,rfl⟩ := hz; exact z.property

theorem path (h : Nondegenerate p q x) (i : Fin n) (compact : IsCompact (arc h i)) :
    Carries p q i x := by
  have localMap := chart (p := p) (continuous q i)
  have zero : time (base h i) = 0 := rfl
  obtain ⟨g,cg,init,lift⟩ := Interval.section_of_compact localMap zero
    (Subtype.isCompact_iff.mpr compact)
  refine ⟨fun t => (g t).val.2,(continuous_subtype_val.comp cg).snd,?_,?_⟩
  · exact congrArg (fun z => z.val.2) init
  intro t
  have ok : Nondegenerate p (move q i (time (g t))) (g t).val.2 := (g t).property
  rwa [lift] at ok

theorem compact (h : Nondegenerate p q x) (i : Fin n) (ok : Carries p q i x) :
    IsCompact (arc h i) := by
  obtain ⟨g,cg,init,reg⟩ := ok
  let φ : unitInterval → solutions p (move q i) := fun t => ⟨(t,g t),reg t⟩
  have cφ : Continuous φ := (continuous_id.prodMk cg).subtype_mk _
  have cp : IsCompact (range φ) := isCompact_range cφ
  have op : IsOpenEmbedding φ :=
    (chart (p := p) (continuous q i)).isOpenEmbedding_of_comp
      (show IsOpenEmbedding (time ∘ φ) from IsOpenEmbedding.id) cφ
  have both : IsClopen (range φ) := ⟨cp.isClosed,op.isOpen_range⟩
  have mem : base h i ∈ range φ := ⟨0,Subtype.ext (Prod.ext rfl init)⟩
  exact Subtype.isCompact_iff.mp
    (cp.of_isClosed_subset isClosed_connectedComponent (both.connectedComponent_subset mem))

theorem obstruction (h : Nondegenerate p q x) (i : Fin n) :
    ¬ Carries p q i x ↔ ¬ IsCompact (arc h i) :=
  not_congr ⟨compact h i,path h i⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Component
