import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric
import Max.Hypotheses.PolyMax.SignSpread.ExitMany

/-! # Regular continuation along the actual common transfer

The trajectory is the regular component through an original root,
before any singular points are added. Its entire closure is in the
compact physical spine. In particular no trajectory can escape at
infinity, or approach a pole before the terminal time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRoute

open Electrostatics Set SignSpread Graph
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteHull JointWeakDeleteChord JointWeakDeleteClock

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x : Space}

def w (q Q : Fin n → ℝ) (t : unitInterval) := load q Q t

theorem cont (q Q : Fin n → ℝ) : Continuous (w q Q) := by unfold w load; fun_prop

theorem start (q Q : Fin n → ℝ) : w q Q 0 = q := by simp [w,load]

theorem last (q Q : Fin n → ℝ) : w q Q 1 = Q := by simp [w,load]

def base (h : Nondegenerate p q x) (Q : Fin n → ℝ) : solutions p (w q Q) :=
  ⟨(0,x),by change Nondegenerate p (w q Q 0) x; rwa [start]⟩

def arc (h : Nondegenerate p q x) (Q : Fin n → ℝ) : Set (unitInterval × Space) :=
  Subtype.val '' connectedComponent (base h Q)

theorem initial (h : Nondegenerate p q x) (Q : Fin n → ℝ) : (0,x) ∈ arc h Q :=
  ⟨base h Q,mem_connectedComponent,rfl⟩

theorem regular {h : Nondegenerate p q x} {z : unitInterval × Space} (hz : z ∈ arc h Q) :
    Nondegenerate p (w q Q z.1) z.2 := by
  obtain ⟨a,_,rfl⟩ := hz
  exact a.property

theorem inside (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    {h : Nondegenerate p q x} {z : unitInterval × Space} (hz : z ∈ arc h (merge q i j)) :
    ((z.1:ℝ),z.2) ∈ spine p q (merge q i j) x := by
  have step (a : unitInterval × Space) (ha : a ∈ arc h (merge q i j)) :
      JointWeakDeleteTrace.travel (field p q a.2) (field p (merge q i j) a.2) a.1 = 0 :=
    (field_load ..).symm.trans (regular ha).1.2
  refine ⟨z.2,JointWeakDeleteHull.mem.mpr ?_,Prod.ext ?_ rfl⟩
  · intro u pos
    let X := Prod.snd '' arc h (merge q i j)
    have cc : IsPreconnected X :=
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).image _
        continuous_snd.continuousOn
    have sub : X ⊆ sweep p q (merge q i j) u := by
      rintro _ ⟨a,ha,rfl⟩
      have off := (regular ha).1.1
      refine ⟨off,sub_neg.mpr ?_⟩
      rw [← JointWeakDeleteTrace.equality a.1.property (step a ha)]
      exact lt_mul_of_one_lt_left (norm_pos_iff.mpr (live hp ne hi off))
        (lt_add_of_pos_right 1 pos)
    exact subset_closure ((cc.subset_connectedComponentIn
      (show x ∈ X from ⟨_,initial h _,rfl⟩) sub) ⟨_,hz,rfl⟩)
  · have off := (regular hz).1.1
    exact (if_pos off).trans
      (JointWeakDeleteTrace.unique z.1.property (step z hz) (live hp ne hi off))

theorem limit (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (dir : Directed q i j) {h : Nondegenerate p q x}
    {z : unitInterval × Space} (hz : z ∈ closure (arc h (merge q i j))) :
    ((z.1:ℝ),z.2) ∈ spine p q (merge q i j) x := by
  have closed := (JointWeakDeleteSpine.compact hp active mass dir x).isClosed.preimage
    (show Continuous (fun y : unitInterval × Space => ((y.1:ℝ),y.2)) by fun_prop)
  exact closure_minimal (fun _ a => inside hp dir.ne (active i) a) closed hz

theorem compact (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (dir : Directed q i j) (h : Nondegenerate p q x) :
    IsCompact (closure (arc h (merge q i j))) := by
  apply (isCompact_univ.prod (finite_bound p mass (net q i j) x)).of_isClosed_subset
    isClosed_closure
  intro z hz
  obtain ⟨y,hy,eq⟩ := limit hp active mass dir hz
  exact ⟨mem_univ _,(show y = z.2 from congrArg Prod.snd eq) ▸ hy⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRoute
