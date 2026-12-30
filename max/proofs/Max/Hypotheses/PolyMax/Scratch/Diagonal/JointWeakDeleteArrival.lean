import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFirst
import Max.Hypotheses.PolyMax.Challenge.Folds.Fiber

/-! # Every first loss has a unique physical limit

At an interior first time no regular point remains in the limiting
fiber of that component. Simplicity then identifies the unique
singular observation. At time one only the removed pole is possible.
This uses simultaneous genericity for the actual transfer lines.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteArrival

open Electrostatics Set Challenge Folds
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteFirst
open JointWeakDeleteGeneric JointWeakDeleteDirection

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y z : Space}
  {h : Nondegenerate p q x} {t s : unitInterval}

def Event (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval) (y : Space) :=
  t ∈ Ioo (0:unitInterval) 1 ∧ Equilibrium p (w q (merge q i j) t) y ∧
    ¬ Nondegenerate p (w q (merge q i j) t) y

theorem critical (e : Event p q i j t y) :
    ∃ v, Critical (path p q i j (t*q i)) y v := by
  rw [JointWeakDeleteDirection.segment]
  exact Folds.not_regular e.2.1 e.2.2

theorem single (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (e' : Event p q i j t z) : y = z := by
  obtain ⟨v,hv⟩ := critical e
  obtain ⟨u,hu⟩ := critical e'
  exact (r.smooth i j d t ⟨t.2.1,e.1.2⟩).unique y v z u hv hu

theorem time (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (e' : Event p q i j s y) : t = s := by
  have eq {a : unitInterval} (f : Event p q i j a y) :
      JointWeakDeleteTrace.time (field p q y) (field p (merge q i j) y) = a :=
    JointWeakDeleteTrace.unique a.property
      ((JointWeakDeleteSpine.field_load ..).symm.trans f.2.1.2)
      (live r.prepared.inj d.ne (r.prepared.active i) f.2.1.1)
  exact Subtype.ext ((eq e).symm.trans (eq e'))

theorem place (r : Ready p q) (d : Directed q i j) (f : First h (merge q i j) t y) :
    Event p q i j t y ∨ t = 1 ∧ y = p i := by
  have top := JointWeakDeleteRoute.limit r.prepared.inj r.prepared.active r.net d f.1
  rcases (JointWeakDeleteSpine.subset r.prepared.inj r.prepared.active d x top).2 with
    reg | ⟨endpt,k,at_pole,zero⟩
  · have neq : t ≠ 1 := by
      intro one
      apply not_reg f
      change Equilibrium p (w q (merge q i j) t) y at reg
      rw [one,last] at reg ⊢
      exact (r.endpoint i j).1 y reg
    exact .inl ⟨⟨pos f,lt_of_le_of_ne (unitInterval.le_one t) neq⟩,reg,not_reg f⟩
  · have same : k = i := by
      by_contra ki
      by_cases kj : k = j
      · subst k
        exact r.active i j ((at_target q d.ne).symm.trans zero)
      exact r.prepared.active k ((unchanged q ki kj).symm.trans zero)
    exact .inr ⟨Subtype.ext endpt,at_pole.trans (congrArg p same)⟩

theorem equal (r : Ready p q) (d : Directed q i j)
    (f : First h (merge q i j) t y) (g : First h (merge q i j) t z) : y = z := by
  rcases place r d f with e|⟨one,eq⟩ <;> rcases place r d g with e'|⟨one',eq'⟩
  · exact single r d e e'
  · exact (e.1.2.ne one').elim
  · exact (e'.1.2.ne one).elim
  · exact eq.trans eq'.symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteArrival
