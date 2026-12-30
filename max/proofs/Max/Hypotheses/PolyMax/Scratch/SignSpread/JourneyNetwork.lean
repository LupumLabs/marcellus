import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRange
import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelWindow

/-! # One pole-free compact set containing a whole table of paths

Each path is added to the same compact connector at its starting point.
The auxiliary distant point is retained for the cost of isolated folds.
The equality of sets along each original path is exact before separation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyNetwork

open Electrostatics Challenge Set Filter Topology StableTable StableTip JourneyRange CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open CancelNetwork CancelTable Record

variable {n : ℕ} {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {U : Set Space}

def Contains (U : Set Space) (A : P n) (x : R → Space) (i : E → Fin n)
    (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∀ r e, L r e → route A (i e) (x r) (y e) ⊆ U

theorem lift (spare : ∀ e, i e ≠ j) (h : Contains U A x i y L) (s : ℝ) :
    Contains U (add A j s) x (up i) y L := by
  intro r e a
  rw [route,JourneyPath.track,up,CancelSplit.graph (.inl (spare e))]
  exact h r e a

variable [Finite R] [Finite E]

theorem stable (h : Table A x i y L) (op : IsOpen U) (mem : Contains U A x i y L) :
    ∀ᶠ w : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y),
      Table w.1 w.2.1 i w.2.2 L → Contains U w.1 w.2.1 i w.2.2 L := by
  have moving (r e) : ∀ᶠ w : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y),
      Table w.1 w.2.1 i w.2.2 L → L r e →
        route w.1 (i e) (w.2.1 r) (w.2.2 e) ⊆ U := by
    by_cases a : L r e
    · have c : Continuous (fun w : P n × (R → Space) × (E → Tip) =>
          ((w.1,w.2.1 r),w.2.2 e)) := by fun_prop
      have ok := robust (h.events e) (h.links r e a) op (mem r e a)
      exact ((c.tendsto (A,x,y)).eventually ok).mono fun _ f table _ =>
        f (table.links r e a)
    exact Eventually.of_forall fun _ _ b => (a b).elim
  filter_upwards [eventually_all.mpr fun r => eventually_all.mpr (moving r)]
    with w hw table r e a
  exact hw r e table a

theorem network (h : Table A x i y L) (j : Fin n) :
    ∃ K : Set Space, IsCompact K ∧ IsPreconnected K ∧ (∀ u ∈ K, ∀ l, u ≠ A.1 l) ∧
      Contains K A x i y L ∧ ∀ s, Covers K (add A j s) x y := by
  classical
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite E
  obtain ⟨w,away,dist⟩ := CancelRegion.far A.1 j (fun e => (y e).2.1)
  let v : Option (R ⊕ E) → Space := fun a => a.elim w (Sum.elim x fun e => (y e).2.1)
  have off : ∀ k l, v k ≠ A.1 l := by
    rintro (_| (r|e))
    · exact away
    · exact (h.regular r).1.1
    · exact CancelTable.off h e
  obtain ⟨D,c,con,sub,out⟩ := compact_network off
  have m (k) := sub (mem_range_self k)
  let I := {a : R × E // L a.1 a.2}
  let p (a : I) := route A (i a.val.2) (x a.val.1) (y a.val.2)
  have spec (a : I) := JourneyRange.compact (h.events a.val.2)
    (h.links a.val.1 a.val.2 a.property)
  let S : Option I → Set Space := fun b => b.elim D (fun a => D ∪ p a)
  have all (b) : D ⊆ S b := by cases b; exact Subset.rfl; exact subset_union_left
  let K := ⋃ b, S b
  have dk : D ⊆ K := (all none).trans (subset_iUnion S none)
  refine ⟨K,isCompact_iUnion ?_,isPreconnected_iUnion
    ⟨w,mem_iInter.mpr fun b => all b (m none)⟩ ?_,?_,?_,?_⟩
  · rintro (_|a)
    · exact c
    exact c.union (spec a).1
  · rintro (_|a)
    · exact con
    exact con.union _ (m (some (.inl a.val.1))) (spec a).2.2.1 (spec a).2.1
  · intro u hu
    obtain ⟨_|a,ha⟩ := mem_iUnion.mp hu
    · exact out _ ha
    exact ha.elim (out _) ((spec a).2.2.2.2 u)
  · intro r e a
    exact subset_union_right.trans (subset_iUnion S (some ⟨(r,e),a⟩))
  intro s
  refine ⟨fun r => dk (m (some (.inl r))),fun e => dk (m (some (.inr e))),
    w,dk (m none),?_⟩
  simpa only [add,duplicate,Fin.cons_zero] using dist

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyNetwork
