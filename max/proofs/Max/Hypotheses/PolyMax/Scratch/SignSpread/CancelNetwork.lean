import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelRegion
import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTable

/-! # The same region for every start and every tip of a finite table

One additional point of the network is far enough from all the tips
to lie outside each of their potential isolating spheres. Its distance
is a strict inequality so the property also holds at nearby tips.
No second event in a column is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelNetwork

open Electrostatics Challenge Record Set Filter Topology CancelRegion CancelSplit StableTable

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTip

variable {n B : ℕ} {A : P n} {R E : Type*} [Finite R] [Finite E]
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {τ : ℝ}

def Covers [NeZero n] (U : Set Space) (A : P n) (x : R → Space) (y : E → Tip) : Prop :=
  (∀ r, x r ∈ U) ∧ (∀ e, (y e).2.1 ∈ U) ∧
    ∃ w ∈ U, ∀ e, dist (y e).2.1 (A.1 0) / 8 < dist (y e).2.1 w

theorem open_test [NeZero n] {U : Set Space} (op : IsOpen U) (h : Covers U A x y) :
    ∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), Covers U a.1 a.2.1 a.2.2 := by
  obtain ⟨left,right,w,hw,far⟩ := h
  have c (r : R) : Continuous (fun a : P n × (R → Space) × (E → Tip) => a.2.1 r) :=
    by fun_prop
  have d (e : E) : Continuous (fun a : P n × (R → Space) × (E → Tip) =>
      (a.2.2 e).2.1) := by fun_prop
  have f : ∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y),
      ∀ e, dist (a.2.2 e).2.1 (a.1.1 0) / 8 < dist (a.2.2 e).2.1 w := by
    refine eventually_all.mpr fun e => ?_
    have v : Continuous (fun a : P n × (R → Space) × (E → Tip) => a.1.1 0) := by fun_prop
    exact (((d e).dist v).div_const 8).continuousAt.eventually_lt
      ((d e).dist continuous_const).continuousAt (far e)
  exact (eventually_all.mpr fun r => (c r).continuousAt.eventually (op.eventually_mem
    (left r))).and ((eventually_all.mpr fun e => (d e).continuousAt.eventually
      (op.eventually_mem (right e))).and (f.mono fun _ k => ⟨w,hw,k⟩))

theorem network (h : Table A x i y L) (j : Fin n) (B : ℕ) (pos : 0 < τ) :
    ∀ᶠ s in atTop, ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧
      Covers U (add A j s) x y ∧ ∀ᶠ C in 𝓝 (add A j s), U ⊆ region τ B C := by
  classical
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite E
  obtain ⟨w,away,gap⟩ := far A.1 j (fun e => (y e).2.1)
  let v : Option (R ⊕ E) → Space := fun a => a.elim w (Sum.elim x fun e => (y e).2.1)
  have off : ∀ k l, v k ≠ A.1 l := by
    rintro (_| (r|e))
    · exact away
    · exact (h.regular r).1.1
    · exact CancelTable.off h e
  obtain ⟨K,compact,con,sub,out⟩ := compact_network off
  have m (k) := sub (mem_range_self k)
  filter_upwards [shared A j B pos compact con ⟨w,m none⟩ out] with s hs
  obtain ⟨U,op,c,ku,test⟩ := hs
  refine ⟨U,op,c,⟨fun r => ku (m (some (.inl r))),fun e => ku (m (some (.inr e))),
    w,ku (m none),?_⟩,test⟩
  simpa only [add,duplicate,Fin.cons_zero] using gap

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelNetwork
