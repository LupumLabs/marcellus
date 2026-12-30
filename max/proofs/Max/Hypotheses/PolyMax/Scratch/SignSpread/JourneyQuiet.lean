import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyNetwork

/-! # One common test throughout all the moving lifts

A compact connected set is chosen before splitting. Both the
all-label tube test and all requested spatial derivatives hold
on the same open neighborhood. Perturbed paths are followed on
their own time intervals, including their moving terminal times.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyQuiet

open Electrostatics Challenge Set Filter Topology StableTable StableTip JourneyNetwork CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open CancelWindow CancelRegion CancelNetwork CancelTable

variable {n D B : ℕ} {τ : ℝ} {A : P n} {R E : Type*} [Finite R] [Finite E]
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {K : Set Space}

def Protected [NeZero n] (τ : ℝ) (B D : ℕ) (A : P n) (x : R → Space) (i : E → Fin n)
    (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ Covers U A x y ∧ Contains U A x i y L ∧
    ∀ z ∈ U, z ∈ region τ B A ∧ Quiet D i A z

theorem neighborhood [NeZero n] (compact : IsCompact K) (con : IsPreconnected K)
    (mem : Covers K A x y) (inc : Contains K A x i y L)
    (pass : ∀ z ∈ K, z ∈ region τ B A ∧ Quiet D i A z) (h : Table A x i y L) :
    ∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y),
      Table a.1 a.2.1 i a.2.2 L → Protected τ B D a.1 a.2.1 i a.2.2 L := by
  have op : IsOpen {w : P n × Space | w.2 ∈ region τ B w.1 ∧ Quiet D i w.1 w.2} :=
    ((Conditioned.isOpen_smallField n τ).inter (CancelScore.opened B n)).inter (opened D i)
  obtain ⟨V,W,v,w,va,kw,sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := A)) compact op
      (by rintro ⟨C,z⟩ ⟨rfl : C = A,hz⟩; exact pass z hz)
  obtain ⟨s,t,u,hu,far⟩ := mem
  let U := connectedComponentIn W u
  have ku : K ⊆ U := con.subset_connectedComponentIn hu kw
  have opU : IsOpen U := w.connectedComponentIn
  have cov : Covers U A x y :=
    ⟨fun r => ku (s r),fun e => ku (t e),u,ku hu,far⟩
  have all : Contains U A x i y L := fun r e a => (inc r e a).trans ku
  filter_upwards [open_test opU cov,JourneyNetwork.stable h opU all,
    continuousAt_fst.preimage_mem_nhds (v.mem_nhds (va rfl))] with a ca inside first table
  refine ⟨U,opU,isPreconnected_connectedComponentIn,ca,inside table,fun z hz => ?_⟩
  exact sub (show (a.1,z) ∈ V ×ˢ W from ⟨first,connectedComponentIn_subset _ _ hz⟩)

theorem eventually_protected (h : Table A x i y L) (spare : ∀ e, i e ≠ j)
    (pos : 0 < τ) (B D : ℕ) :
    ∀ᶠ s in atTop,
      ∀ᶠ a : P (n+1) × (R → Space) × (E → Tip) in 𝓝 (add A j s,x,y),
        Table a.1 a.2.1 (up i) a.2.2 L → Protected τ B D a.1 a.2.1 (up i) a.2.2 L := by
  obtain ⟨U,c,con,off,inc,cov⟩ := JourneyNetwork.network h j
  obtain ⟨w,hw,_⟩ := (cov 0).2.2
  filter_upwards [CancelRegion.shared A j B pos c con ⟨w,hw⟩ off,
    CancelWindow.uniform D spare c off] with s hs tests
  obtain ⟨_,_,_,sub,reg⟩ := hs
  exact neighborhood c con (cov s) (JourneyNetwork.lift spare inc s)
    (fun z hz => ⟨reg.self_of_nhds (sub hz),tests z hz⟩)
    (CancelTable.lift h fun e => .inl (spare e))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyQuiet
