import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableReached
import Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericDense

/-! # Transporting a whole incidence relation before imposing genericity

Start labels and event labels are different finite types. Any relation
between them is allowed. The regular continuation is chosen just once
per start, the moving fold just once per event. Every original
incidence survives on one neighborhood of the full array. Extra
starts or incidences elsewhere are not excluded.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTable

open Electrostatics Challenge StableTip StableReached Set Filter Topology

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {R E : Type*} [Finite R] [Finite E]
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}

/-- A finite selection. Every listed start is regular even if its row is empty. -/
structure Table (A : P n) (x : R → Space) (i : E → Fin n) (y : E → Tip)
    (L : R → E → Prop) : Prop where
  regular : ∀ r, Nondegenerate A.1 A.2 (x r)
  events : ∀ e, StableTip.Good (i e) A (y e)
  links : ∀ r e, L r e → EndMap.Ends A.1 A.2 (i e) (x r) (y e).1 (y e).2.1

theorem transport (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) :
    ∃ f : P n → R → Space, ∃ g : P n → E → Tip, f A = x ∧ g A = y ∧
      ContinuousAt f A ∧ ContinuousAt g A ∧ ∀ᶠ B in 𝓝 A, Table B (f B) i (g B) L := by
  choose f fx fc reg using fun r => regular_branch (h.regular r)
  choose g gy gc hit using fun e => persist (h.events e)
  have links (r : R) (e : E) :
      ∀ᶠ B in 𝓝 A, L r e → Reached (i e) B (f r B) (g e B) := by
    by_cases a : L r e
    · exact (along (fx r) (fc r) (reg r) (hit e (x r) (h.links r e a))).mono
        fun _ p _ => p
    exact Eventually.of_forall fun _ a' => (a a').elim
  refine ⟨fun B r => f r B,fun B e => g e B,funext fx,funext gy,
    continuousAt_pi.mpr fc,continuousAt_pi.mpr gc,?_⟩
  filter_upwards [eventually_all.mpr reg,
    eventually_all.mpr (fun r => eventually_all.mpr (links r))] with B hb all
  refine ⟨hb,?_,fun r e a => (all r e a).1⟩
  intro e
  obtain ⟨r,hr⟩ := used e
  exact (all r e hr).2

theorem dense (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 4 ≤ n)
    {test : P n → (R → Space) → (E → Tip) → Prop}
    (stable : ∀ᶠ b : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), test b.1 b.2.1 b.2.2) :
    ∃ᶠ B in 𝓝 A, Prepared.Data B.1 B.2 ∧ GeneralPosition B.1 ∧
      Chamber.AllGood (Height.parameters B.1 B.2) ∧
      ∃ u v, Table B u i v L ∧ test B u v := by
  obtain ⟨f,g,hf,hg,cf,cg,carry⟩ := transport h used
  have c : Tendsto (fun B => (B,f B,g B)) (𝓝 A) (𝓝 (A,x,y)) := by
    rw [← hf,← hg]
    exact continuousAt_id.prodMk_nhds (cf.prodMk_nhds cg)
  exact ((GenericDense.full hn A).and_eventually (carry.and (c.eventually stable))).mono
    fun _ t => ⟨t.1.1,t.1.2.1,t.1.2.2,_,_,t.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTable
