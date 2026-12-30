import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLimit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount

/-! # Regularize on the surviving sites before matching

Every nearby vector lives on the same support. Padding that vector
by zeros recovers exactly the shortened field on the original
index set and hence preserves its spatial derivative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSupport

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteIndex
open JointBatchLimit Filter Topology Set
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m t : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {x : Space} {e : Fin t ↪ Fin n} {v : Fin t → ℝ}

def pad (e : Fin t ↪ Fin n) (v : Fin t → ℝ) :=
  Function.extend e v (0 : Fin n → ℝ)

theorem inside (e : Fin t ↪ Fin n) (v : Fin t → ℝ) (i : Fin t) : pad e v (e i) = v i :=
  e.injective.extend_apply _ _ _

theorem outside (h : j ∉ range e) (v : Fin t → ℝ) : pad e v j = 0 :=
  Function.extend_apply' _ _ j h

theorem continuous (e : Fin t ↪ Fin n) : Continuous (pad e) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ range e
  · obtain ⟨a,rfl⟩ := hi
    simp only [inside]
    exact continuous_apply _
  simp only [outside hi]
  exact continuous_const

theorem recover (h : ∀ i ∉ range e, Q i = 0) : pad e (Q ∘ e) = Q := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨a,rfl⟩ := hi
    exact inside e _ a
  rw [outside hi,h i hi]

theorem same (p : Fin n → Space) (e : Fin t ↪ Fin n) (v : Fin t → ℝ) :
    field p (pad e v) = field (p ∘ e) v := by
  funext x
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    simp only [weight,outside hi,zero_div,zero_smul]
  intro i
  simp only [weight,inside,Function.comp_apply]

theorem regular (h : Regular (p ∘ e) v) : Regular p (pad e v) := by
  intro x hx
  have eq := hx.2
  rw [same] at eq
  refine ⟨hx,?_⟩
  rw [same]
  exact (h x ⟨fun _ => hx.1 _,eq⟩).2

theorem remove (h : Nondegenerate p (pad e v) x) : Nondegenerate (p ∘ e) v x := by
  refine ⟨⟨fun _ => h.1.1 _,?_⟩,?_⟩
  · rw [← same,h.1.2]
  rw [← same]
  exact h.2

theorem perturb [NeZero n] (r : Ready p q) (large : 4 ≤ t) (small : t < n)
    (h : ∀ i ∉ range e, Q i = 0) (j : Fin n) (m : ℕ) (T : Finset Space) :
    ∃ v : Fin t → ℝ, Regular (p ∘ e) v ∧ (∃ l, (pad e v-q) l ≠ 0) ∧
      hits p q Q j m T ⊆ hits p q (pad e v) j m T := by
  have gp : GeneralPosition (p ∘ e) := fun f => r.span (f.trans e)
  have dense := MeasureTheory.Measure.dense_of_ae (ae_regular_weights_of_span (gp.span large))
  have often := mem_closure_iff_frequently.mp (dense (Q ∘ e))
  have near : Tendsto (pad e) (𝓝 (Q ∘ e)) (𝓝 Q) := by
    have ct := (continuous e).tendsto (Q ∘ e)
    rwa [recover h] at ct
  obtain ⟨v,reg,keep⟩ := (often.and_eventually (near.eventually (stable p q Q j m T))).exists
  refine ⟨v,reg,?_,keep⟩
  have miss : ∃ l, l ∉ range e := by
    by_contra! no
    have le := Fintype.card_le_of_surjective e no
    simp only [Fintype.card_fin] at le
    omega
  obtain ⟨l,hl⟩ := miss
  exact ⟨l,by rw [Pi.sub_apply,outside hl,zero_sub]; exact neg_ne_zero.mpr (r.prepared.active l)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSupport
