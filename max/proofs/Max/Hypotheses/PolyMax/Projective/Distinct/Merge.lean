import Max.Hypotheses.PolyMax.Projective.Distinct.Orbit
import Max.Hypotheses.PolyMax.Projective.Distinct.Pattern

/-! # Identifying ordered slots adds their exponents -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}
  {k : ℕ} {e : Fin b → Fin k} {z : Fin k → ℂ}

/-- The exponent on each fiber of a slot identification. -/
def merge (e : Fin b → Fin k) (r : Fin b → ℝ) (j : Fin k) :=
  ∑ i with e i = j, r i

theorem merge_nonneg (pos : ∀ i, 0 ≤ r i) (e : Fin b → Fin k) (j : Fin k) :
    0 ≤ merge e r j :=
  sum_nonneg fun _ _ => pos _

@[simp] theorem merge_id (r : Fin b → ℝ) : merge id r = r := by
  funext i
  simp [merge,sum_filter]

theorem weights_comp (hn : NoPole d z) (c : Fin n → ℝ) (r : Fin b → ℝ)
    (e : Fin b → Fin k) :
    weights d c r (z ∘ e) = weights d c (merge e r) z := by
  funext j
  rw [weights,weights,← Finset.prod_fiberwise univ e]
  refine congrArg _ (prod_congr rfl fun h _ => ?_)
  rw [factor_eq,merge,← sum_neg_distrib,
    Real.rpow_sum_of_pos (norm_pos_iff.mpr (hn h j))]
  refine prod_congr rfl fun i hi => ?_
  rw [Function.comp_apply,(mem_filter.mp hi).2,factor_eq]

theorem noPole_comp (sur : Function.Surjective e) :
    NoPole d (z ∘ e) ↔ NoPole d z := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := sur i
    exact h j
  exact fun h i => h (e i)

theorem system_comp (sur : Function.Surjective e) (hn : NoPole d z) :
    system d c r (z ∘ e) = 0 ↔ system d c (merge e r) z = 0 := by
  have eq : system d c r (z ∘ e) = system d c (merge e r) z ∘ e := by
    funext i
    rw [system,weights_comp hn]
    rfl
  rw [eq]
  exact sur.injective_comp_right.eq_iff (a := system d c (merge e r) z)
    (b := (0 : Fin k → ℂ))

theorem Fiber.comp_iff {V : Finset (Fin k → ℂ)}
    (h : Fiber d c r S) (g : Fiber d c (merge e r) V) (sur : Function.Surjective e) :
    z ∘ e ∈ S ↔ z ∈ V := by
  rw [h.mem,g.mem,noPole_comp sur]
  exact and_congr_right fun hn => system_comp sur hn

theorem Fiber.chosen_comp_iff {V : Finset (Fin k → ℂ)}
    (h : Fiber d c r S) (g : Fiber d c (merge e r) V) (sur : Function.Surjective e)
    (σ : Finset (Fin n) → ℝ) :
    z ∈ chosen d c (merge e r) σ V ↔ z ∘ e ∈ chosen d c r σ S := by
  rw [mem_chosen,mem_chosen,h.comp_iff g sur]
  refine and_congr_right fun hz => ?_
  rw [weights_comp ((g.mem z).mp hz).1]
  constructor
  · exact fun p i => p (e i)
  intro p i
  obtain ⟨j,rfl⟩ := sur i
  exact p j

/-- Generic regularity for a list and all its compressions at once. -/
def RegularMerges (d c : Fin n → ℝ) (r : Fin b → ℝ) : Prop :=
  ∀ (k : ℕ) (e : Fin b → Fin k), Function.Surjective e → ∃ V, Fiber d c (merge e r) V

theorem RegularMerges.fiber (h : RegularMerges d c r) : ∃ S, Fiber d c r S := by
  simpa only [merge_id] using h b id Function.surjective_id

theorem ae_regularMerges [NeZero n] (hd : Function.Injective d) (zero : d 0 = 0)
    (pos : ∀ i, 0 ≤ r i) : ∀ᵐ c : Fin n → ℝ, RegularMerges d c r :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun e =>
    (ae_fiber hd zero (merge_nonneg pos e)).mono fun _ h _ => h

/-- After folding, collisions are counted by the same partitions as equal letters. -/
theorem Calibrated.distinct {d c : Fin (n+1) → ℝ} {σ : Finset (Fin (n+1)) → ℝ}
    (cal : Calibrated d c σ) (pos : ∀ i, 0 ≤ r i) (all : RegularMerges d c r)
    (h : Fiber d c r S) :
    ((chosen d c r σ S).filter Function.Injective).card = (budget c).descFactorial b := by
  rw [← Pattern.alphabet]
  refine Pattern.distinct_card (chosen d c r σ S) (univ : Finset (Fin b → Fin (budget c))) fun {k} e sur => ?_
  obtain ⟨V,g⟩ := all k e sur
  rw [Pattern.pull_card sur (fun z => h.chosen_comp_iff (z := z) g sur σ),
    cal.card (merge_nonneg pos e) g,
    Pattern.pull_card sur (S := univ) (T := (univ : Finset (Fin k → Fin (budget c)))) (by simp)]
  simp

end
end Max.Hypotheses.PolyMax.Projective
