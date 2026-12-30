import Max.Hypotheses.PolyMax.Annulus.Signs

/-! # A one-sign bound from a complete sign average

The box assumption only controls the total over all sign choices.
The punctures may depend on the line. No regularity is assumed there. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {G : Set (Fin n → ℂ)} {V : (Fin n → ℂ) → ℝ}
  {q a : Fin n → ℂ} {R B : ℝ}

/-- A multiplicative neighborhood, independent in each variable. -/
def Box (R : ℝ) (q a : Fin n → ℂ) : Prop :=
  ∀ i, ∃ z, Band R z ∧ a i = q i * z

theorem Box.self (q : Fin n → ℂ) (hR : 1 ≤ R) : Box R q q :=
  fun _ => ⟨1,Band.one hR,(mul_one _).symm⟩

theorem Box.slice_mem (h : Box R q a) {i : Fin n} (fixed : a i = q i) {z : ℂ}
    (hz : Band R z) : Box R q (slice a i z) := by
  intro j
  by_cases e : j = i
  · subst j; exact ⟨z,hz,by simp [slice,fixed]⟩
  simpa only [slice,Function.update_of_ne e] using h j

/-- Only the good locus must carry analytic supports. -/
structure Trace (G : Set (Fin n → ℂ)) (V : (Fin n → ℂ) → ℝ) : Prop where
  nonneg : ∀ a ∈ G, 0 ≤ V a
  flip : ∀ a ∈ G, ∀ s, Path.flip s a ∈ G
  punctures : ∀ a ∈ G, ∀ i, {z | slice a i z ∉ G}.Finite
  support : ∀ a i z, slice a i z ∈ G → SupportedAt (fun w => V (slice a i w)) z

namespace Trace

open Tensor

variable (h : Trace G V)

include h

private theorem partial_nonneg (t : Finset (Fin n)) (ha : a ∈ G) : 0 ≤ total V t a :=
  Finset.sum_nonneg fun _ _ => h.nonneg _ (h.flip _ ha _)

private theorem partial_support (t : Finset (Fin n)) (i : Fin n) {z : ℂ}
    (hz : slice a i z ∈ G) : SupportedAt (fun w => total V t (slice a i w)) z := by
  unfold total
  apply SupportedAt.sum
  intro s _
  simp_rw [flip_slice]
  apply h.support
  rw [← flip_slice]
  exact h.flip _ hz _

private theorem restrict (hR : 1 ≤ R) (hB : 0 ≤ B)
    (avg : ∀ a ∈ G, Box R q a → (∑ s, V (Path.flip s a)) ≤ 2^n * B)
    (t : Finset (Fin n)) : ∀ a ∈ G, Box R q a → (∀ i ∈ t, a i = q i) →
      total V t a ≤ cost R ^ t.card * (2^n * B) := by
  induction t using Finset.induction_on with
  | empty =>
    intro a ha box _
    rw [Tensor.empty,Finset.card_empty,pow_zero,one_mul]
    exact avg _ ha box
  | @insert i t hi ih =>
    intro a ha box base
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    let u := fun z => total V (insert i t) (slice a i z)
    have step (z) (hz : Band R z) (reg : slice a i z ∈ G) :
        u z + u (-z) ≤ 2 * (cost R ^ t.card * (2^n * B)) := by
      rw [show u z + u (-z) = _ from Tensor.split V t i hi a z]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply ih _ reg (box.slice_mem (base _ (Finset.mem_insert_self ..)) hz)
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa only [slice,Function.update_of_ne ne] using base _ (Finset.mem_insert_of_mem hj)
    have pos := cost_nonneg hR
    have cmp : u 1 ≤ cost R * (cost R ^ t.card * (2^n * B)) := by
      refine pair hR (by positivity) (h.punctures a ha i) ?_
        (fun _ _ hz => h.partial_support _ _ (not_not.mp hz)) ?_
      · simpa only [mem_setOf_eq,slice_one,not_not]
      intro z hz avoid
      have reg : slice a i z ∈ G := not_not.mp avoid
      have add := step z hz reg
      have nonneg : 0 ≤ u (-z) := by
        apply h.partial_nonneg
        let s := fun j : Fin n => decide (j ≠ i)
        have e : slice a i (-z) = Path.flip s (slice a i z) := by
          funext j; by_cases ne : j = i
          · subst j; simp [slice,Path.flip,s]
          simp [slice,Path.flip,s,ne]
        rw [e]
        exact h.flip _ reg _
      exact ⟨(le_add_of_nonneg_right nonneg).trans add,add⟩
    simpa only [u,slice_one] using cmp

/-- The loss of selecting a signing is bounded independently of the dimension
when the available annulus ratio grows at least linearly. -/
theorem select (hq : q ∈ G) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (avg : ∀ a ∈ G, Box R q a → (∑ s, V (Path.flip s a)) ≤ 2^n * B) :
    V q ≤ cost R ^ n * B := by
  have le := h.restrict hR hB avg Finset.univ q hq (Box.self q hR) (fun _ _ => rfl)
  rw [full,Finset.card_univ,Fintype.card_fin,mul_left_comm] at le
  exact le_of_mul_le_mul_left le (by positivity : (0:ℝ) < 2^n)

/-- A box of radius n keeps the whole loss below exp(4). -/
theorem select_linear (hq : q ∈ G) (hn : 0 < n) (hB : 0 ≤ B)
    (avg : ∀ a ∈ G, Box n q a → (∑ s, V (Path.flip s a)) ≤ 2^n * B) :
    V q ≤ Real.exp 4 * B := by
  have hR : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (h.select hq hR hB avg).trans (mul_le_mul_of_nonneg_right ?_ hB)
  have le : cost n ≤ Real.exp (4/((n:ℝ)+1)) := by
    rw [cost,add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (cost_nonneg hR) le n).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Trace

end
end Max.Hypotheses.PolyMax.Annulus
