import Max.Hypotheses.PolyMax.Annulus.WeakCore.Features
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Scale
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Compression

/-! # Absorbing charges outside the retained set -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset ComplexDegree ComplexDegree.Linearization
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {z : Lift.Point n} {K S : Finset (Fin n)} {o : Fin n} {t : Fin n → ℝ} {M : ℝ}

private theorem rewrite_jet (root : Lift.system p a z = 0) (o : Fin n) (c : Fin n → ℂ)
    (k : Entry) : jet p (fun i => c i * ratio o i z ^ 5) z k =
      invDist z o ^ 5 * ∑ i, c i * cleared (pos z - embed (p i)) k := by
  rw [jet,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := (Linearization.root_iff.mp root).1 i
  have hit : ratio o i z * invDist z i = invDist z o :=
    div_mul_cancel₀ _ (Lift.active root i)
  rw [row,factor h]
  rw [← hit,mul_pow]
  ring

/-- Only the discarded sites need a lower bound on their distance ratio. -/
theorem absorb (span : Spans p K) (sub : K ⊆ S)
    (root : Simple (Lift.system p a) z)
    (cap : ∀ i, ‖ratio o i z‖ ≤ M) (pt : ∀ i, 0 < t i)
    (away : ∀ i, i ∉ S → t i ≤ ‖ratio o i z‖) :
    ∃ d : Fin n → ℂ, Simple (Lift.system (p ∘ labels S) (d ∘ labels S)) (project S z) ∧
      ∀ i ∈ S, ‖d i - a i‖ ≤ M^5 * (3^13 * ∑ j ∈ Sᶜ, ‖a j‖ / t j ^ 5) := by
  let R (i) := ratio o i z ^ 5
  have nz (i) : R i ≠ 0 := pow_ne_zero _ (div_ne_zero (Lift.active root.root o)
    (Lift.active root.root i))
  let c (i) := a i / R i
  let tail (i) := if i ∈ S then (0:ℂ) else c i
  obtain ⟨e,supp,same,cost⟩ := span tail
  let f (i) := c i - tail i + e i
  let d (i) := f i * R i
  have off (j) (hj : j ∉ S) : d j = 0 := by
    simp [d,f,tail,hj,supp j (mt (@sub j) hj)]
  refine ⟨d,?_,?_⟩
  · apply Linearization.transfer root
    · exact fun i => (Linearization.root_iff.mp root.root).1 (labels S i)
    rw [jet_project S off]
    have base : (fun i => c i * ratio o i z ^ 5) = a :=
      funext fun i => div_mul_cancel₀ (a i) (nz i)
    funext k
    change jet p (fun i => f i * ratio o i z ^ 5) z k = _
    rw [rewrite_jet root.root,← base,rewrite_jet root.root]
    simp only [f,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,same,sub_add_cancel]
  intro i hi
  have small : ∑ j, ‖tail j‖ ≤ ∑ j ∈ Sᶜ, ‖a j‖ / t j ^ 5 := by
    rw [← sum_subset (subset_univ Sᶜ) (fun j _ hj => by
      simp [tail,show j ∈ S by simpa using hj])]
    refine sum_le_sum fun j hj => ?_
    have out := mem_compl.mp hj
    simp only [tail,if_neg out,c,R,norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (pt j) _)
      (pow_le_pow_left₀ (pt j).le (away j out) _)
  have delta : d i - a i = R i * e i := by
    simp only [d,f,tail,if_pos hi,sub_zero,add_mul,c,div_mul_cancel₀ _ (nz i)]
    ring
  rw [delta,norm_mul]
  have size : ‖R i‖ ≤ M^5 := by
    unfold R
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (cap i) _
  exact mul_le_mul size ((single_le_sum (fun j _ => norm_nonneg (e j)) (mem_univ i)).trans
    (cost.trans (mul_le_mul_of_nonneg_left small (by norm_num)))) (norm_nonneg _)
    ((norm_nonneg _).trans size)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
