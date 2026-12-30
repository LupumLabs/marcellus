import Max.Hypotheses.PolyMax.Annulus.WeakCore.Sparse
import Max.Hypotheses.PolyMax.ComplexDegree.Linearization

/-! # A smaller simple lift with the same position and retained distances -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open ComplexDegree ComplexDegree.Linearization Finset
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Lift.Point n}

def labels (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem labels_mem (S : Finset (Fin n)) (i) : labels S i ∈ S :=
  (S.equivFin.symm i).property

theorem labels_hit {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    ∃ j, labels S j = i :=
  ⟨S.equivFin ⟨i,hi⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)⟩

def project (S : Finset (Fin n)) (z : Lift.Point n) : Lift.Point S.card :=
  pack (pos z) (invDist z ∘ labels S)

theorem radii_project (S : Finset (Fin n)) (z : Lift.Point n) :
    Lift.radii (project S z) = Lift.radii z ∘ labels S := rfl

theorem jet_project (S : Finset (Fin n)) {b : Fin n → ℂ}
    (cover : ∀ i, i ∉ S → b i = 0) :
    jet (p ∘ labels S) (b ∘ labels S) (project S z) = jet p b z := by
  funext k
  let f (i) := b i * row p z i k
  calc
    _ = ∑ i ∈ S, f i := by
      rw [← S.sum_coe_sort]
      exact S.equivFin.symm.sum_comp (fun i => f i.val)
    _ = ∑ i, f i := sum_subset (subset_univ S) (fun i _ hi => by simp [f,cover i hi])
    _ = _ := rfl

/-- Compress a change of coefficients, with no condition on the reference
fiber. Extra columns can be kept to observe their distances. -/
theorem compress [Nonempty (Fin n)] (h : Simple (Lift.system p a) z) (c : Fin n → ℂ) {ρ : ℝ}
    (small : ∀ i, ‖a i - c i‖ ≤ ρ) :
    ∃ b : Fin n → ℂ, (univ.filter fun i => b i ≠ c i).card ≤ 12 ∧
      (∀ i, ‖b i - c i‖ ≤ 3^12 * (n * ρ)) ∧
      ∀ S : Finset (Fin n), (∀ i, i ∉ S → b i = 0) →
        Simple (Lift.system (p ∘ labels S) (b ∘ labels S)) (project S z) := by
  have size : (univ : Finset Entry).card = 12 := by simp [Entry]
  obtain ⟨d,card,eq,cost⟩ := sparse univ (row p z) (fun i => a i - c i)
  let b := fun i => c i + d i
  have supp : (univ.filter fun i => b i ≠ c i) = univ.filter fun i => d i ≠ 0 := by
    ext i
    simp [b]
  rw [size] at card cost
  refine ⟨b,by rwa [supp],?_,?_⟩
  · intro i
    simp only [b,add_sub_cancel_left]
    have le := sum_le_sum (s := univ) fun j _ => small j
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    exact (single_le_sum (fun j _ => norm_nonneg (d j)) (mem_univ i)).trans
      (cost.trans (mul_le_mul_of_nonneg_left le (by positivity)))
  intro S cover
  apply Linearization.transfer h
  · exact fun i => (Linearization.root_iff.mp h.root).1 (labels S i)
  rw [jet_project S cover]
  funext k
  have same := eq k (mem_univ k)
  simp only [sub_mul,sum_sub_distrib] at same
  simp only [jet,b,add_mul,sum_add_distrib,same]
  abel

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
