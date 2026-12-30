import Max.Hypotheses.PolyMax.ComplexDegree.Site.Basic
import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Seed

/-! # Regularity of every limiting lift over a weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Site

variable {n : ℕ} {p : Fin n → Space} {i j : Fin n} {x : V} {u : Fin n → ℂ}

theorem Solution.rigid (h : Solution p j i x u) (ne : j ≠ i)
    {v : V} {e : Fin n → ℂ} (t : (model p j i).Tangent x u v e) :
    v = 0 ∧ e = 0 := by
  have no : j ∉ (Chart.site i).support := by simpa [Chart.support]
  have bal := Chart.tangent_zero no t
  simp only [Chart.support, Finset.sum_singleton, rate_other _ _ ne,
    h.vertical_zero t j ne, delta_self, mul_zero, zero_smul, zero_add, rate_self, mul_one] at bal
  have rad := t.aux i
  rw [delta_self, rate_self, mul_one] at rad
  have along := congrArg (fun y : V => x ⬝ᵥ y) bal
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at along
  have ei : e i = 0 := by
    have eq : 2 * u i ^ 2 * square x * e i = 0 := by
      unfold square at rad ⊢
      linear_combination along - (u i)^2 * rad
    exact (mul_eq_zero.mp eq).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (h.nz i))) h.nonzero)
  rw [ei, mul_zero, zero_smul, add_zero] at bal
  refine ⟨(smul_eq_zero.mp bal).resolve_left (pow_ne_zero 3 (h.nz i)), ?_⟩
  funext k
  by_cases eq : k = i
  · subst k; exact ei
  exact h.vertical_zero t k eq

theorem valid {z : Lift.Point n} (ne : j ≠ i) (root : (model p j i).system z = 0) :
    Seed.Valid p j ⟨.site i,z⟩ := by
  have h := (root_iff ne).mp root
  exact ⟨by simpa [Chart.support], h.nz,
    Frame.simple root h.nz (fun _ _ => h.rigid ne)⟩

end Site

end
end Max.Hypotheses.PolyMax.ComplexDegree
