import Max.Hypotheses.PolyMax.Annulus.Cuts
import Max.Hypotheses.PolyMax.Annulus.Path

/-! # Controlling the weight at every root with one ordering -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {e : Equiv.Perm (Fin n)}

/-- The crossing estimate depends only on the sites. -/
def Ordered (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ s ∈ cuts p, Path.crossings (e ⁻¹' s) ≤ k

theorem Ordered.variation (ord : Ordered p e k) (hn : 0 < n)
    {x : Fin 3 → ℂ} {r : Fin n → ℂ} {M : ℝ}
    (sq : ∀ i, r i ^ 2 = quad x (p i)) (ne : ∀ i, r i ≠ 0)
    (spread : ∀ i j, ‖r i‖ ^ 2 ≤ M * ‖r j‖ ^ 2) :
    Path.variation (r ∘ e) ≤ k * Real.log M := by
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ (fun i => ‖r i‖^2)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have pos := pow_pos (norm_pos_iff.mpr (ne j)) 2
  have bound := Path.variation_le (r := r ∘ e) (k := k)
    (f := fun i => ‖r (e i)‖^2) pos (spread j j) zero_lt_one
    (fun _ => (one_mul _).symm) (fun i => least (e i) (Finset.mem_univ _))
    (fun i => spread (e i) j)
  rw [mul_div_cancel_right₀ _ pos.ne'] at bound
  apply bound
  intro t
  apply ord {i | ‖r i‖^2 ≤ t}
  refine ⟨x,t,Set.ext fun i => ?_⟩
  simp only [mem_setOf_eq,← sq,norm_pow]

/-- The same ordering is used for every choice of signs. -/
theorem reindex_weight (r : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    ∑ s, ‖Path.weight (Path.flip s r ∘ e)‖^2 =
      ∑ s, ‖Path.weight (Path.flip s (r ∘ e))‖^2 := by
  exact Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (fun s => ‖Path.weight (Path.flip s (r ∘ e))‖^2)

end
end Max.Hypotheses.PolyMax.Annulus
