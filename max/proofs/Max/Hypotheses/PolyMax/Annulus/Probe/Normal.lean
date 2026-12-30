import Max.Hypotheses.PolyMax.Annulus.Distance.Margin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A normalized affine test vanishing on any three lifted sites -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Distance

set_option autoImplicit false
noncomputable section

/-- Only the affine part of the five coordinates is needed to avoid three columns. -/
def test (v : Fin 4 → ℂ) : Ambient →ₗ[ℂ] ℂ where
  toFun x := v 0 * x.1 + v 1 * x.2.1 0 + v 2 * x.2.1 1 + v 3 * x.2.1 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private def restrictions (x : Fin 3 → Ambient) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v i := test v (x i)
  map_add' v w := by ext i : 1; simp [test]; ring
  map_smul' c v := by ext i : 1; simp [test]; ring

theorem normal (x : Fin 3 → Ambient) :
    ∃ v : Fin 4 → ℂ, (∀ i, test v (x i) = 0) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ ∃ j, ‖v j‖ = 1 := by
  obtain ⟨v,vanish,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := restrictions x) (by simp))
  obtain ⟨j,_,maximal⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have nz : v j ≠ 0 := by
    intro h
    apply ne
    ext i : 1
    simpa [h] using maximal i (mem_univ _)
  refine ⟨(v j)⁻¹ • v,?_,?_,j,by simp [nz]⟩
  · intro i
    change restrictions x ((v j)⁻¹ • v) i = 0
    rw [map_smul,LinearMap.mem_ker.mp vanish,smul_zero]
    rfl
  intro i
  rw [Pi.smul_apply,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nz),mul_one]
  exact maximal i (mem_univ _)

theorem test_bound {v : Fin 4 → ℂ} (unit : ∀ j, ‖v j‖ ≤ 1) (x : Ambient) :
    ‖test v x‖ ≤ 4 * ‖x‖ := by
  have left : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have right (i : Fin 3) : ‖x.2.1 i‖ ≤ ‖x‖ :=
    (norm_le_pi_norm x.2.1 i).trans ((norm_fst_le x.2).trans (norm_snd_le x))
  have mul (j) (z : ℂ) (h : ‖z‖ ≤ ‖x‖) : ‖v j * z‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit j)).trans h
  change ‖v 0 * x.1 + v 1 * x.2.1 0 + v 2 * x.2.1 1 + v 3 * x.2.1 2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (mul 0 _ left) (mul 1 _ (right 0))))
    (mul 2 _ (right 1)))) (mul 3 _ (right 2))).trans_eq ?_
  ring

end
end Max.Hypotheses.PolyMax.Annulus.Probe
