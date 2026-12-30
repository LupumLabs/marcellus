import Max.Hypotheses.PolyMax.Challenge.Path.Axis
import Max.Hypotheses.PolyMax.Meridian.Interpolation.Rational
import Max.Hypotheses.PolyMax.Realization.Lattice

/-! # Integral strengths for an arbitrary set of simple axial equilibria

The unused order is assigned to infinity. If at least two orders are left
there, both the total charge and the dipole vanish.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Axial

open Electrostatics Meridian Interpolation Annihilation Layers Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {u : Fin k → ℚ} {a : Fin n → ℚ}

def targets (hu : Function.Injective u) (l : ℕ) : Family (Fin k) where
  target i := ⟨((u i : ℝ) : ℂ),by simp,1,one_pos⟩
  distinct := Complex.ofReal_injective.comp (Rat.cast_injective.comp hu)
  infinity := l

private theorem cost (hu : Function.Injective u) (l : ℕ) :
    (targets hu l).cost = k + l := by
  simp [Family.cost,targets,Target.width,Target.copies]

private theorem rational (hu : Function.Injective u) (l : ℕ)
    (r : (targets hu l).Row) (t : ℚ) :
    ∃ c : ℚ, (targets hu l).row r t = (c : ℝ) := by
  rcases r with ⟨i,j⟩|j
  · refine ⟨t^j.val * ((u i - t) / |u i - t|^3),?_⟩
    simp [targets,Family.row,Target.row,Target.kernel,axialKernel]
  exact ⟨t^j.val, by simp [Family.row]⟩

theorem orbit (hu : Function.Injective u) (l : ℕ) (i : Fin k) (y : Space) :
    y ∈ ((targets hu l).target i).orbit ↔ y = axis ↑(u i) := by
  rw [Target.mem_orbit_iff]
  change (y 0 = ↑(u i) ∧ y 1 ^ 2 + y 2 ^ 2 = (0:ℝ)^2) ↔ _
  constructor
  · rintro ⟨h,e⟩
    have z : y 1 = 0 := by nlinarith [sq_nonneg (y 2)]
    have w : y 2 = 0 := by nlinarith [sq_nonneg (y 1)]
    ext j
    fin_cases j <;> simp [axis,h,z,w]
  rintro rfl
  simp [axis]

/-- The interpolation strengths may be taken integral at rational sites
and targets. Neither the positions nor the target orders are rescaled. -/
theorem solve (ha : Function.Injective a) (hu : Function.Injective u)
    (disj : ∀ i j, u i ≠ a j) (size : k < n) :
    ∃ w : Fin n → ℤ, (targets hu (n-k-1)).Realizes
      (fun i => (a i : ℝ)) (fun i => (w i : ℝ)) := by
  let F := targets hu (n-k-1)
  have eq : n = F.cost + 1 := by unfold F; rw [cost]; omega
  have inj : Function.Injective (fun i => (a i : ℝ)) := Rat.cast_injective.comp ha
  have inside (j) : (a j : ℝ) ∈ F.domain := by
    intro i same
    exact disj i j (Rat.cast_injective (Complex.ofReal_injective same))
  obtain ⟨v,_,sol⟩ := F.solve_rational eq inj inside ⟨0,by omega⟩
    (fun r i => rational hu _ r (a i))
  obtain ⟨c,w,pos,scale⟩ := Realization.clear_denominators v
  refine ⟨w,?_⟩
  have same : (fun i => (w i : ℝ)) = (c:ℝ) • (fun i => (v i : ℝ)) := funext scale
  rw [same]
  exact F.rescale eq inj inside sol (Nat.cast_pos.mpr pos).ne'

theorem simple {b : Fin n → ℝ} {q : Fin n → ℝ} {hu : Function.Injective u} {l : ℕ}
    (h : (targets hu l).Realizes b q) (x : Space)
    (hx : Equilibrium (axis ∘ b) q x) : Nondegenerate (axis ∘ b) q x := by
  obtain ⟨i,hi⟩ := (h.roots x).mp hx
  have first : iteratedFDeriv ℝ 1 (field (axis ∘ b) q) x ≠ 0 := (h.jets i x hi).2
  have unit : ‖axis 1‖ = 1 := by simp [axis,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  rw [(orbit hu l i x).mp hi,axis_smul] at hx first ⊢
  exact axial_regular unit (fun j => axis_smul (b j)) hx first

end
end Max.Hypotheses.PolyMax.Challenge.Axial
