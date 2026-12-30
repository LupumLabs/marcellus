import Max.Hypotheses.PolyMax.Regular

/-! # A relative inverse condition estimate at an equilibrium

The field scale adds the norms of the individual contributions.
For L bits of inverse conditioning, the linearized field must dominate
this scale divided by the nearest-site distance and by 2^L.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}

def amplitude (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  ∑ j, |q j| / dist x (p j) ^ 2

structure Resolved (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop where
  root : Equilibrium p q x
  gain : ∀ (v : Space) (j : Fin n),
    amplitude p q x * ‖v‖ ≤ (2 : ℝ)^L * dist x (p j) * ‖fderiv ℝ (field p q) x v‖

def radius (L : ℕ) (r : ℝ) := r / (2 : ℝ)^(L+12)

theorem amplitude_pos (active : ∃ j, q j ≠ 0) (off : ∀ j, x ≠ p j) :
    0 < amplitude p q x := by
  obtain ⟨i,nz⟩ := active
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i,Finset.mem_univ _,div_pos (abs_pos.mpr nz) (pow_pos (dist_pos.mpr (off _)) _)⟩

theorem radius_pos {r : ℝ} (hr : 0 < r) : 0 < radius L r := by unfold radius; positivity

end
end Max.Hypotheses.PolyMax.Conditioned
