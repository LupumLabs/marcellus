import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Profiles

/-! # What an annihilating functional must satisfy at each site -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x y a b v : Space}

/-- A variation confined to a single active site detects the gradient
of the scalar profile there. -/
theorem flat_site {f : Space → ℝ}
    (flat : Flat (fun u : Sites n => ∑ i, q i * f (u i)) p)
    {i : Fin n} (hq : q i ≠ 0) (w : Space) :
    HasDerivAt (fun t : ℝ => f (p i - t • w)) 0 0 := by
  let g (t : ℝ) := p - t • (Pi.single i w : Sites n)
  let R := ∑ j ∈ Finset.univ.erase i, q j * f (p j)
  have hs := flat g (by simp [g]) (by unfold g; fun_prop)
  have eq : (fun t : ℝ => f (p i - t • w)) =
      fun t => ((∑ j, q j * f (g t j)) - R) / q i := by
    funext t
    rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
    have rest : ∑ j ∈ Finset.univ.erase i, q j * f (g t j) = R :=
      Finset.sum_congr rfl fun j hj => by
        simp [g,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [rest,add_sub_cancel_right,mul_div_cancel_left₀ _ hq]
    simp [g]
  rw [eq]
  simpa only [zero_div] using! (hs.sub_const R).div_const (q i)

theorem one_zero (hq : ∀ i, q i ≠ 0) (away : ∀ i, x ≠ p i)
    (flat : Flat (fun u : Sites n => ⟪field u q x,a⟫ + ⟪jacobian u q x v,b⟫) p)
    (i : Fin n) : one (x,v,a,b) (p i) = 0 := by
  let f (r : Space) := dipole (x-r) a + ⟪action (x-r) v,b⟫
  have van : Flat (fun u : Sites n => ∑ i, q i * f (u i)) p := by
    have eq (u : Sites n) : ⟪field u q x,a⟫ + ⟪jacobian u q x v,b⟫ =
        ∑ i, q i * f (u i) := by
      rw [field_scalar (u,q),jacobian_scalar (u,q)]
      simp only [f,mul_add,Finset.sum_add_distrib]
    simpa only [eq] using flat
  let X := x-p i
  have hx : X ≠ 0 := sub_ne_zero.mpr (away i)
  have test (w : Space) : ⟪one (x,v,a,b) (p i),w⟫ = 0 := by
    have dX := relative_slope x (p i) w
    have an := (tidal_source v).analytic hx
    have h : HasFDerivAt (tidal v) (fderiv ℝ (tidal v) X) (x-(p i-(0:ℝ) • w)) := by
      simpa only [zero_smul,sub_zero] using an.differentiableAt.hasFDerivAt
    have d := (h.comp_hasDerivAt (0:ℝ) dX).inner ℝ (hasDerivAt_const 0 b)
    have sum := ((dipole_slope (away i) w a).add d).unique (flat_site van (hq i) w)
    rw [inner_zero_right,zero_add,((tidal_source v).balanced hx).symm,real_inner_comm _ w] at sum
    rw [one,inner_add_left]
    exact sum
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (test _)

theorem match_of_flat (hq : ∀ i, q i ≠ 0) (left : ∀ i, x ≠ p i) (right : ∀ i, y ≠ p i)
    (flat : Flat (fun u : Sites n => ⟪field u q x,a⟫ - ⟪field u q y,b⟫) p)
    (i : Fin n) : tidal a (x-p i) = tidal b (y-p i) := by
  let f (r : Space) := dipole (x-r) a - dipole (y-r) b
  have van : Flat (fun u : Sites n => ∑ i, q i * f (u i)) p := by
    have eq (u : Sites n) : ⟪field u q x,a⟫ - ⟪field u q y,b⟫ =
        ∑ i, q i * f (u i) := by
      rw [field_scalar (u,q),field_scalar (u,q)]
      simp only [f,mul_sub,Finset.sum_sub_distrib]
    simpa only [eq] using flat
  have test (w : Space) : ⟪tidal a (x-p i) - tidal b (y-p i),w⟫ = 0 := by
    rw [inner_sub_left]
    exact ((dipole_slope (left i) w a).sub (dipole_slope (right i) w b)).unique
      (flat_site van (hq i) w)
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (test _))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
