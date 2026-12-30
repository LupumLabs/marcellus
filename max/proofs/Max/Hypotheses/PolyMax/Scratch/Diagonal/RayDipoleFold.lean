import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasBarrier

/-! # The signed dipole example has the dying orientation

The firing direction belongs to the open square. Its local solution
curve has bias acceleration −3u/40 per unit axial speed. No other
nearby physical solution has at least as large a bias. This assertion
is local and does not require continuation from a zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleFold

open Electrostatics SignSpread.FoldParameter RayDipoleSites RayDipoleOrigin
open RayDipoleCritical RayDipoleAxis RayBiasCurve RayAngle Filter Topology

set_option autoImplicit false
noncomputable section

variable {a u : ℝ}

theorem dying (h : Shape a u) :
    ∃ (A : X →L[ℝ] ℝ) (γ : ℝ → X),
      Chart (force (sites a u) (charges u) (dir target)) (8*u/5,0) axis A γ ∧
      deriv (deriv (Prod.fst ∘ γ)) (A (8*u/5,0)) = -3*u/40 ∧
      ∀ᶠ z in 𝓝 ((8*u/5,0) : X),
        field (sites a u) (charges u) z.2 = z.1 • dir target → 8*u/5 ≤ z.1 → z = (8*u/5,0) := by
  have base : field (sites a u) (charges u) 0 = (8*u/5) • dir target := by
    rw [value h]
    ext i
    fin_cases i <;> norm_num [dir,target,Matrix.cons_val_two] <;> ring
  obtain ⟨A,γ,c⟩ := parametrized (away h) base (transverse h) (kill h)
  have flat (v : Space) : J a u v 2 = 0 := by rw [matrix h]; simp
  have val := height (away h) flat c
  rw [curvature h] at val
  have acc : deriv (deriv (Prod.fst ∘ γ)) (A (8*u/5,0)) = -3*u/40 := by
    change _ * (5/65536:ℝ) = _ at val
    linarith only [val]
  refine ⟨A,γ,c,acc,?_⟩
  have neg : -3*u/40 < 0 := by linarith only [h.u_pos]
  filter_upwards [RayBiasBarrier.strict c (acc.trans_lt neg)] with z hz
  exact fun eq => hz (sub_eq_zero.mpr eq)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleFold
