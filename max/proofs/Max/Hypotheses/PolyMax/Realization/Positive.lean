import Max.Hypotheses.PolyMax.Realization.Meridians
import Max.Hypotheses.PolyMax.Realization.Support

/-! # Two positive support bounds for the same polynomial model -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {t : ℝ}

/-- Zero coefficients preserve every jet. The final higher-order
term of `charges` activates the new site too. -/
theorem Family.Nonnegative.extend {F : Family D N t} (good : F.Nonnegative) :
    ∃ G : Family D (N+1) t, G.Nonnegative := by
  obtain ⟨x, unit, fresh⟩ :=
    (Grid.infinite_sphere (EuclideanSpace.basisFun (Fin 3) ℝ)).exists_notMem_finite
      (Set.finite_range F.p)
  let p : Fin (N+1) → Space := Fin.cons x F.p
  let pad (u : Fin N → ℝ) : Fin (N+1) → ℝ := Fin.cons 0 u
  have norm (i) : ‖p i‖ = 1 := by
    cases i using Fin.cases
    · exact unit
    · simp [p, F.unit]
  have sum (w : Fin N → ℝ) (f : Space → ℝ) :
      ∑ i, pad w i * f (p i) = ∑ i, w i * f (F.p i) := by
    simp [Fin.sum_univ_succ, p, pad]
  refine ⟨⟨p, Fin.cons_injective_iff.mpr ⟨fresh, F.inj⟩, norm, pad F.w, pad ∘ F.v,
    ?_, ?_, F.mass, fun h f hf => (sum F.w f).trans (F.area h f hf)⟩, ?_⟩
  · intro k hk y j hj
    exact (sum (F.v k) fun u => ⟪y,u⟫ ^ j).trans (F.cancels k hk y j hj)
  · intro k hk y
    exact (sum (F.v k) fun u => ⟪y,u⟫ ^ k).trans (F.mode k hk y)
  · refine good.mono fun s hs i => ?_
    cases i using Fin.cases with
    | zero => simp [mix, pad, Finset.sum_apply]
    | succ j => simpa [mix, pad, Finset.sum_apply] using hs j

/-- Compression wins for some small degrees. The meridian rule
uses asymptotically half as many nodes. -/
def positiveSize (D : ℕ) := min ((D+1)^2) (gridSize D)

theorem positive_family (t : ℝ) (size : positiveSize D ≤ N) :
    ∃ F : Family D N t, F.Nonnegative := by
  rcases min_le_iff.mp size with enough | enough
  · exact family t enough
  clear size
  induction enough with
  | refl =>
    obtain ⟨p, w, inj, unit, pos, area, many⟩ := meridians D
    have cover : Covered p D := by
      intro k hk
      have le := (mem_Icc.mp hk).2
      exact le_trans (by omega : 2*k+1 ≤ 2*D+1) (many _ (by split <;> decide))
    obtain ⟨F, _, good⟩ := cover.positive inj unit pos area t
    exact ⟨F, good⟩
  | step _ ih =>
    obtain ⟨_, good⟩ := ih
    exact good.extend

end
end Max.Hypotheses.PolyMax.Realization
