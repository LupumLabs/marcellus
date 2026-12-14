import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Detection

/-! The all-orders physical detector kernel on four equal children. -/

open Set Polynomial InnerProductSpace
open scoped Polynomial.Bivariate

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open TargetGap (Child lo hi)

noncomputable section

private theorem trace_eq (i : Fin 2) {u v : ℝ[X]}
    (h : ∀ t ∈ Ioo (lo i) (hi i), u.eval (t-1/2) = v.eval (t-1/2)) : u = v := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hh : lo i - 1/2 < hi i - 1/2 := by unfold hi; linarith
  apply (Set.Ioo_infinite hh).mono
  intro x hx
  simpa using h (x+1/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The detector sees cell curl and both full tangential polynomials on every internal line. -/
theorem detector_defects {p : Child → Flux} (h : DetectorVanishes p) :
    (∀ c, (p c).curl = 0) ∧
    (∀ j : Fin 2, (p (0,j)).verticalTrace.2 = (p (1,j)).verticalTrace.2) ∧
    (∀ i : Fin 2, (p (i,0)).horizontalTrace.1 = (p (i,1)).horizontalTrace.1) := by
  refine ⟨detector_curl h, fun j => trace_eq j ?_, fun i => trace_eq i ?_⟩
  · intro t ht
    have hv := (sub_eq_zero.mp (detector_vertical h j t ht)).symm
    simpa only [Flux.verticalTrace, eval_vertical, Flux.eval, scalarEval, verticalJump, sub_self] using hv
  · intro t ht
    have hh := sub_eq_zero.mp (detector_horizontal h i t ht)
    simpa only [Flux.horizontalTrace, eval_horizontal, Flux.eval, scalarEval, horizontalJump, sub_self] using hh

/-- Common divergence and normal matching turn detector invisibility into parent representation. -/
theorem detector_parent {p : Child → Flux} {k : ℕ} {f : ℝ[X][Y]}
    (hRT : (p (0,0)).IsRT k) (hdiv : ∀ c, (p c).divergence = f)
    (hv : ∀ j : Fin 2, (p (0,j)).verticalTrace.1 = (p (1,j)).verticalTrace.1)
    (hh : ∀ i : Fin 2, (p (i,0)).horizontalTrace.2 = (p (i,1)).horizontalTrace.2)
    (htest : DetectorVanishes p) :
    ∃ parent : Flux, parent.IsRT k ∧ parent.curl = 0 ∧ ∀ c, p c = parent := by
  obtain ⟨hc, hv', hh'⟩ := detector_defects htest
  obtain ⟨q, hq, hll, hlr, hul, hur⟩ := parent_representation hRT
    ⟨hdiv _, hdiv _, hdiv _, hdiv _⟩ ⟨hc _, hc _, hc _, hc _⟩
    (Prod.ext (hv 0) (hv' 0)) (Prod.ext (hh' 0) (hh 0)) (Prod.ext (hh' 1) (hh 1))
  refine ⟨q, hq, hll ▸ hc (0,0), ?_⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> assumption

/-- A single curl-free parent polynomial is invisible to every admissible rotated test. -/
theorem detector_of_parent {p : Child → Flux} {q : Flux}
    (hc : q.curl = 0) (he : ∀ c, p c = q) : DetectorVanishes p := by
  intro ψ hψ hs
  rw [detector_green p ψ hψ hs]
  simp [he, hc, scalarEval, verticalJump, horizontalJump]

theorem detector_kernel_iff {p : Child → Flux} {k : ℕ} {f : ℝ[X][Y]}
    (hRT : (p (0,0)).IsRT k) (hdiv : ∀ c, (p c).divergence = f)
    (hv : ∀ j : Fin 2, (p (0,j)).verticalTrace.1 = (p (1,j)).verticalTrace.1)
    (hh : ∀ i : Fin 2, (p (i,0)).horizontalTrace.2 = (p (i,1)).horizontalTrace.2) :
    DetectorVanishes p ↔ ∃ parent : Flux, parent.IsRT k ∧ parent.curl = 0 ∧ ∀ c, p c = parent :=
  ⟨detector_parent hRT hdiv hv hh, fun ⟨_, _, hc, he⟩ => detector_of_parent hc he⟩

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
