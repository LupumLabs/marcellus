import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Scale

/-! # Spatial moments beyond squarefree denominators -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Distance

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {m d : Fin n → ℕ}

private theorem monomial_sign (m : Fin n → ℕ) (P : Ambient → ℂ) (i : Fin n) (z : Point n) :
    monomial m P (sign (switch i) z) = (-1)^m i * monomial m P z := by
  have same : (∏ j ∈ univ.erase i, Path.flip (switch i) (radii z) j ^ m j) =
      ∏ j ∈ univ.erase i, radii z j ^ m j := by
    exact prod_congr rfl fun j hj => by simp [Path.flip,switch,(mem_erase.mp hj).1]
  have eq : (∏ j, radii (sign (switch i) z) j ^ m j) =
      (-1)^m i * ∏ j, radii z j ^ m j := by
    rw [radii_sign,← mul_prod_erase _ _ (mem_univ i),same,
      ← mul_prod_erase _ (fun j => radii z j ^ m j) (mem_univ i)]
    have flip : Path.flip (switch i) (radii z) i = (-1:ℂ)*radii z i := by
      simp [Path.flip,switch]
    rw [flip,mul_pow,mul_assoc]
  rw [monomial,monomial,eq,div_mul_eq_div_div,div_eq_mul_inv _ ((-1:ℂ)^m i),
    ← inv_pow,inv_neg,inv_one,mul_comm _ ((-1:ℂ)^m i),mul_div_assoc]
  rfl

/-- Each charge clears only the poles at its own site. The global cost
is strictly less than two per site on average. -/
theorem monomial_zero (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (budget : Allowance m d) {P : Ambient → ℂ} (an : AnalyticOnNhd ℂ P Set.univ)
    (scale : ∀ (c : ℂ) X, P (c^2 • X) = c^(∑ i, m i) * P X) :
    trace h (monomial m P) a = 0 := by
  obtain ⟨_,geo⟩ := gp.geometry
  obtain ⟨_,hc,le⟩ := monomial_bound geo four an scale
  refine trace_zero ha budget ?_ (monomial_sign m P) hc le
  intro b z hz
  have ar (i : Fin n) : AnalyticAt ℂ (fun w : Point n => radii w i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr i)).analyticAt z).inv
      (active hz i)
  exact ((an _ (Set.mem_univ _)).comp (analytic_graph z)).div
    (analyticAt_fun_prod _ fun i _ => (ar i).pow _)
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (nonzero hz i))

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
