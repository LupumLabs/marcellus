import Max.Hypotheses.PolyMax.Projective.Endpoint.Prescribe
import Max.Hypotheses.PolyMax.Index.Basic

/-! # The decoupled endpoint for ordered inverse-power moments

Choose coefficients in the input orthant so that the simple real zeros
occupy separate arcs. Weighting each arc by its crossing sign cancels the
real zeros, leaving exactly twice the number of conjugate pairs.
-/

namespace Max.Hypotheses.PolyMax.Projective

open Finset Index
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d c : Fin (n+1) → ℝ}

namespace Endpoint

private theorem orient (z : ℂ) (real : z.im = 0) (nz : cross d c z z ≠ 0) :
    orientation (cross d c z z).re = 1 ∨ orientation (cross d c z z).re = -1 := by
  have conj_z := Complex.conj_eq_iff_im.mpr real
  have eq : conj (cross d c z z) = cross d c z z := by rw [conj_cross,conj_z]
  have ne : (cross d c z z).re ≠ 0 := by
    rw [← Complex.ofReal_ne_zero,Complex.conj_eq_iff_re.mp eq]
    exact nz
  rcases ne.lt_or_gt with h|h
  · right
    simp [orientation,h,h.not_gt]
  left
  simp [orientation,h,h.not_gt]

theorem signs {S : Finset ℂ} (simple : ∀ z ∈ S, cross d c z z ≠ 0)
    (inj : ∀ z ∈ S, z.im = 0 → ∀ v ∈ S, v.im = 0 → arc d z = arc d v → z = v) :
    ∃ σ : Finset (Fin (n+1)) → ℝ, (∀ s, σ s = 1 ∨ σ s = -1) ∧
      ∀ z ∈ S, z.im = 0 → σ (arc d z) = orientation (cross d c z z).re := by
  let neg (s) := ∃ z ∈ S, z.im = 0 ∧ arc d z = s ∧ orientation (cross d c z z).re = -1
  let σ (s) : ℝ := if neg s then -1 else 1
  refine ⟨σ,fun s => by unfold σ; split <;> simp,?_⟩
  intro z hz real
  by_cases h : neg (arc d z)
  · obtain ⟨v,hv,rv,eq,lo⟩ := h
    rw [show σ (arc d z) = -1 from if_pos ⟨v,hv,rv,eq,lo⟩,← inj v hv rv z hz real eq,lo]
  exact (if_neg h).trans ((orient z real (simple z hz)).resolve_right fun lo =>
    h ⟨z,hz,real,rfl,lo⟩).symm

end Endpoint

/-- A coefficient vector in the given orthant with a complete regular
zero set and the exact one-slot weighted count at zero exponent. -/
theorem endpoint (hd : StrictMono d) (zero : d 0 = 0) (hc : ∀ j, c j ≠ 0) :
    ∃ (c₀ : Fin (n+1) → ℝ) (S : Finset ℂ) (σ : Finset (Fin (n+1)) → ℝ),
      (∀ j, 0 < c j * c₀ j) ∧ (∀ z, z ∈ S ↔ Generic.Root d c₀ z) ∧
      (∀ z ∈ S, cross d c₀ z z ≠ 0) ∧ (∀ s, σ s = 1 ∨ σ s = -1) ∧
      (∑ z ∈ S, if z.im = 0 then
        1 - σ (arc d z) *
          orientation (cross d c₀ z z).re else 1) =
        ((2 * ((univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card / 2) : ℕ) : ℝ) ∧
      S.card = n ∧ 0 ∉ S ∧ ∀ z ∈ S, z.im = 0 →
        σ (arc d z) = orientation (cross d c₀ z z).re := by
  obtain ⟨w,S,same,roots,simple,size,nz,number,inj⟩ := Endpoint.prescribe hd zero hc
  obtain ⟨σ,signs,agree⟩ := Endpoint.signs simple inj
  refine ⟨w,S,σ,same,roots,simple,signs,?_,size,nz,agree⟩
  rw [← number,← sum_boole]
  refine sum_congr rfl fun z hz => ?_
  by_cases real : z.im = 0
  · have eq := agree z hz real
    rw [if_pos real,if_neg (not_not.mpr real),← eq]
    rcases signs (arc d z) with h|h <;> rw [h] <;> norm_num
  rw [if_neg real,if_pos real]

end
end Max.Hypotheses.PolyMax.Projective
