import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Flow

/-! # Passing bilinear identities to limits -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} {l : Filter ι} {x : V} {f : ι → V} {n : ℕ}

theorem lim_square (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun t => square (f t)) l (𝓝 (square x)) := by
  simp only [square_eq]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).pow 2

theorem lim_dot (h : Tendsto f l (𝓝 x)) (v : V) :
    Tendsto (fun t => f t ⬝ᵥ v) l (𝓝 (x ⬝ᵥ v)) := by
  simp only [dotProduct]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).mul_const _

theorem lim_quad (h : Tendsto f l (𝓝 x)) (v : Space) :
    Tendsto (fun t => quad (f t) v) l (𝓝 (quad x v)) := by
  simp only [quad_eq]
  exact lim_square (h.sub_const _)

theorem lim_bary {g : ι → Fin n → ℂ} {w : Fin n → ℂ} (p : Fin n → Space)
    (h : Tendsto g l (𝓝 w)) : Tendsto (fun t => bary p (g t)) l (𝓝 (bary p w)) := by
  unfold bary
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).smul tendsto_const_nhds

theorem lim_sum {g : ι → Fin n → ℂ} {w : Fin n → ℂ} (h : Tendsto g l (𝓝 w)) :
    Tendsto (fun t => ∑ i, g t i) l (𝓝 (∑ i, w i)) :=
  tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp h i


end
end Max.Hypotheses.PolyMax.ComplexDegree
