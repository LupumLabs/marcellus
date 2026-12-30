import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Barycenter

/-! # A real anchor square cannot reach two simultaneous null sites -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x : V} {w : Fin n → ℂ} {R : ℂ}

theorem quad_embed_zero {v u : Space} (h : quad (embed v) u = 0) : v = u := by
  rw [quad_eq, ← embed_sub, square_embed] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp h)))

namespace Contact

private theorem real_point (h : Contact p j s x w)
    (nz : 1 + ∑ i ∈ s, w i ≠ 0) (real : ∀ i ∈ s, (w i).im = 0) :
    ∃ u : Space, x = embed u := by
  let τ := 1 + ∑ i ∈ s, w i
  have ti : τ.im = 0 := by
    simp only [τ, Complex.add_im, Complex.one_im, zero_add, Complex.im_sum]
    exact Finset.sum_eq_zero real
  have tr : τ.re ≠ 0 := fun e => nz (Complex.ext e ti)
  refine ⟨WithLp.toLp 2 (fun k => (x k).re), ?_⟩
  funext k
  have e := congrArg Complex.im (congrFun (balance_iff.mp h.balance) k)
  change (τ * x k).im = _ at e
  have z : ∑ i ∈ s, (w i * embed (p i) k).im = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [real i hi]
  rw [Complex.mul_im, ti, zero_mul, add_zero, Pi.add_apply, Complex.add_im,
    embed_apply, Complex.ofReal_im, zero_add, Finset.sum_apply, Complex.im_sum] at e
  have zero : τ.re * (x k).im = 0 := e.trans z
  exact Complex.ext rfl ((mul_eq_zero.mp zero).resolve_left tr)

theorem nonreal (h : Contact p j s x w) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3) :
    (quad x (p j)).im ≠ 0 := by
  intro hr
  have real : ∀ i ∈ s, (w i).im = 0 := by
    apply gp.kernel lo (by omega)
    intro i hi
    rw [← row_im, h.candidate.eqs i hi, Complex.sub_im, hr, Complex.ofReal_im, sub_zero]
  obtain ⟨u, rfl⟩ := h.real_point (h.candidate.total gp weak hs) real
  obtain ⟨i,k,hi,hk,ne⟩ := Finset.one_lt_card_iff.mp lo
  exact gp.injective.ne ne ((quad_embed_zero (h.null i hi)).symm.trans
    (quad_embed_zero (h.null k hk)))

end Contact

theorem Candidate.nonreal (h : Candidate p j s R w) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3) : R.im ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := h.reconstruct gp weak hs
  exact hx.nonreal gp weak lo hs

end
end Max.Hypotheses.PolyMax.ComplexDegree
