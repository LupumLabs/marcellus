import Max.Hypotheses.Electrostatics.KernelJetsFourierArea
import Max.Hypotheses.Electrostatics.KernelJetsFourierOrthogonal
import Max.Hypotheses.Electrostatics.KernelJetsTailLegendre

/-! # Two longitude modes of an arbitrary spherical harmonic -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open Polynomial JetControl Latitude.Circle Latitude.Circle.Legendre

variable {i : ℕ} {h : Ambient → ℝ} {p : ℝ[X]}

private theorem cosine_mode (hh : Band.Layer i h) (eig : Eigen (i+1) p)
    (deg : p.natDegree ≤ i+1) (norm : p.eval 1 = 1) {m : ℕ}
    (hm : m = 0 ∨ m = 4) (le : m ≤ i+1) :
    ∃ c : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      average (fun θ => Real.cos (m*θ) * h (circle t θ)) =
        (1-t^2)^(m/2) * (c * (derivative^[m] p).eval t) := by
  obtain ⟨q, dq, agree⟩ := mode_polynomial hm hh.1
  obtain ⟨c, hc⟩ := fourier_proportional le eig deg norm dq (mode_orthogonal hm hh agree)
  refine ⟨c, fun t ht => ?_⟩
  rw [agree t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1, ht.2⟩, hc]

/-- The same two coefficients work at every height from the equator
through the pole, including for layers without any reflection symmetry. -/
theorem twoModes (hi : 3 ≤ i) (hh : Band.Layer i h) (eig : Eigen (i+1) p)
    (deg : p.natDegree ≤ i+1) (norm : p.eval 1 = 1) :
    TwoModes (fun t => p.eval t) (fourth (i+1) p) h := by
  obtain ⟨A, hA⟩ := cosine_mode hh eig deg norm (Or.inl rfl) (Nat.zero_le _)
  obtain ⟨C, hC⟩ := cosine_mode hh eig deg norm (Or.inr rfl) (by omega)
  let n : ℝ := ↑(i+1 : ℕ)
  have hn : 4 ≤ n := by unfold n; exact_mod_cast (show 4 ≤ i+1 by omega)
  have hn' : 0 < n*(n+1)-6 := by nlinarith
  let D := n*(n+1)*(n*(n+1)-6)
  have pos : 0 < D := by unfold D; positivity
  refine ⟨A, C*D, fun t ht => ⟨?_, ?_⟩⟩
  · simpa using hA t ht
  · have eq : average (fun θ => Real.cos (4*θ) * h (circle t θ)) =
        (1-t^2)^2 * (C * (derivative^[4] p).eval t) := by
      simpa using hC t ht
    rw [eq]
    change _ = C * D * ((1-t^2)^2 * (derivative^[4] p).eval t / D)
    rw [mul_assoc, mul_div_cancel₀ _ pos.ne']
    ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
