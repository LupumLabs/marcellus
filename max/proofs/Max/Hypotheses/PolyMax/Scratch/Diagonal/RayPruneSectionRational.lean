import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDenominator

/-! # A rational height admits both power comparisons

An arbitrary nonzero numerator of degree at most b and k double poles
outside the separated annulus cost b+6k. The normalization uses the
maximum of the numerator on the inner comparison circle at each end.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRational

open Polynomial Set RayPruneSectionHoles RayPruneSectionProjective
open RayPruneSectionPolynomial RayPruneSectionDenominator

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {s : Finset ι} {a : ι → ℂ} {r R t u : ℝ} {b d : ℕ} {P : ℂ[X]}

def quotient (P : ℂ[X]) (s : Finset ι) (a : ι → ℂ) (z : ℂ) :=
  P.eval z / (den s a).eval z

theorem compare (h : Separate s a r R) (deg : P.natDegree ≤ b) (nz : P ≠ 0)
    (ht : t ∈ Icc (r/16) (16*R)) (hu : u ∈ Icc (r/16) (16*R))
    (lo : t ≤ 2*u) (hi : u ≤ 2*t) (budget : b + 6*s.card ≤ d) :
    Test (quotient P s a) t u d := by
  have tp : 0 < t := by linarith only [ht.1,h.pos]
  obtain ⟨y,eq,live,cap⟩ := double deg nz tp
  have ym : y ∈ ringSet r R := show ‖y‖ ∈ Icc (r/16) (16*R) by rwa [eq]
  refine ⟨y,eq,div_ne_zero live (avoids h ym),?_⟩
  intro z ez
  have zm : z ∈ ringSet r R := show ‖z‖ ∈ Icc (r/16) (16*R) by rwa [ez]
  have num := cap z (ez.trans_le hi)
  have denom := distortion h zm (by rw [eq,ez]; exact lo)
  rw [quotient,quotient,norm_div,norm_div,← mul_div_assoc,
    div_le_div_iff₀ (norm_pos_iff.mpr (avoids h zm)) (norm_pos_iff.mpr (avoids h ym))]
  calc
    _ ≤ (2^b * ‖P.eval y‖) * (2^(6*s.card) * ‖(den s a).eval z‖) :=
      mul_le_mul num denom (norm_nonneg _) (by positivity)
    _ = (2^(b+6*s.card) * ‖P.eval y‖) * ‖(den s a).eval z‖ := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; norm_num

theorem moderate (h : Separate s a r R) (deg : P.natDegree ≤ b) (nz : P ≠ 0)
    (budget : b + 6*s.card ≤ d) : Moderate (quotient P s a) r R d := by
  have hp := h.pos
  have hl := h.le
  refine ⟨hp,hl,P.differentiable.differentiableOn.div
    (den s a).differentiable.differentiableOn (fun _ hz => avoids h hz),?_,?_⟩
  · exact compare h deg nz ⟨by linarith,by linarith⟩ ⟨le_rfl,by linarith⟩
      (by linarith) (by linarith) budget
  exact compare h deg nz ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩
    (by linarith) (by linarith) budget

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRational
