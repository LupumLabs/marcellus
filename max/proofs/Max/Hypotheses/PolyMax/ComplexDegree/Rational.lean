import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Full

/-! # Rational strengths with a full simple fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

/-- A rational target can be approached along a single rational pencil. -/
theorem rational_near (gp : General p) (j : Fin n) (q : Fin n → ℚ) :
    ∃ᶠ w in 𝓝 (fun i => (q i : ℝ)), Full p (fun i => (w i : ℂ)) ∧
      ∃ u : Fin n → ℚ, (fun i => (u i : ℝ)) = w := by
  let r (t : ℚ) (i : Fin n) := (if i = j then 1 else t^6) * (1 + t*(q i - 1))
  have cont : Continuous (fun t : ℚ => fun i => (r t i : ℝ)) := by
    apply continuous_pi
    intro i
    by_cases e : i = j <;> simp only [r,e,if_true,if_false] <;> fun_prop
  have lim : Tendsto (fun t : ℚ => fun i => (r t i : ℝ)) (𝓝[≠] 1) (𝓝 (fun i => (q i : ℝ))) := by
    have eq : r 1 = q := by ext; simp [r]
    simpa only [eq] using (cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have avoid : Tendsto (fun t : ℚ => (t:ℂ)) (𝓝[≠] 1) cofinite :=
    (Rat.cast_injective (α := ℂ)).tendsto_cofinite.mono_left (nhdsNE_le_cofinite _)
  refine lim.frequently (Eventually.frequently ?_)
  filter_upwards [avoid.eventually (pencil_full gp j (fun i => (q i : ℂ)))] with t ht
  refine ⟨?_,r t,rfl⟩
  have eq : (fun i => ((r t i : ℝ) : ℂ)) = strengths j (fun i => (q i : ℂ)) t := by
    funext i
    by_cases e : i = j <;> simp [e,r,strengths,coeff]
  rwa [eq]

end
end Max.Hypotheses.PolyMax.ComplexDegree
