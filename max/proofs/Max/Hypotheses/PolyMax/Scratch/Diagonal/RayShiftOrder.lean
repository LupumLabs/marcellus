import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftReflect

/-! # Uniform quadratic smallness of every shifted response

At zero spacing the signed strengths at each occupied position sum
to zero. Reflection gives vanishing of the linear term. Compactness
is used in the two scalar parameters, never in a source array limit
with an unknown number of labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftOrder

open RayRationalFrame RayTripleData RayShiftFamily RayShiftDrift RayShiftPivot
open RayShiftReflect RayShiftMoment
set_option autoImplicit false
noncomputable section

variable {f : Chart 8} {δ β : ℝ}

theorem cancelled (w : Fin 8 → ℝ) (tie : ∀ i j, p 0 i = p 0 j → w i = w j) :
    ∑ i, q 0 i * w i = 0 := by
  have h₂ := tie 2 3 (by change v (-0) = v 0; simp)
  have h₄ := tie 4 3 (by change v 0 = v 0; rfl)
  have h₅ := tie 5 6 (by change -v (-0) = -v 0; simp)
  have h₇ := tie 7 6 (by change -v 0 = -v 0; rfl)
  simp only [Fin.sum_univ_succ]
  change (0:ℝ)^4*w 0 + (0^4*w 1 + (1*w 2 + (-2*w 3 + (1*w 4 +
    (1*w 5 + (-2*w 6 + (1*w 7 + 0))))))) = 0
  rw [h₂,h₄,h₅,h₇]
  ring

theorem collapsed (hf : Fixed f) (β : ℝ) (r : Row 8) :
    moment (p 0) (q 0) f β r 0 = 0 := by
  rw [RayShiftTransport.linear]
  apply cancelled
  exact fun _ _ eq => identical hf (e := Equiv.refl _) (fun _ => rfl) eq β r.1 r.2

theorem nil (hf : Fixed f) (r : Label 8) (sm : RayShiftFrame.Small β) :
    entry (p 0) (q 0) f β r 0 = 0 := by
  rcases r with k|r
  · change RayShiftAnchor.anchor (p 0) (q 0) f k 0 = 0
    rw [← RayShiftAnchor.vanish hf sm (collapsed hf β),(equilibrium 0).2,PiLp.zero_apply]
  exact collapsed hf β r

theorem pointwise (hf : Fixed f) (r : Label 8) :
    ∃ C > (0:ℝ), ∀ β, RayShiftFrame.Small β → ∀ t : ℝ, 0 < t → t ≤ 1 →
      |entry (p t) (q t) f β r 0| ≤ C*t^2 :=
  RayShiftEven.quadratic (g := fun z => entry (p z.2) (q z.2) f z.1 r 0)
    (fun _ sm => RayShiftSmooth.smooth hf sm r) (even hf r) (fun _ sm => nil hf r sm)

theorem uniform :
    ∃ C > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ f, Fits (p t) f 0 →
      ∀ β, RayShiftFrame.Small β → ∀ r, |entry (p t) (q t) f β r 0| ≤ C*t^2 := by
  classical
  choose B _ cap using fun i : {f : Chart 8 // Fixed f} × Label 8 =>
    pointwise i.1.property i.2
  obtain ⟨C,top⟩ := Finite.bddAbove_range B
  refine ⟨|C|+1,by positivity,?_⟩
  intro t pos one f h β sm r
  let i : {f : Chart 8 // Fixed f} × Label 8 := (⟨f,fitted h 0⟩,r)
  have lo := (top (Set.mem_range_self i)).trans (le_abs_self C)
  exact (cap i β sm t pos one).trans (mul_le_mul_of_nonneg_right
    (lo.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg t))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftOrder
