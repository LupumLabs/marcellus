import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Approximate

/-! # Robust detection on small parallel squares -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v w u : Space} {k : ℕ} {p : Series}
  {P : MvPolynomial (Fin 3) ℝ} {r : ℝ}

private theorem observed {J : Type*} [Fintype J] {z : J → ℝ × ℝ}
    (unit : ∀ j, ‖z j‖ ≤ 1) (b : Space)
    (series : ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 → ∀ b, HasSum
      (fun n => (r : ℂ) ^ n * sample p n v w u r b z) (profile f x v w u r b z))
    (c : J → ℂ) (a d : ℕ) :
    HasSum (fun n => (r : ℂ) ^ n * shift (atoms z c) a d (sample p n v w u r b))
      (∑ j, c j * profile f x v w u r b (z j) * mon a d (z j)) := by
  have each (j : J) := ((series _ (unit j) b).mul_left (mon a d (z j))).mul_left (c j)
  have hs := hasSum_sum (s := univ) (fun j _ => each j)
  change HasSum (fun n => (r : ℂ) ^ n * ∑ j, c j * (mon a d (z j) * sample p n v w u r b (z j))) _
  simpa only [mul_sum, mul_assoc, mul_left_comm, mul_comm] using hs

theorem detection.{a} (h : Principal f x H k) (hp : HasFPowerSeriesAt f p x)
    (pot : PrincipalPotential H k P) (plane : HarmonicForm.Transverse P v w) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ u : Space, ‖u‖ ≤ 1 →
      Detects.{a} (profile f x v w u r v) (profile f x v w u r w) k := by
  obtain ⟨A, B, model⟩ := model h.pos pot plane
  obtain ⟨ε, he, W, dim, stable⟩ := model.toLeadingPair.stable
  have fst (u : Space) : sample p k v w u 0 v = fun z => value k A z.1 z.2 := by
    funext z
    simp [sample, planePoint, model.fst, (terms h hp).2]
  have snd (u : Space) : sample p k v w u 0 w = fun z => value k B z.1 z.2 := by
    funext z
    simp [sample, planePoint, model.snd, (terms h hp).2]
  filter_upwards [self_mem_nhdsWithin, approximate h hp v w v he, approximate h hp v w w he,
    profile_sum hp v w] with r hr left right series
  change 0 < r at hr
  intro u hu
  refine ⟨r ^ k * (ε / 2), W, by positivity, dim, ?_⟩
  intro J _ z unit c test small
  refine stable _ ⟨⟨_, atoms_bound unit c⟩, ?_⟩ test
  intro M hm bound
  have shiftBound (a b i j : ℕ) : ‖shift (atoms z c) a b (mon i j)‖ ≤ M := by
    rw [shift_mon]
    exact bound _ _
  obtain ⟨sv, sw⟩ := small M hm bound
  constructor
  · intro a b
    have le := left u hu _ M hm (shiftBound a b) _ (sv a b) (observed unit v (series u hu) c a b)
    rw [fst, shift_value] at le
    exact le
  · intro a b
    have le := right u hu _ M hm (shiftBound a b) _ (sw a b) (observed unit w (series u hu) c a b)
    rw [snd, shift_value] at le
    exact le

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
