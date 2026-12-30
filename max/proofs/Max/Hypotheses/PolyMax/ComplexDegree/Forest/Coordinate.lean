import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Zero

/-! # Coordinate bounds for traces with prescribed parity -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

variable {n D k : ℕ} {p : Fin n → Space} {h : Bounded (Lift.system p) D}
  {a : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} {C : ℝ}

theorem slice_regular (a : Fin n → ℂ) (i j : Fin n) (t : ℂ) :
    AnalyticAt ℂ (fun w => slice a i w j) t := by
  by_cases ne : j = i
  · subst j; simp only [slice,Function.update_self]
    exact analyticAt_const.mul analyticAt_id
  simp only [slice,Function.update_of_ne ne]
  exact analyticAt_const

private theorem slice_mass (a : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    (∏ j, ‖slice a i t j‖) = (∏ j, ‖a j‖) * ‖t‖ := by
  have same : (∏ j ∈ univ.erase i, ‖slice a i t j‖) =
      ∏ j ∈ univ.erase i, ‖a j‖ := by
    exact prod_congr rfl fun j hj => by simp [slice,(mem_erase.mp hj).1]
  rw [← mul_prod_erase _ _ (mem_univ i),same,← mul_prod_erase _ (fun j => ‖a j‖) (mem_univ i)]
  simp only [slice,Function.update_self,norm_mul]
  ring

private theorem slice_bound (ha : ∀ j, a j ≠ 0) (i : Fin n) (t : ℂ)
    (le : ‖f (slice a i t)‖^2 * (∏ j, ‖slice a i t j‖)^3 ≤ C * ‖slice a i t‖^k) :
    ‖f (slice a i t) * t^2‖^2 ≤ C * ‖slice a i t‖^k / (∏ j, ‖a j‖)^3 * ‖t‖ := by
  have pos := prod_pos (s := univ) (fun j _ => norm_pos_iff.mpr (ha j))
  rw [slice_mass] at le
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos pos _),norm_mul,norm_pow]
  exact (show (‖f (slice a i t)‖ * ‖t‖^2)^2 * (∏ j, ‖a j‖)^3 =
    (‖f (slice a i t)‖^2 * ((∏ j, ‖a j‖) * ‖t‖)^3) * ‖t‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right le (norm_nonneg t))

theorem zero_of_parity (ha : a ∈ locus h)
    (an : ∀ b i t, slice b i t ∈ locus h →
      AnalyticAt ℂ (fun w => f (slice b i w)) t)
    (even : ∀ b ∈ locus h, ∀ i, f (Path.flip (switch i) b) = f b)
    (hc : 0 ≤ C) (low : k < 3*n)
    (growth : ∀ b ∈ locus h, ‖f b‖^2 * (∏ j, ‖b j‖)^3 ≤ C * ‖b‖^k) :
    f a = 0 := by
  refine zero_of_growth (fun _ hb => hb.2) ?_ hc low growth ha
  intro b hb i
  have atOne : slice b i 1 ∈ locus h := by rwa [slice_one]
  have gen : ∀ᶠ t in cofinite, slice b i t ∈ locus h := by
    filter_upwards [Bounded.generic atOne.1 (Lift.vary p b i),
      eventually_cofinite_ne (0:ℂ)] with t ht nt
    refine ⟨ht,fun j => ?_⟩
    by_cases ne : j = i
    · subst j; simp [slice,hb.2,nt]
    simp [slice,ne,hb.2]
  have cs : Continuous (slice b i) := continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun t => (slice_regular _ _ j t).continuousAt
  refine ⟨reflected_of_even (A := fun t => C * ‖slice b i t‖^k / (∏ j, ‖b j‖)^3)
    (gen.mono (an b i)) ?_ (by fun_prop) ?_,(an _ _ _ atOne).continuousAt,gen⟩
  · filter_upwards [gen] with t ht
    have flip : slice b i (-t) = Path.flip (switch i) (slice b i t) := by
      funext j
      by_cases ne : j = i
      · subst j; simp [Path.flip,switch,slice]
      simp [Path.flip,switch,slice,ne]
    rw [flip,even _ ht]
  filter_upwards [gen] with t ht
  exact slice_bound hb.2 i t (growth _ ht)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
