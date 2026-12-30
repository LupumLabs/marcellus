import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Removable
import Max.Hypotheses.PolyMax.Annulus.Signs

/-! # From coordinate reflection to independence of all strengths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {s : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} {L : ℝ}
  {a b : Fin n → ℂ}

/-- An annular box at a single scale controls its inner polydisk. -/
theorem expand_box {R : ℝ} (g : ∀ a ∈ s, ∀ i, a i ≠ 0)
    (coord : ∀ a ∈ s, ∀ i, Reflected (fun z => f (slice a i z)) ∧
      ContinuousAt (fun z => f (slice a i z)) 1 ∧ ∀ᶠ z in cofinite, slice a i z ∈ s)
    (box : ∀ a ∈ s, (∀ i, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) → ‖f a‖ ≤ L)
    (hr : 0 < R) (t : Finset (Fin n)) :
    ∀ a ∈ s, (∀ i ∈ t, ‖a i‖ ≤ R) →
      (∀ i ∉ t, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) → ‖f a‖ ≤ L := by
  induction t using Finset.induction_on with
  | empty =>
    intro a ha _ out
    exact box _ ha (fun i => out i (notMem_empty _))
  | @insert i t hi ih =>
    intro a ha small out
    obtain ⟨h,atOne,valid⟩ := coord a ha i
    have hp := norm_pos_iff.mpr (g _ ha i)
    have le : ‖(1:ℂ)‖ ≤ R / ‖a i‖ := by
      rw [norm_one,le_div_iff₀ hp,one_mul]
      exact small _ (mem_insert_self ..)
    rw [← slice_one a i]
    refine h.inside (div_pos hr hp) ?_ one_ne_zero atOne le
    filter_upwards [valid] with z hz lo up
    apply ih _ hz
    · intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa only [slice,Function.update_of_ne ne] using small j (mem_insert_of_mem hj)
    intro j hj
    by_cases ne : j = i
    · subst j
      rw [slice,Function.update_self,norm_mul,mul_comm]
      rw [← mul_div_assoc,le_div_iff₀ hp] at up
      exact ⟨(div_le_iff₀ hp).mp lo,up⟩
    simpa only [slice,Function.update_of_ne ne] using out j (by simp [ne,hj])

/-- Once every single-coordinate residue vanishes, comparable strengths
control arbitrary strengths. A final affine line applies Liouville. -/
theorem parameter_independent
    (nz : ∀ a ∈ s, ∀ i, a i ≠ 0)
    (gen : ∀ x ∈ s, ∀ y, ∀ᶠ t : ℂ in cofinite, x + t • y ∈ s)
    (an : ∀ x y (t : ℂ), x + t • y ∈ s → AnalyticAt ℂ (fun u : ℂ => f (x + u • y)) t)
    (coord : ∀ a ∈ s, ∀ i, Reflected (fun z => f (slice a i z)) ∧
      ContinuousAt (fun z => f (slice a i z)) 1 ∧ ∀ᶠ z in cofinite, slice a i z ∈ s)
    (box : ∀ R : ℝ, 0 < R → ∀ a ∈ s, (∀ i, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) → ‖f a‖ ≤ L)
    (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have global (x) (hx : x ∈ s) : ‖f x‖ ≤ L := by
    have hR : 0 < ‖x‖ + 1 := by positivity
    apply expand_box nz coord (box _ hR) hR univ x hx
    · exact fun i _ => (norm_le_pi_norm x i).trans (by linarith)
    simp
  have h₀ : a + (0:ℂ) • (b-a) ∈ s := by simpa
  have h₁ : a + (1:ℂ) • (b-a) ∈ s := by simpa
  have good := gen a ha (b-a)
  have eq := bounded_constant (f := fun t : ℂ => f (a+t • (b-a)))
    (good.mono (an a (b-a))) (good.mono fun _ h => global _ h)
    (an _ _ _ h₀).continuousAt (an _ _ _ h₁).continuousAt
  simpa using eq

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
