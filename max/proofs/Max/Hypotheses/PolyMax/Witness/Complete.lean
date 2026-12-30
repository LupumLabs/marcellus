import Max.Hypotheses.PolyMax.Witness.Exact
import Max.Hypotheses.PolyMax.Discrete.Basic

/-! # Rational certificates around arbitrary regular roots

The real tests pass with strict margins at exact inverses and small
positive radii. Approximate the finitely many parameters simultaneously.
-/

namespace Max.Hypotheses.PolyMax.Witness

open Electrostatics Lift Filter Topology

set_option autoImplicit false
noncomputable section

private theorem approximate (x : ℝ) :
    ∃ f : ℕ → ℚ, Tendsto (fun n => (f n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨g,hg,lim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose f eq using hg
  exact ⟨f,by simpa only [eq] using! lim⟩

private theorem approximate_box {σ : Type*} (B : Box σ ℝ) :
    ∃ C : ℕ → Box σ ℚ,
      Tendsto (fun n => (C n).real.center) atTop (𝓝 B.center) ∧
      Tendsto (fun n => (C n).real.radius) atTop (𝓝 B.radius) ∧
      Tendsto (fun n => (C n).real.left) atTop (𝓝 B.left) := by
  choose f hf using approximate
  refine ⟨fun n => ⟨fun i => f (B.center i) n, f B.radius n, fun i j => f (B.left i j) n⟩,
    tendsto_pi_nhds.mpr fun i => hf _,hf _,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr ?_⟩
  exact fun j => hf _

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Finite J]

private theorem approximate_family {p : ι → Fin 3 → ℝ} {q : ι → ℝ}
    {B : J → Box (Coord ι) ℝ} (pass : ∀ j, Passes p q (B j))
    (sep : Pairwise fun j k => Apart (B j) (B k)) :
    ∃ boxes : J → Box (Coord ι) ℚ, (∀ j, Passes p q (boxes j).real) ∧
      Pairwise fun j k => Apart (boxes j) (boxes k) := by
  choose C hx hr hL using fun j => approximate_box (B j)
  have tests : ∀ᶠ n in atTop, ∀ j, Passes p q (C j n).real :=
    eventually_all.mpr fun j => (pass j).eventually (C := fun n => (C j n).real)
      (hx j) (hr j) (hL j)
  have gaps : ∀ᶠ n in atTop, ∀ j k, j ≠ k → Apart (C j n) (C k n) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases e : j = k
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have h := (sep e).eventually (U := fun n => (C j n).real) (V := fun n => (C k n).real)
      (hx j) (hx k) (hr j) (hr k)
    exact h.mono fun _ gap _ => (apart_real _ _).mp gap
  obtain ⟨n,good,apart⟩ := (tests.and gaps).exists
  exact ⟨fun j => C j n,good,fun _ _ e => apart _ _ e⟩

/-- Every finite family of distinct regular roots at integer input data
can be witnessed using only rational arithmetic. -/
theorem complete {p : ι → Fin 3 → ℤ} {q : ι → ℤ} {x : J → Space}
    (inj : Function.Injective x)
    (reg : ∀ j, Nondegenerate (latticeSite ∘ p) (fun i => (q i : ℝ)) (x j)) :
    ∃ boxes : J → Box (Coord ι) ℚ,
      (∀ j, Passes (fun i k => (p i k : ℚ)) (fun i => (q i : ℚ)) (boxes j)) ∧
      Pairwise fun j k => Apart (boxes j) (boxes k) := by
  obtain ⟨_,pass,sep⟩ := real_boxes inj reg
  obtain ⟨boxes,good,apart⟩ := approximate_family pass sep
  refine ⟨boxes,fun j => (passes_real _ _ _).mp ?_,apart⟩
  simpa [latticeSite] using! good j

end
end Max.Hypotheses.PolyMax.Witness
