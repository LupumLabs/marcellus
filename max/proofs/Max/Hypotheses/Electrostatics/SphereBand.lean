import Max.Hypotheses.Electrostatics.SphereBandDensity
import Max.Hypotheses.Electrostatics.SphereProduct

/-! # A signed support bound from a consecutive vanishing band

Test the discrete rule on the reconstructed density times a square.
The density enters a second time under the integral, so no sign
assumption is needed. Only the first copy costs degree in the rule.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.Band

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*}

variable {ι : Type*} [Fintype ι] {p : ι → V} {w : ι → ℝ}

/-- Coincident nodes count once and cancel if their total weight is zero. -/
def support (p : ι → V) (w : ι → ℝ) : Finset V := by
  classical
  exact (Finset.univ.image p).filter fun x => (∑ i with p i = x, w i) ≠ 0

theorem support_card_le (p : ι → V) (w : ι → ℝ) : (support p w).card ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

theorem support_nonempty (inj : Function.Injective p) (ne : w ≠ 0) :
    (support p w).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  refine ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩⟩
  rw [Finset.sum_eq_single i]
  · exact hi
  · intro j hj h
    exact (h (inj (Finset.mem_filter.mp hj).2)).elim
  · simp

private theorem supported {g : V → ℝ} (zero : ∀ x ∈ support p w, g x = 0) :
    ∑ i, w i * g (p i) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_eq_zero
  intro x hx
  calc
    _ = ∑ i with p i = x, w i * g x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by
      rw [← Finset.sum_mul]
      by_cases h : (∑ i with p i = x, w i) = 0
      · rw [h, zero_mul]
      · rw [zero x (Finset.mem_filter.mpr ⟨hx, h⟩), mul_zero]

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {L D : ℕ}

/-- Every polynomial through degree k is determined by the active sites.
The low moments below the band can be arbitrary. -/
theorem unisolvent (dim : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (mass : ∑ i, w i ≠ 0) (band : Vanishes p w L D) {k : ℕ} (budget : L + 2*k ≤ D) :
    Unisolvent (fun x : support p w => x.val) k := by
  obtain ⟨a, ha, rule⟩ := density dim unit band
  have active : ¬ ∀ x, ‖x‖ = 1 → a x = 0 := by
    intro zero
    have eq := rule _ (const_mem 1)
    apply mass
    simpa [pair, show (fun x : Metric.sphere (0 : V) 1 => a x.val) = fun _ => 0 from
      funext fun x => zero x.val (by simp)] using eq
  intro f hf hz
  let g := a * f ^ 2
  have hg : g ∈ space V D := mono (by omega) (mul_mem ha (pow_mem hf 2))
  have sample : ∑ i, w i * g (p i) = 0 := by
    apply supported
    intro x hx
    have z : f x = 0 := hz ⟨x, hx⟩
    simp [g, z]
  have integral : (⨍ x, (a * f) x.val ^ 2 ∂(volume : Measure V).toSphere) = 0 := by
    rw [rule g hg, pair] at sample
    convert! sample using 1
    congr 1
    ext x
    simp only [g, Pi.mul_apply, Pi.pow_apply]
    ring
  have zero := square_detects (mul_mem ha hf) integral
  exact (product_zero dim ha hf (fun x hx => zero ⟨x, hx⟩)).resolve_left active

theorem support_bound (dim : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (mass : ∑ i, w i ≠ 0) (band : Vanishes p w L D) (le : L ≤ D) :
    ((D - L) / 2 + 1) ^ 2 ≤ (support p w).card := by
  have grid := unisolvent dim unit mass band (k := (D-L)/2) (by omega)
  have onSphere (x : support p w) : ‖x.val‖ = 1 := by
    classical
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp x.property).1
    exact hi ▸ unit i
  simpa only [Fintype.card_coe] using grid.card_bound onSphere dim

/-- Dropping the total mass condition would admit cancellation of every
layer at a repeated node with two nonzero weights and empty support. -/
theorem cancellation (x : V) (L D : ℕ) :
    let p : Bool → V := fun _ => x
    let w : Bool → ℝ := fun i => if i then 1 else -1
    (∀ i, w i ≠ 0) ∧ Vanishes p w L D ∧ support p w = ∅ := by
  classical
  dsimp only
  refine ⟨by simp, fun _ _ _ f _ => ?_, ?_⟩
  · simp
  · simp [support]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.Band
