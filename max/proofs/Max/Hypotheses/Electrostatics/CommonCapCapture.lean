import Max.Hypotheses.Electrostatics.CommonCap
import Max.Hypotheses.Electrostatics.KernelLatitude
import Max.Hypotheses.Electrostatics.PairBlockCapture

/-! # The captured pair block as a common-cap exclusion test -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap

open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {r b : ℝ}

open Aeneas Aeneas.Std Result MaxPairBlockSource.quadratic in
/-- The caller supplies the three entries in the same positive unit.
False includes contact and asserts feasibility only for the projected two rows. -/
theorem captured_iff {a d c : I64} {u : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b) (unit : 0 < u)
    (ha : 3*r = a.val*u) (hd : 3*r*b = d.val*u) (hc : r-2*b = c.val*u) :
    is_pd_2x2_i64 a d c = ok true ↔ ¬ ∃ l, Rule r b l := by
  rw [← block_iff hr hu hb]
  exact Max.Hypotheses.Electrostatics.Balanced.Fiber.block_iff
    (M := ⟨3*r, 3*r*b, r-2*b⟩) unit ha hd hc

private theorem collect {α : Type*} (s : Finset α) (p : α → Atom ℝ) :
    ∃ l : List (Atom ℝ), (∀ a ∈ l, ∃ i, a = p i) ∧
      ∀ f, moment f l = ∑ i ∈ s, (p i).weight * f (p i).radius (p i).height := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [moment]⟩
  | @insert i s hi ih =>
    obtain ⟨l, mem, eq⟩ := ih
    refine ⟨p i :: l, ?_, fun f => ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨i, rfl⟩
      · exact mem a h
    · rw [moment, eq, sum_insert hi]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ} {D : ℕ}

/-- Only the forward direction needs spherical harmonic input. -/
theorem project (mom : TwoRadius x y w v r D) (dim : Module.finrank ℝ V = 3)
    (budget : 2 ≤ D) (pole : UnitNode V)
    (outer : ∀ i, 0 < w i → ⟪pole.val,(x i).val⟫ ≤ b)
    (inner : ∀ i, 0 < v i → ⟪pole.val,(y i).val⟫ ≤ b) :
    ∃ l, Rule r b l ∧ (3 ≤ D → moment third l = 0) := by
  let p : κ ⊕ ι → Atom ℝ := Sum.elim
    (fun i => ⟨w i, 1, ⟪pole.val,(x i).val⟫⟩)
    (fun i => ⟨v i, r, ⟪pole.val,(y i).val⟫⟩)
  obtain ⟨l, mem, eq⟩ := collect univ p
  have lo (z : UnitNode V) : -1 ≤ ⟪pole.val,z.val⟫ :=
    (abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (by rw [pole.property, z.property, one_mul] : ‖pole.val‖ * ‖z.val‖ ≤ 1))).1
  have row (j : ℕ) (hj : j < D) (f : ℝ → ℝ)
      (hf : Band.Layer j (fun z => f ⟪pole.val,z⟫)) :
      moment (fun s t => s^(j+1)*f t) l = 0 := by
    rw [eq, Fintype.sum_sum_type]
    change (∑ i, w i * ((1:ℝ)^(j+1) * f ⟪pole.val,(x i).val⟫)) +
      (∑ i, v i * (r^(j+1) * f ⟪pole.val,(y i).val⟫)) = 0
    simp only [one_pow, one_mul]
    have pull (i : ι) : v i * (r^(j+1) * f ⟪pole.val,(y i).val⟫) =
        r^(j+1) * (v i * f ⟪pole.val,(y i).val⟫) := mul_left_comm _ _ _
    simp only [pull, ← mul_sum]
    exact mom.balance j hj _ hf
  refine ⟨l, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := mem a ha
    cases i with
    | inl i => exact mom.outer i
    | inr i => exact mom.inner i
  · intro a ha hw
    obtain ⟨i, rfl⟩ := mem a ha
    cases i with
    | inl i => exact ⟨Or.inl rfl, lo (x i), outer i hw⟩
    | inr i => exact ⟨Or.inr rfl, lo (y i), inner i hw⟩
  · rw [eq, Fintype.sum_sum_type]
    change (∑ i, w i * 1) + (∑ i, v i * 1) = 1
    simpa only [mul_one] using mom.mass
  · change moment (fun s t => s*t) l = 0
    simpa only [Nat.zero_add, pow_one, id_eq] using row 0 (by omega) id (Latitude.one dim pole)
  · exact row 1 (by omega) (fun t => 3*t^2-1) (Latitude.two dim pole)
  · intro h
    exact row 2 (by omega) (fun t => 5*t^3-3*t) (Latitude.three dim pole)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap
