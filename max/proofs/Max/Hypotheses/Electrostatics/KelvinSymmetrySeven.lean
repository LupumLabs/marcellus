import Max.Hypotheses.Electrostatics.CriticalValues
import Max.Hypotheses.Electrostatics.KelvinPairing
import Max.Hypotheses.Electrostatics.KelvinPartners
import Max.Hypotheses.Electrostatics.KelvinSymmetryScalar

/-! # Seven sites force a charged inversion center

The finite set of critical values supplies an infinite level. Its partner
at infinity identifies the center, and the same radius and potential
apply to every exceptional point.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open EuclideanGeometry
open scoped Classical

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {C : ℝ}

theorem paired_symmetry (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) (inf : Set.Infinite {x | Exceptional p q x ∧ potential p q x = C}) :
    ∃ k τ, SpherePairs p q C k τ := by
  obtain ⟨σ, inv, ne, law⟩ := graph_pairing size dim hp hq span nz inf
    (seven_paired size dim hp hq span nz inf)
  obtain ⟨x, hx, level⟩ := inf.nonempty
  obtain ⟨k, τ, _, _, H⟩ := sphere_pairs hq nz inv ne law hx level
  exact ⟨k, τ, H⟩

/-- The radius is the positive ratio of the center charge to the potential.
The three inverse pairs contribute one scalar term each. -/
theorem seven_symmetry (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x}) :
    ∃ (C : ℝ) (k : ι) (τ : ι → ι), C ≠ 0 ∧ SpherePairs p q C k τ ∧
      (∀ x, Exceptional p q x → potential p q x = C) ∧
      (∀ x, Exceptional p q x ↔
        dist x (p k) = q k / C ∧ SpherePairs.scalar p q k τ x = 0) ∧
      (∀ i, i ≠ k → p (τ i) = inversion (p k) (q k / C) (p i) ∧
        q (τ i) * dist (p i) (p k) = -q i * (q k / C) ∧ |q (τ i)| ≠ |q i|) := by
  obtain ⟨C, many⟩ := infinite_exceptional_level inf
  have nz : C ≠ 0 := by
    rintro rfl
    exact many (seven_zero_finite size dim hp hq span)
  obtain ⟨k, τ, H⟩ := paired_symmetry size dim hp hq span nz many
  refine ⟨C, k, τ, nz, H, fun _ => H.level size dim span hp hq,
    H.reduction size dim span hp hq, fun i hi => ?_⟩
  obtain ⟨inv, law, _⟩ := H.geometry size dim span hp hq i hi
  exact ⟨inv, law, H.unequal size dim span hp hq i hi⟩

theorem seven_equal_magnitudes_finite (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (same : ∀ i j, |q i| = |q j|) :
    {x | Exceptional p q x}.Finite := by
  by_contra inf
  obtain ⟨_, k, τ, _, _, _, _, geom⟩ := seven_symmetry size dim hp hq span inf
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, hi⟩ := exists_ne k
  exact (geom i hi).2.2 (same (τ i) i)

end Max.Hypotheses.Electrostatics.Kelvin
