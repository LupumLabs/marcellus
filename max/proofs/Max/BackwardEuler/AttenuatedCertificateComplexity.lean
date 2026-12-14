import Max.BackwardEuler.AttenuatedOrbitEnvelope
import Max.BackwardEuler.AttenuatedPolygonCertificateExamples
import Max.BackwardEuler.AttenuatedQuadraticTangentConverse

/-! # The stochastic order bounds the optimal explicit quadratic count -/

namespace Max.AttenuatedCertificateComplexity

open NeutralQuadraticEnvelope (State Label generator energy)
open AttenuatedQuadraticTangent (Certificate anchored_cloud_of_stochastic_eigenvalue)
open AttenuatedOrbitEnvelope (rowFamily row_family_nonnegative row_family_certificate)
open scoped Classical

set_option autoImplicit false

/-- The real stochastic witness gives one phase, both labels, and one physical piece
beyond the rows of the scaled eigenvector. -/
theorem one_phase_of_stochastic {I : Type*} [Fintype I] [Nonempty I] {ρ Γ : ℝ}
    (damped : |ρ| ≤ 1) (comparison : 17/16 ≤ Γ) (Q : Matrix I I ℝ)
    (stochastic : Q ∈ Matrix.colStochastic ℝ I)
    (eigen : Module.End.HasEigenvalue (Q.map Complex.ofRealHom).vecMulLinear
      ((ρ : ℂ) * star (generator : ℂ))) :
    Nonempty (Certificate (fun _ : Unit => Option I) ρ Γ) := by
  obtain ⟨rows, ⟨i, anchor⟩, radius, maps⟩ :=
    anchored_cloud_of_stochastic_eigenvalue Q stochastic eigen
  have anchorMem : (1/4 : ℂ) ∈ convexHull ℝ (Set.range rows) :=
    subset_convexHull ℝ _ ⟨i, anchor⟩
  have checked := row_family_certificate rows damped radius anchorMem maps
  refine ⟨{
    pieces := fun _ => rowFamily rows
    nonneg := fun _ => row_family_nonnegative rows
    edge := fun _ _ _ => True
    covers := fun _ _ => ⟨(), trivial⟩
    lower := fun _ x => (checked.1 x).1
    upper := fun _ x => (checked.1 x).2.trans (mul_le_mul_of_nonneg_right comparison ?_)
    descent := fun {_ l _} _ x => checked.2 l x }⟩
  unfold energy
  positivity

/-- Given a least-order stochastic realization, every finite causal graph needs
at least that many piece occurrences. One phase uses the order plus one. -/
theorem stochastic_order_sandwich {I : Type} [Fintype I] [Nonempty I] {ρ Γ : ℝ}
    (damped : |ρ| ≤ 1) (comparison : 17/16 ≤ Γ) (Q : Matrix I I ℝ)
    (stochastic : Q ∈ Matrix.colStochastic ℝ I)
    (eigen : Module.End.HasEigenvalue (Q.map Complex.ofRealHom).vecMulLinear
      ((ρ : ℂ) * star (generator : ℂ)))
    (minimal : ∀ (J : Type) [Fintype J] [Nonempty J] (P : Matrix J J ℝ),
      P ∈ Matrix.colStochastic ℝ J →
      Module.End.HasEigenvalue (P.map Complex.ofRealHom).vecMulLinear
        ((ρ : ℂ) * star (generator : ℂ)) →
      Fintype.card I ≤ Fintype.card J) :
    (∀ (V : Type) (pieces : V → Type) [Fintype V] [Nonempty V]
      [∀ v, Fintype (pieces v)] [∀ v, Nonempty (pieces v)],
      Certificate pieces ρ Γ → Fintype.card I ≤ Fintype.card (Σ v, pieces v)) ∧
    Nonempty (Certificate (fun _ : Unit => Option I) ρ Γ) ∧
    Fintype.card (Σ _ : Unit, Option I) = Fintype.card I + 1 := by
  refine ⟨?_, one_phase_of_stochastic damped comparison Q stochastic eigen, by simp⟩
  intro V pieces _ _ _ _ c
  letI : Nonempty (Σ v, pieces v) := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨i⟩ := (inferInstance : Nonempty (pieces v))
    exact ⟨⟨v, i⟩⟩
  obtain ⟨P, positive, hasEigen⟩ := c.stochastic_eigenvalue
  exact minimal (Σ v, pieces v) P positive hasEigen

/-- The directly replayed four-piece witness is a strict majorant at a rational input. -/
theorem half_triangle_strict_majorant :
    let x : State := (⟨0, 1/4⟩, 1)
    AttenuatedPolygonCertificate.Examples.triangle.accepts AttenuatedPolygonCertificate.Examples.budget 1 = true ∧
      AttenuatedPolygonCertificate.Examples.triangle.pieceCount = 4 ∧
      AttenuatedOrbitEnvelope.prefixValue (1/2) 4 x <
        AttenuatedPolygonCertificate.envelope AttenuatedPolygonCertificate.Examples.triangle x := by
  open AttenuatedPolygonCertificate in
  open AttenuatedPolygonCertificate.Examples in
  refine ⟨triangle_accepted, triangle_four_pieces, ?_⟩
  let x : State := (⟨0, 1/4⟩, 1)
  let i : Fin triangle.coordinates.size := ⟨1, by simp [triangle]⟩
  have pieceValue : AttenuatedPolygonCertificate.piece triangle (some i) x =
      AttenuatedRotationReset.rowValue ⟨-33/260, 14/65⟩ x ^ 2 := by
    norm_num [AttenuatedPolygonCertificate.piece, AttenuatedPolygonCertificate.form, triangle,
      AttenuatedPolygonCertificate.Candidate.coordinates, AttenuatedPolygonCertificate.EncodedRat.value,
      i, x, AttenuatedRotationReset.rowValue, Complex.star_def, Complex.mul_re]
  have stored := RemeshingQuadraticEnvelope.piece_le_maxValue
    (AttenuatedPolygonCertificate.piece triangle) x (some i)
  rw [pieceValue] at stored
  exact AttenuatedOrbitEnvelope.triangle_strict_outer_control.trans_le stored

end Max.AttenuatedCertificateComplexity

/-- info: 'Max.AttenuatedCertificateComplexity.stochastic_order_sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedCertificateComplexity.stochastic_order_sandwich

/-- info: 'Max.AttenuatedCertificateComplexity.half_triangle_strict_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedCertificateComplexity.half_triangle_strict_majorant
