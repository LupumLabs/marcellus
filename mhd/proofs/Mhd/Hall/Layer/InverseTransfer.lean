import Mhd.Hall.Layer.SpectralCut
import Mhd.Hall.Layer.Propagation

/-! Transfer only the low reference modes. No bound on the target form energy is needed. -/

noncomputable section

namespace Mhd.HallLayer.SpectralCut

open Propagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} {η r : ℝ}

/-- The operators act in the same mass space. They need not commute. -/
structure Comparison (A B : E →ₗ[ℂ] E) (η : ℝ) : Prop where
  reference : A.IsPositive
  target : B.IsPositive
  kernel : A.ker = B.ker
  nonneg : 0 ≤ η
  bound : ∀ z, ‖(inverse target - inverse reference) z‖ ≤ η * ‖z‖

namespace Comparison

theorem of_quadratic (hA : A.IsPositive) (hB : B.IsPositive) (same : A.ker = B.ker)
    (hη : 0 ≤ η)
    (bound : ∀ z, |(inner ℂ z ((inverse hB - inverse hA) z)).re| ≤ η * ‖z‖ ^ 2) :
    Comparison A B η :=
  ⟨hA, hB, same, hη, norm_of_quadratic ((inverse_symmetric hB).sub (inverse_symmetric hA))
    hη bound⟩

variable (h : Comparison A B η)

include h in
theorem trans {C : E →ₗ[ℂ] E} {δ : ℝ} (k : Comparison B C δ) :
    Comparison A C (η + δ) := by
  refine ⟨h.reference, k.target, h.kernel.trans k.kernel, add_nonneg h.nonneg k.nonneg, fun z ↦ ?_⟩
  rw [← sub_add_sub_cancel (inverse k.target) (inverse h.target) (inverse h.reference),
    LinearMap.add_apply, add_mul, add_comm (η * _)]
  exact (norm_add_le ..).trans (add_le_add (k.bound z) (h.bound z))

def lift (r : ℝ) : E →ₗ[ℂ] E :=
  low h.reference r + (inverse h.target - inverse h.reference).comp
    (A.comp (low h.reference r))

/-- The change of generator becomes an inverse defect on the squared reference operator. -/
def defect (r : ℝ) : E →ₗ[ℂ] E :=
  (inverse h.target - inverse h.reference).comp (A.comp (A.comp (low h.reference r)))

theorem intertwine (r : ℝ) (x : E) :
    h.lift r (A x) = B (h.lift r x) + h.defect r x := by
  simp only [lift, defect, LinearMap.add_apply, LinearMap.comp_apply, low_commute,
    transfer h.reference h.target h.kernel]

/-- Preserve norms of all linear images commuting with A along the reference orbit. -/
def Conserved (A : E →ₗ[ℂ] E) (x y : E) : Prop :=
  ∀ P : E →ₗ[ℂ] E, (∀ z, P (A z) = A (P z)) → ‖P y‖ = ‖P x‖

theorem estimates (hr : 0 < r) {x y : E} (keep : Conserved A x y) :
    ‖y - h.lift r y‖ ≤ (r⁻¹ + η * r) * √(energy A x) ∧
    ‖h.defect r y‖ ≤ η * r ^ 3 * √(energy A x) := by
  let P := low h.reference r
  have commute (z : E) : P (A z) = A (P z) := low_commute h.reference r z
  have tail : ‖y - P y‖ = ‖x - P x‖ :=
    keep (LinearMap.id - P) (fun z ↦ by simp [commute])
  have first : ‖A (P y)‖ = ‖A (P x)‖ :=
    keep (A.comp P) (fun z ↦ by simp [commute])
  have second : ‖A (A (P y))‖ = ‖A (A (P x))‖ :=
    keep (A.comp (A.comp P)) (fun z ↦ by simp [commute])
  obtain ⟨ht, hf, hs⟩ := cutoff h.reference hr x
  constructor
  · rw [lift, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← sub_sub,
      add_mul, mul_assoc]
    refine (norm_sub_le ..).trans (add_le_add (tail.trans_le ht) ?_)
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left (first.trans_le hf) h.nonneg)
  · rw [mul_assoc]
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left (second.trans_le hs) h.nonneg)

variable {g : ℝ} {u : ℝ → E} {s : ℕ → E}

theorem map_deriv (P : E →ₗ[ℂ] E) (hu : Flow A g u) (t : ℝ) :
    HasDerivAt (fun t ↦ P (u t)) ((Complex.I * (g : ℂ)) • P (A (u t))) t := by
  rw [← map_smul]
  exact (P.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)

theorem flow_conserved (hA : A.IsSymmetric) (hu : Flow A g u) (t : ℝ) :
    Conserved A (u 0) (u t) := by
  intro P commute
  have hp : Flow A g (fun s ↦ P (u s)) := fun s ↦ by
    simpa only [commute] using map_deriv P hu s
  exact hp.norm_eq hA t

omit [FiniteDimensional ℂ E] in
theorem schedule_conserved {d : ℕ → ℝ} (hA : A.IsSymmetric) (hs : Schedule A d s) (n : ℕ) :
    Conserved A (s 0) (s n) := by
  intro P commute
  have hp : Schedule A d (fun k ↦ P (s k)) := by
    intro k
    simpa only [map_sub, map_smul, commute, map_add] using congrArg P (hs k)
  exact hp.norm_eq hA n

omit [FiniteDimensional ℂ E] in
theorem steps_conserved (hA : A.IsSymmetric) (hs : Steps A g s) (n : ℕ) :
    Conserved A (s 0) (s n) :=
  schedule_conserved hA hs n

end Comparison

end Mhd.HallLayer.SpectralCut
