import Navier.FreeSurfaceResponseCurl.GraphFlux.FourierParseval

/-! Frequency restriction and the three-wave response catalogue. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux.Spectrum

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators Classical ComplexConjugate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Frequency restriction leaves the retained coefficients unchanged. -/
def restrict {R : Type*} [Semiring R] (a : AddMonoidAlgebra R Wavevector)
    (p : Wavevector → Prop) : AddMonoidAlgebra R Wavevector := by
  classical exact AddMonoidAlgebra.ofCoeff (a.coeff.filter p)

@[simp] theorem restrict_coeff {R : Type*} [Semiring R] (a : AddMonoidAlgebra R Wavevector)
    (p : Wavevector → Prop) (k : Wavevector) :
    restrict a p k = (if p k then a k else 0) := by
  classical
  rfl

theorem restrict_support (a : Spectrum) (p : Wavevector → Prop) :
    (restrict a p).support = a.support.filter p := by
  ext k
  change k ∈ (restrict a p).coeff.support ↔ _
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  change restrict a p k ≠ 0 ↔ a k ≠ 0 ∧ p k
  by_cases hk : p k <;> simp [hk]

theorem Hermitian.restrict {a : Spectrum} (ha : Hermitian a) (p : Wavevector → Prop)
    (symm : ∀ k, p (-k) ↔ p k) : Hermitian (restrict a p) := by
  classical
  rw [hermitian_iff] at ha ⊢
  intro k
  by_cases hk : p k <;> simp [hk, symm, ha]

theorem restrict_add_compl (a : Spectrum) (p : Wavevector → Prop) :
    restrict a p + restrict a (fun k => ¬ p k) = a := by
  classical
  apply AddMonoidAlgebra.ext
  intro k
  change restrict a p k + restrict a (fun k => ¬ p k) k = a k
  by_cases hk : p k <;> simp [hk]

theorem power_restrict_add_compl (a : Spectrum) (p : Wavevector → Prop) :
    power (restrict a p) + power (restrict a (fun k => ¬ p k)) = power a := by
  classical
  have sum_restrict (q : Wavevector → Prop) :
      power (restrict a q) = ∑ k ∈ a.support.filter q, Complex.normSq (a k) := by
    simp only [power, restrict_support, restrict_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (Finset.mem_filter.mp hk).2]
  rw [sum_restrict, sum_restrict, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : p k <;> simp [hk]

/-- A retained Fourier field is orthogonal to the complementary field in the
physical normalized mean. -/
theorem normalizedMean_restrict_compl (parameters : Parameters) {a test : Spectrum}
    (ha : Hermitian a) (htest : Hermitian test) (p : Wavevector → Prop)
    (symm : ∀ k, p (-k) ↔ p k) (retained : ∀ k, ¬ p k → test k = 0) :
    normalizedMean parameters (fun x =>
      physical parameters test x * physical parameters (restrict a (fun k => ¬ p k)) x) = 0 := by
  classical
  rw [normalizedMean_cross parameters htest (ha.restrict _ (fun k => not_congr (symm k)))]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : p k
  · simp [hk]
  · simp [retained k hk]

def InCatalogue (k : Wavevector) : Prop :=
  ∃ m : Fin 3, k = (responseBand.frequency m).wavevector ∨ k = -(responseBand.frequency m).wavevector

@[simp] theorem inCatalogue_neg (k : Wavevector) : InCatalogue (-k) ↔ InCatalogue k := by
  simp only [InCatalogue, neg_eq_iff_eq_neg, neg_neg, or_comm]

@[simp] theorem zero_not_inCatalogue : ¬ InCatalogue (0 : Wavevector) := by
  have nonzero (m : Fin 3) : (responseBand.frequency m).wavevector ≠ 0 := by
    intro hz
    exact responseBand.noOpposite m m (by simp [hz])
  rintro ⟨m, hm | hm⟩
  · exact nonzero m hm.symm
  · exact nonzero m (by simpa using (congrArg Neg.neg hm).symm)

def retained (a : Spectrum) : Spectrum := restrict a InCatalogue

def omitted {R : Type*} [Semiring R] (a : AddMonoidAlgebra R Wavevector) :
    AddMonoidAlgebra R Wavevector := restrict a (fun k => ¬ InCatalogue k)

@[simp] theorem omitted_zero (a : Spectrum) : omitted a 0 = a 0 := by
  simp [omitted]

theorem Hermitian.omitted {a : Spectrum} (ha : Hermitian a) : Hermitian (omitted a) :=
  ha.restrict _ fun k => not_congr (inCatalogue_neg k)

theorem physical_omitted (p : Parameters) (a : Spectrum) (x : Horizontal) :
    physical p (omitted a) x = physical p a x - physical p (retained a) x := by
  have same := congrArg (fun s => physical p s x) (restrict_add_compl a InCatalogue)
  change physical p (retained a + omitted a) x = _ at same
  rw [physical_add] at same
  linarith

end
end Navier.FreeSurfaceResponseCurl.GraphFlux.Spectrum
