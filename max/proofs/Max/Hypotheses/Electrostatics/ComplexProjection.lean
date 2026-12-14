import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! # Projection of polynomial systems onto one coordinate

In finitely many variables over an algebraically closed field, polynomial
values on a common zero set subject to a nonvanishing condition form a
finite or cofinite set. Chevalley's theorem controls the image on prime
spectra. The Nullstellensatz recovers actual solutions in each fiber while
preserving the nonvanishing condition.
-/

namespace Max.Hypotheses.Electrostatics.ComplexProjection

open Polynomial PrimeSpectrum Topology

set_option autoImplicit false
noncomputable section

variable {K ι : Type*} [Field K]

private def point (z : K) : PrimeSpectrum K[X] :=
  ⟨RingHom.ker (evalRingHom z), RingHom.ker_isPrime _⟩

/-- A nonempty open set of field-valued points contains the complement of
the roots of a nonzero polynomial. The finite-or-cofinite conclusion is
preserved by the Boolean operations generating constructible sets. -/
private theorem dichotomy {U : Set (PrimeSpectrum K[X])} (h : IsConstructible U) :
    (point ⁻¹' U).Finite ∨ (point ⁻¹' U)ᶜ.Finite := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rcases Set.eq_empty_or_nonempty (point ⁻¹' U) with empty | ⟨z, hz⟩
    · exact .inl (empty ▸ Set.finite_empty)
    obtain ⟨_, ⟨p, rfl⟩, hp, sub⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := point z) hz hU
    have ne : p ≠ 0 := by
      rintro rfl
      exact (mem_basicOpen _ _).mp hp (Ideal.zero_mem _)
    right
    apply (finite_setOf_isRoot ne).subset
    intro t ht
    by_contra hn
    exact ht (sub ((mem_basicOpen p (point t)).mpr hn))
  | union s _ t _ hs ht =>
    rw [Set.preimage_union, Set.compl_union]
    rcases hs with hs | hs
    · exact ht.elim (fun h => .inl (hs.union h)) (fun h => .inr (h.subset Set.inter_subset_right))
    · exact .inr (hs.subset Set.inter_subset_left)
  | compl s _ hs =>
    rw [Set.preimage_compl, compl_compl]
    exact hs.symm

variable [Finite ι]

private theorem presentation (P : MvPolynomial ι K) :
    (aeval (R := K) P).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := C)
  have he : (aeval (R := K) P).toRingHom.comp C = algebraMap K (MvPolynomial ι K) :=
    RingHom.ext fun r => aeval_C P r
  rw [he, RingHom.finiteType_algebraMap]
  infer_instance

/-- Values of `P` on the common zeros of `F` where `D` is nonzero. -/
def values (F : Set (MvPolynomial ι K)) (D P : MvPolynomial ι K) : Set K :=
  {z | ∃ x : ι → K, (∀ f ∈ F, MvPolynomial.eval x f = 0) ∧
    MvPolynomial.eval x D ≠ 0 ∧ MvPolynomial.eval x P = z}

variable [IsAlgClosed K]

private theorem values_eq (F : Set (MvPolynomial ι K)) (D P : MvPolynomial ι K) :
    values F D P = point ⁻¹' (comap (aeval (R := K) P).toRingHom ''
      (zeroLocus F ∩ (basicOpen D : Set (PrimeSpectrum (MvPolynomial ι K))))) := by
  ext z
  constructor
  · rintro ⟨x, hx, hd, rfl⟩
    let J : PrimeSpectrum (MvPolynomial ι K) :=
      ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩
    refine ⟨J, ⟨(mem_zeroLocus _ _).mpr (fun f hf => hx f hf),
      (mem_basicOpen _ _).mpr hd⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext p
    change MvPolynomial.eval x (aeval P p) = 0 ↔ eval (MvPolynomial.eval x P) p = 0
    rw [← MvPolynomial.aeval_eq_eval, ← aeval_algHom_apply, coe_aeval_eq_eval]
  · rintro ⟨J, ⟨hF, hD⟩, eq⟩
    have hP : P - MvPolynomial.C z ∈ J.asIdeal := by
      have mem : X - C z ∈ (comap (aeval (R := K) P).toRingHom J).asIdeal := by
        rw [eq]
        change eval z (X - C z) = 0
        simp
      change aeval P (X - C z) ∈ J.asIdeal at mem
      simpa [MvPolynomial.algebraMap_eq] using mem
    have nd : D ∉ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K J.asIdeal) := by
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
      exact (mem_basicOpen _ _).mp hD
    rw [MvPolynomial.mem_vanishingIdeal_iff] at nd
    push Not at nd
    obtain ⟨x, hx, hd⟩ := nd
    have zero (f : MvPolynomial ι K) (hf : f ∈ J.asIdeal) : MvPolynomial.eval x f = 0 := by
      rw [← MvPolynomial.aeval_eq_eval]
      exact hx f hf
    refine ⟨x, fun f hf => zero f ((mem_zeroLocus _ _).mp hF hf), ?_, ?_⟩
    · rwa [MvPolynomial.aeval_eq_eval] at hd
    · simpa [sub_eq_zero] using zero _ hP

/-- One-variable projection with no smoothness or irreducibility hypothesis. -/
theorem finite_or_cofinite (F : Set (MvPolynomial ι K)) (D P : MvPolynomial ι K) :
    (values F D P).Finite ∨ (values F D P)ᶜ.Finite := by
  have closed : IsConstructible (zeroLocus F) := by
    rw [← zeroLocus_span, ← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing _)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  rw [values_eq]
  exact dichotomy (isConstructible_comap_image (presentation P)
    (closed.inter isConstructible_basicOpen))

theorem cofinite {F : Set (MvPolynomial ι K)} {D P : MvPolynomial ι K}
    (inf : (values F D P).Infinite) : (values F D P)ᶜ.Finite :=
  (finite_or_cofinite F D P).resolve_left inf

variable {κ : Type*}

/-- Values of `P / Q` with equations `F`, inequations `G` and nonzero denominator. -/
def ratioValues (F : Set (MvPolynomial ι K)) (G : κ → MvPolynomial ι K)
    (P Q : MvPolynomial ι K) : Set K :=
  {z | ∃ x : ι → K, (∀ f ∈ F, MvPolynomial.eval x f = 0) ∧
    (∀ i, MvPolynomial.eval x (G i) ≠ 0) ∧ MvPolynomial.eval x Q ≠ 0 ∧
    MvPolynomial.eval x P / MvPolynomial.eval x Q = z}

/-- Adjoin one coordinate for the quotient. The product inequation
simultaneously enforces every nonvanishing condition, including `Q ≠ 0`. -/
theorem ratio_finite_or_cofinite [Finite κ] (F : Set (MvPolynomial ι K))
    (G : κ → MvPolynomial ι K) (P Q : MvPolynomial ι K) :
    (ratioValues F G P Q).Finite ∨ (ratioValues F G P Q)ᶜ.Finite := by
  letI := Fintype.ofFinite κ
  let r := MvPolynomial.rename (R := K) (some : ι → Option ι)
  let T : MvPolynomial (Option ι) K := MvPolynomial.X none
  let H := insert (r P - T * r Q) (r '' F)
  let D := (∏ i, r (G i)) * r Q
  have eq : ratioValues F G P Q = values H D T := by
    ext z
    simp only [values, ratioValues, Set.mem_setOf_eq, H, D, T, r, Set.forall_mem_insert,
      Set.forall_mem_image, map_sub, map_mul, map_prod, MvPolynomial.eval_rename,
      MvPolynomial.eval_X, sub_eq_zero, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hf, hg, hq, hx⟩
      exact ⟨fun i => i.elim z x, ⟨(div_eq_iff hq).mp hx, hf⟩, ⟨hg, hq⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hf⟩, ⟨hg, hq⟩, rfl⟩
      exact ⟨x ∘ some, hf, hg, hq, (div_eq_iff hq).mpr hx⟩
  rw [eq]
  exact finite_or_cofinite H D T

theorem ratio_cofinite [Finite κ] {F : Set (MvPolynomial ι K)}
    {G : κ → MvPolynomial ι K} {P Q : MvPolynomial ι K}
    (inf : (ratioValues F G P Q).Infinite) : (ratioValues F G P Q)ᶜ.Finite :=
  (ratio_finite_or_cofinite F G P Q).resolve_left inf

end
end Max.Hypotheses.Electrostatics.ComplexProjection
