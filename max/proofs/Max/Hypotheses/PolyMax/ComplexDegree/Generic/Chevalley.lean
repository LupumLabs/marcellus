import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Constructible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Projection of jointly polynomial systems in any number of parameters -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open ComplexRoots Topology

set_option autoImplicit false
noncomputable section

namespace Stable

open PrimeSpectrum

variable {ι κ σ : Type} [Finite ι] [Finite κ]

private theorem presentation (a : ι → κ) :
    (MvPolynomial.rename (R := ℂ) a).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C)
  have eq : (MvPolynomial.rename (R := ℂ) a).toRingHom.comp MvPolynomial.C =
      algebraMap ℂ (MvPolynomial κ ℂ) :=
    RingHom.ext fun r => MvPolynomial.rename_C a r
  rw [eq,RingHom.finiteType_algebraMap]
  infer_instance

omit [Finite ι] in
/-- Recover field-valued lifts from prime ideals in a projected fiber. -/
private theorem image (F : Set (MvPolynomial κ ℂ)) (a : ι → κ) (u : Vec ι) :
    point u ∈ (comap (MvPolynomial.rename (R := ℂ) a).toRingHom '' zeroLocus F) ↔
      ∃ z : Vec κ, (∀ f ∈ F, MvPolynomial.eval z f = 0) ∧ z ∘ a = u := by
  constructor
  · rintro ⟨J,hJ,eq⟩
    have no : (1 : MvPolynomial κ ℂ) ∉
        MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J.asIdeal) := by
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
      exact fun e => J.isPrime.ne_top (J.asIdeal.eq_top_iff_one.mpr e)
    rw [MvPolynomial.mem_vanishingIdeal_iff] at no
    push Not at no
    obtain ⟨z,hz,_⟩ := no
    have van (f : MvPolynomial κ ℂ) (hf : f ∈ J.asIdeal) : MvPolynomial.eval z f = 0 := by
      rw [← MvPolynomial.aeval_eq_eval]
      exact hz f hf
    refine ⟨z,fun f hf => van f ((mem_zeroLocus _ _).mp hJ hf),?_⟩
    funext i
    have h : MvPolynomial.X i - MvPolynomial.C (u i) ∈
        (comap (MvPolynomial.rename (R := ℂ) a).toRingHom J).asIdeal := by
      rw [eq]
      change MvPolynomial.eval u _ = 0
      simp
    change MvPolynomial.rename a (MvPolynomial.X i - MvPolynomial.C (u i)) ∈ J.asIdeal at h
    simpa [MvPolynomial.eval_rename,sub_eq_zero] using van _ h
  · rintro ⟨z,van,rfl⟩
    refine ⟨point z, (mem_zeroLocus _ _).mpr (fun f hf => van f hf),?_⟩
    apply PrimeSpectrum.ext
    ext f
    change MvPolynomial.eval z (MvPolynomial.rename a f) = 0 ↔ MvPolynomial.eval (z ∘ a) f = 0
    rw [MvPolynomial.eval_rename]

/-- Project any family of polynomial equations, with no restriction
on the number or dimension of the fibers. -/
theorem projection (a : ι → κ) {f : σ → Vec κ → ℂ} (pol : ∀ i, CPoly (f i)) :
    Stable (fun u => ∃ z, (∀ i, f i z = 0) ∧ z ∘ a = u) := by
  choose P hp using fun i => (pol i).realize
  have cls : IsConstructible (zeroLocus (Set.range P)) := by
    rw [← zeroLocus_span, ← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing _)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  apply (constructible (isConstructible_comap_image (presentation a) cls)).congr
  intro u
  simp only [image, Set.forall_mem_range, hp]

end Stable

end
end Max.Hypotheses.PolyMax.ComplexDegree
