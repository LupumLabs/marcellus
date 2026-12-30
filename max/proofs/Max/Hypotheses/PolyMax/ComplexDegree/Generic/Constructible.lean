import Max.Hypotheses.Electrostatics.ComplexProjection
import Max.Hypotheses.PolyMax.ComplexRoots.Basic

/-! # Generic constancy of a constructible condition on coefficient space -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

open PrimeSpectrum

variable {ι : Type}

/-- A polynomial exceptional set captures every change of truth
value. No degree estimate for this auxiliary polynomial is needed. -/
def Stable (P : Vec ι → Prop) : Prop :=
  ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ ∀ a b, MvPolynomial.eval a D ≠ 0 →
    MvPolynomial.eval b D ≠ 0 → (P a ↔ P b)

namespace Stable

variable {P Q : Vec ι → Prop}

theorem or (h : Stable P) (k : Stable Q) : Stable (fun x => P x ∨ Q x) := by
  obtain ⟨D,d,left⟩ := h
  obtain ⟨E,e,right⟩ := k
  refine ⟨D * E, mul_ne_zero d e, fun a b ha hb => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha hb
  exact or_congr (left a b ha.1 hb.1) (right a b ha.2 hb.2)

theorem not (h : Stable P) : Stable (fun x => ¬ P x) := by
  obtain ⟨D,d,eq⟩ := h
  exact ⟨D,d,fun a b ha hb => not_congr (eq a b ha hb)⟩

theorem and (h : Stable P) (k : Stable Q) : Stable (fun x => P x ∧ Q x) := by
  obtain ⟨D,d,left⟩ := h
  obtain ⟨E,e,right⟩ := k
  refine ⟨D * E, mul_ne_zero d e, fun a b ha hb => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha hb
  exact and_congr (left a b ha.1 hb.1) (right a b ha.2 hb.2)

theorem congr (h : Stable P) (eq : ∀ a, P a ↔ Q a) : Stable Q := by
  rwa [← funext (fun a => propext (eq a))]

def point (a : Vec ι) : PrimeSpectrum (MvPolynomial ι ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval a),RingHom.ker_isPrime _⟩

theorem constructible {U : Set (PrimeSpectrum (MvPolynomial ι ℂ))}
    (h : IsConstructible U) : Stable (fun a => point a ∈ U) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U op _ =>
    by_cases empty : ∀ a, point a ∉ U
    · exact ⟨1,one_ne_zero,fun a b _ _ => iff_of_false (empty a) (empty b)⟩
    push Not at empty
    obtain ⟨a,ha⟩ := empty
    obtain ⟨_,⟨D,rfl⟩,mem,sub⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := point a) ha op
    have ne : D ≠ 0 := by
      rintro rfl
      exact (mem_basicOpen _ _).mp mem (Ideal.zero_mem _)
    exact ⟨D,ne,fun x y hx hy => iff_of_true
      (sub ((mem_basicOpen _ _).mpr hx)) (sub ((mem_basicOpen _ _).mpr hy))⟩
  | union s _ t _ hs ht => exact hs.or ht
  | compl s _ hs => exact hs.not

end Stable
end
end Max.Hypotheses.PolyMax.ComplexDegree
