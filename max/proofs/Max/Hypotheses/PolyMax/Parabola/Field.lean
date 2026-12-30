import Max.Hypotheses.PolyMax.Parabola.Quartic
import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Projective.Phase.Support

/-! # The three moment equations off the plane of the sites -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Projective.Moments Challenge Finset

variable {n : ℕ} {t c : Fin n → ℝ} {x : Space}

theorem sites_zero (t v : Fin n → ℝ) :
    ∑ i, v i • site (t i) = 0 ↔
      ∑ i, v i * t i = 0 ∧ ∑ i, v i * t i^2 = 0 := by
  constructor
  · intro h
    have eq (k : Fin 3) := congrArg (fun z : Space => z k) h
    exact ⟨by simpa [site,WithLp.ofLp_sum] using eq 0,
      by simpa [site,WithLp.ofLp_sum] using eq 1⟩
  rintro ⟨h₁,h₂⟩
  ext k
  fin_cases k <;> simp [site,WithLp.ofLp_sum,h₁,h₂,Matrix.cons_val_two]

/-- The height equation forces vanishing mass. -/
theorem mass_zero (off : x 2 ≠ 0) (h : Equilibrium (site ∘ t) c x) :
    ∑ i, weight (site ∘ t) c x i = 0 := by
  have eq := h.2
  rw [field_eq] at eq
  have z := congrArg (fun p : Space => p 2) eq
  simpa [WithLp.ofLp_sum,site,Matrix.cons_val_two,off] using z

theorem equilibrium_iff (off : x 2 ≠ 0) :
    x ∈ equilibria c (site ∘ t) ↔ quartic x ∈ Phase.rows t c (3/2) 2 3 := by
  rw [mem_iff]
  have sums (k : ℕ) :
      ∑ i, c i * t i ^ k / (quartic x).eval (t i) ^ (3/2 : ℝ) =
      ∑ i, weight (site ∘ t) c x i * t i^k := by
    simp only [weight,Function.comp_apply,cube,div_mul_eq_mul_div]
  constructor
  · intro h
    have ex : Exceptional (site ∘ t) c x := ⟨h,mass_zero off h⟩
    obtain ⟨_,zero,sites⟩ := (exceptional_iff ..).mp ex
    obtain ⟨one,two⟩ := (sites_zero t _).mp sites
    refine ⟨(shape x).1,(shape x).2,positive off,fun k hk => ?_⟩
    rw [sums]
    interval_cases k
    · simpa using zero
    · simpa using one
    · exact two
  rintro ⟨_,_,_,van⟩
  simp_rw [sums] at van
  apply And.left (b := ∑ i, weight (site ∘ t) c x i = 0)
  change Exceptional (site ∘ t) c x
  exact (exceptional_iff ..).mpr ⟨fun i => away off (t i),by simpa using van 0 (by decide),
    (sites_zero t _).mpr ⟨by simpa using van 1 (by decide),van 2 (by decide)⟩⟩

end
end Max.Hypotheses.PolyMax.Parabola
