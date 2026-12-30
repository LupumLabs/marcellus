import Max.Hypotheses.PolyMax.Parabola.Field
import Max.Hypotheses.PolyMax.Projective.Quadratic.Stationary

/-! # Folding the parabola on its symmetry plane -/

namespace Max.Hypotheses.PolyMax.Parabola.Fold

open Finset Electrostatics Projective.Quadratic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {t c : Fin n → ℝ} {x : Space}

/-- Coefficients of the squared distance in the variable u = t². -/
def coeff (x : Space) := (1 - 2*x 1, x 1^2+x 2^2)

def nodes (t : Fin n → ℝ) := univ.image (fun i => t i ^ 2)

def group (t c : Fin n → ℝ) (u : ℝ) := ∑ i with t i ^ 2 = u, c i

def odd (t c : Fin n → ℝ) := group t fun i => c i * t i

theorem eval (axis : x 0 = 0) (u : ℝ) :
    value (coeff x) (u^2) = (quartic x).eval u := by
  simp [value,coeff,quartic,axis]
  ring

theorem positive_nodes (axis : x 0 = 0) (off : x 2 ≠ 0) (t : Fin n → ℝ) :
    ∀ u ∈ nodes t, 0 < value (coeff x) u := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  rw [eval axis]
  exact positive off _

private theorem collect (t c : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ u ∈ nodes t, group t c u * f u = ∑ i, c i * f (t i^2) := by
  have sub : ∀ i ∈ univ, t i ^ 2 ∈ nodes t := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to (g := fun i => t i ^ 2) sub (fun i => c i * f (t i^2))]
  refine sum_congr rfl fun u _ => ?_
  rw [group,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem field (axis : x 0 = 0) (off : x 2 ≠ 0) :
    Equilibrium (site ∘ t) c x ↔
    scalar (nodes t) (group t c) (3/2) (coeff x) = 0 ∧
    scalar (nodes t) (odd t c) (3/2) (coeff x) = 0 ∧
    ∑ u ∈ nodes t, u * (group t c u / value (coeff x) u ^ (3/2 : ℝ)) = 0 := by
  rw [← Challenge.mem_iff,equilibrium_iff off]
  have row (b : Fin n → ℝ) :
      scalar (nodes t) (group t b) (3/2) (coeff x) =
        ∑ i, b i / (quartic x).eval (t i) ^ (3/2 : ℝ) := by
    simpa only [scalar,div_eq_mul_inv,eval axis] using
      collect t b (fun u => (value (coeff x) u ^ (3/2 : ℝ))⁻¹)
  have high :
      ∑ u ∈ nodes t, u * (group t c u / value (coeff x) u ^ (3/2 : ℝ)) =
        ∑ i, c i * t i^2 / (quartic x).eval (t i) ^ (3/2 : ℝ) := by
    rw [← show ∑ u ∈ nodes t, group t c u * (u / value (coeff x) u ^ (3/2 : ℝ)) =
        ∑ u ∈ nodes t, u * (group t c u / value (coeff x) u ^ (3/2 : ℝ)) from
          sum_congr rfl fun _ _ => by ring]
    rw [collect t c (fun u => u / value (coeff x) u ^ (3/2 : ℝ))]
    simp_rw [eval axis,← mul_div_assoc]
  rw [row,odd,row,high]
  constructor
  · rintro ⟨_,_,_,h⟩
    exact ⟨by simpa using h 0 (by decide),by simpa using h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨(shape x).1,(shape x).2,positive off,fun k hk => ?_⟩
    interval_cases k
    · simpa using h₀
    · simpa using h₁
    · exact h₂

end
end Max.Hypotheses.PolyMax.Parabola.Fold
