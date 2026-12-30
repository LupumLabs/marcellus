import Max.Hypotheses.PolyMax.Energy.Line.Expansion
import Max.Hypotheses.PolyMax.Energy.Line.Variation
import Max.Hypotheses.PolyMax.Energy.Derivative

/-! # Scalar level counts and total variation along rational paths

The level map is used only where the Coulomb field is defined and
nonzero. On each admissible interval a component is constant at the
specified level or takes it at most N² + 6d(N⁶ + N⁴) times. The global
isolated count and the arctangent variation use all admissible parameters
together, without a factor for the number of field zeros.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Curve Line Filter Topology Polynomial
open scoped ENNReal Real

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates} {b : ℝ[X]}
  {D : Set ℝ} {t : ℝ} {v : Space} {c : ℝ}

private theorem cleared_iff (v : Space) (c : ℝ) (den : b.eval t ≠ 0)
    (ok : domain p q (rational a b t)) :
    (∑ k, (numerator p q a b v c k).eval t * (base p a b k).eval t ^ (-(5:ℝ)/2)) = 0 ↔
      scalar p q v (rational a b t) = c := by
  rw [expansion v c den ok.1 ok.2, mul_eq_zero, or_iff_right
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ den))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr ok.2))), sub_eq_zero, eq_comm]

/-- Either a constant level or a uniform cardinality bound on one interval. -/
theorem rational_level_dichotomy (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (v : Space) (c : ℝ) (interval : D.OrdConnected)
    (ok : ∀ t ∈ D, b.eval t ≠ 0 ∧ domain p q (rational a b t)) :
    let Z := {t ∈ D | scalar p q v (rational a b t) = c}
    (∀ t ∈ D, scalar p q v (rational a b t) = c) ∨
      (Z.Finite ∧ Z.ncard ≤ n^2 + 6*d*(n^6 + n^4)) := by
  intro Z
  have pos : D ⊆ Positive (base p a b) := fun _ ht => positive (ok _ ht).1 (ok _ ht).2.1
  rcases power_dichotomy (numerator_degree p q ha hb v c) (base_degree p ha hb)
      (fun _ => -(5:ℝ)/2) interval pos with ident | small
  · exact Or.inl fun t ht => (cleared_iff v c (ok t ht).1 (ok t ht).2).mp (ident t ht)
  · have eq : Z = {t ∈ D | ∑ k, (numerator p q a b v c k).eval t *
        (base p a b k).eval t ^ (-(5:ℝ)/2) = 0} := by
      ext t
      exact and_congr_right fun h => (cleared_iff v c (ok t h).1 (ok t h).2).symm
    rw [eq]
    exact Or.inr ⟨small.1, small.2.trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)⟩

/-- Polynomial paths include affine lines, constant paths and repeated values. -/
theorem level_dichotomy (ha : ∀ j, (a j).natDegree ≤ d) (v : Space) (c : ℝ)
    (interval : D.OrdConnected) (ok : ∀ t ∈ D, domain p q (path a t)) :
    let Z := {t ∈ D | scalar p q v (path a t) = c}
    (∀ t ∈ D, scalar p q v (path a t) = c) ∨
      (Z.Finite ∧ Z.ncard ≤ n^2 + 6*d*(n^6 + n^4)) := by
  simpa using rational_level_dichotomy (p := p) (q := q) ha (b := 1) (by simp) v c interval
    (by simpa using ok)

/-- Global count of isolated parameter values, including all chart components.
Both the chart denominator and the field must be nonzero. -/
theorem count_rational_levels (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (s : Finset ℝ) (hit : ∀ t ∈ s, Single (fun u =>
      b.eval u ≠ 0 ∧ domain p q (rational a b u) ∧ scalar p q v (rational a b u) = c) t) :
    s.card ≤ n^2 + 6*d*(n^6 + 2*n^4) := by
  have root (t) (ht : t ∈ s) : t ∈ Positive (base p a b) ∧
      Single (fun u => ∑ k, (numerator p q a b v c k).eval u *
        (base p a b k).eval u ^ (-(5:ℝ)/2) = 0) t := by
    have h := hit t ht
    obtain ⟨den,ok,_⟩ := h.1
    refine ⟨positive den ok.1,h.congr ?_⟩
    have near : ∀ᶠ u in 𝓝 t, domain p q (rational a b u) :=
      (rational_continuousAt a den).eventually ((domain_open p q).mem_nhds ok)
    filter_upwards [(analytic_eval b t).continuousAt.eventually_ne den,near] with u du good
    rw [cleared_iff v c du good, and_iff_right du, and_iff_right good]
  refine (count_all (numerator_degree p q ha hb v c) (base_degree p ha hb)
    (fun _ => -(5:ℝ)/2) root).trans_eq ?_
  simp only [budget, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The isolated count on a polynomial path is simultaneous over the full domain. -/
theorem count_levels (ha : ∀ j, (a j).natDegree ≤ d)
    (s : Finset ℝ) (hit : ∀ t ∈ s, Single (fun u =>
      domain p q (path a u) ∧ scalar p q v (path a u) = c) t) :
    s.card ≤ n^2 + 6*d*(n^6 + 2*n^4) := by
  apply count_rational_levels (p := p) (q := q) (v := v) (c := c) ha (b := 1) (by simp) s
  simpa using hit

/-- A single variation bound on all admissible parameters, including
changes across chart poles, sites and field zeros. -/
theorem rational_level_variation (p : Fin n → Space) (q : Fin n → ℝ) (v : Space)
    (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d) :
    eVariationOn (fun t => Real.arctan (scalar p q v (rational a b t)))
      {t | b.eval t ≠ 0 ∧ domain p q (rational a b t)} ≤
      ((n^2 + 6*d*(n^6 + 2*n^4 + n^2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by
  have pos : {t | b.eval t ≠ 0 ∧ domain p q (rational a b t)} ⊆ Positive (base p a b) :=
    fun _ h => positive h.1 h.2.1
  refine (variation_powers (f := fun t => scalar p q v (rational a b t))
    (numerator_degree p q ha hb v) (base_degree p ha hb) (fun _ => -(5:ℝ)/2) pos ?_).trans_eq ?_
  · intro c t h
    have hd := h.1
    have hn := norm_pos_iff.mpr h.2.2
    exact ⟨(b.eval t ^ 4)⁻¹ * ‖Electrostatics.field p q (rational a b t)‖^2,
      by positivity, expansion v c hd h.2.1 h.2.2⟩
  · congr 2
    simp only [budget, Fintype.card_prod, Fintype.card_fin]
    ring

theorem level_variation (p : Fin n → Space) (q : Fin n → ℝ) (v : Space)
    (ha : ∀ j, (a j).natDegree ≤ d) :
    eVariationOn (fun t => Real.arctan (scalar p q v (path a t)))
      {t | domain p q (path a t)} ≤
      ((n^2 + 6*d*(n^6 + 2*n^4 + n^2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by
  simpa using rational_level_variation p q v ha (b := 1) (by simp)

/-- Uniform in the base point, direction, projection and all strengths. -/
theorem line_variation (p : Fin n → Space) (q : Fin n → ℝ) (v x w : Space) :
    eVariationOn (fun t : ℝ => Real.arctan (scalar p q v (x + t • w)))
      {t : ℝ | domain p q (x + t • w)} ≤
      ((25*n^6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by
  obtain ⟨a, ha, eq⟩ := exists_affine_path x w
  have bound := level_variation p q v ha
  rw [eq] at bound
  refine bound.trans (mul_le_mul_left ?_ _)
  apply Nat.cast_le.mpr
  by_cases h : n = 0
  · simp [h]
  have pos := Nat.pos_of_ne_zero h
  have h2 : n^2 ≤ n^6 := Nat.pow_le_pow_right pos (by decide)
  have h4 : n^4 ≤ n^6 := Nat.pow_le_pow_right pos (by decide)
  omega

end
end Max.Hypotheses.PolyMax.Energy
