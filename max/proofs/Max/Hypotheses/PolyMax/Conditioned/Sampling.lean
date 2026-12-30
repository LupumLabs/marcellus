import Max.Hypotheses.PolyMax.Conditioned
import Max.Hypotheses.PolyMax.Conditioned.Exterior
import Max.Hypotheses.PolyMax.Conditioned.Probability
import Max.Hypotheses.PolyMax.Conditioned.WeakSite

/-! # A uniform tail bound from one-site section estimates

Normalize the absolute strength to one. Except on the small-dipole event,
at most one equilibrium lies beyond the exterior threshold. If the count
still exceeds the conditioned budget by more than one, an interior root
must be weak. A union over its possible dominant sites gives the second
term. The argument bounds outer measure and includes infinite zero sets.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset MeasureTheory

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {δ K : ℝ}

private theorem normalize_charges [NeZero n] (hq : ∀ i, q i ≠ 0) :
    ∃ u : Fin n → ℝ, (∑ i, |u i|) = 1 ∧ (∀ i, u i ≠ 0) ∧
      ∀ p : Fin n → Space, {x | Equilibrium p q x} = {x | Equilibrium p u x} := by
  let c := (∑ i, |q i|)⁻¹
  have pos : 0 < ∑ i, |q i| := sum_pos (fun i _ => abs_pos.mpr (hq i)) univ_nonempty
  have hc : 0 < c := inv_pos.mpr pos
  refine ⟨fun i => c * q i, ?_, fun i => mul_ne_zero hc.ne' (hq i), ?_⟩
  · simp only [abs_mul, abs_of_pos hc, ← mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  intro p
  ext x
  have eq : field p (fun i => c * q i) x = c • field p q x := by
    simp only [field, weight, mul_div_assoc, smul_sum, smul_smul]
  simp only [Set.mem_setOf, Equilibrium, eq, smul_eq_zero, hc.ne', false_or]

private theorem count_inside [NeZero n] (hq : ∀ i, q i ≠ 0) (L : ℕ) (R : ℝ)
    (exterior : ∀ x y : Space, R ≤ ‖x‖ → R ≤ ‖y‖ →
      Equilibrium p q x → Equilibrium p q y → x = y)
    (good : p ∉ ⋃ i, {a | WeakSite a q i L R}) :
    {x | Equilibrium p q x}.encard ≤ ((budget n L + 1 : ℕ) : ℕ∞) := by
  let T := {x | R ≤ ‖x‖ ∧ Equilibrium p q x}
  have ht : T.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr
    fun x hx y hy => exterior x y hx.1 hy.1 hx.2 hy.2
  have sub : {x | Equilibrium p q x} ⊆ {x | SlopeResolved p q L x} ∪ T := by
    intro x hx
    rcases le_total R ‖x‖ with he|hi
    · exact Or.inr ⟨he,hx⟩
    left
    by_contra weak
    obtain ⟨i,_,hi'⟩ := exists_max_image univ (fun j => |q j| / dist x (p j)^3) univ_nonempty
    exact good (Set.mem_iUnion.mpr ⟨i,x,hi,hx,weak,fun j => hi' j (mem_univ j)⟩)
  rw [Nat.cast_add, Nat.cast_one]
  exact (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans
    (add_le_add (encard ⟨0,hq 0⟩ p L) ht))

private theorem weak_union {μ : Measure (Fin n → Space)} {d : ENNReal}
    (law : SectionBound μ d) (hq : ∀ i, q i ≠ 0) (L : ℕ) (R : ℝ) :
    μ (⋃ i, {p | WeakSite p q i L R}) ≤
      d * (n * (ENNReal.ofReal (96 * (n : ℝ)^3 / 2^L) *
        (ENNReal.ofReal R ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)))) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [← EuclideanSpace.volume_closedBall_fin_three (0 : Space)]
  have bound (i : Fin n) := law i (measurableSet_weakSite q i L R)
    (fun p => volume_weakSite p q i L R (hq i))
  exact (sum_le_sum (fun i _ => bound i)).trans_eq (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm])

private theorem combine (hK : 0 < K) (hd : 0 < δ) (n L : ℕ) :
    ENNReal.ofReal ((n : ℝ) * δ)^3 * ENNReal.ofReal (Real.pi * 4 / 3) +
      n * (ENNReal.ofReal (96 * (n : ℝ)^3 / 2^L) *
        (ENNReal.ofReal (K / δ)^3 * ENNReal.ofReal (Real.pi * 4 / 3))) ≤
      ENNReal.ofReal (max (Real.pi * 4 / 3) (96 * K^3 * (Real.pi * 4 / 3)) *
        (((n : ℝ) * δ)^3 + (n : ℝ)^4 / (δ^3 * 2^L))) := by
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    ring

/-- The cost of a bounded section density is independent of dimension. -/
theorem SectionBound.sampling :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {μ : Measure (Fin n → Space)} {d : ENNReal}, SectionBound μ d →
      (∀ᵐ p ∂μ, ∀ i, ‖p i‖ ≤ 2) → ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ L : ℕ,
      μ {p | ((budget n L + 1 : ℕ) : ℕ∞) < {x | Equilibrium p q x}.encard} ≤
        d * ENNReal.ofReal (A * (((n : ℝ) * δ)^3 + (n : ℝ)^4 / (δ^3 * 2^L))) := by
  obtain ⟨K,hK,exterior⟩ := exterior_unique
  refine ⟨max (Real.pi * 4 / 3) (96 * K^3 * (Real.pi * 4 / 3)), by positivity, ?_⟩
  intro n hn μ d law bounded q hq δ hd hi L
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,mass,hu,eq⟩ := normalize_charges hq
  let D := {p : Fin n → Space | ‖∑ i, u i • p i‖ ≤ δ}
  let W := ⋃ i, {p | WeakSite p u i L (K / δ)}
  refine le_trans (b := μ (D ∪ W)) (measure_mono_ae ?_) ?_
  · filter_upwards [bounded] with p hp
    intro large
    by_cases small : ‖∑ i, u i • p i‖ ≤ δ
    · exact Or.inl small
    right
    by_contra good
    have bound := count_inside hu L (K / δ)
      (exterior n p u hp mass δ hd hi (le_of_not_ge small)) good
    rw [← eq p] at bound
    exact (not_lt_of_ge bound) large
  refine (measure_union_le D W).trans ((add_le_add (law.dipole_small mass hd.le)
    (weak_union law hu L (K / δ))).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_right (combine hK hd n L) _

/-- A uniform tail for the number of equilibria of arbitrary fixed
nonzero signed strengths at independent uniform sites in the unit cube. -/
theorem sampling : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ q : Fin n → ℝ,
    (∀ i, q i ≠ 0) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ L : ℕ,
    configLaw n {p | ((budget n L + 1 : ℕ) : ℕ∞) < {x | Equilibrium p q x}.encard} ≤
      ENNReal.ofReal (A * (((n : ℝ) * δ)^3 + (n : ℝ)^4 / (δ^3 * 2^L))) := by
  obtain ⟨A,pos,tail⟩ := SectionBound.sampling
  refine ⟨A,pos,?_⟩
  intro n hn q hq δ hd hi L
  simpa using tail hn (SectionBound.cube n) (ae_config_norm_le n) q hq δ hd hi L

end Max.Hypotheses.PolyMax.Conditioned
