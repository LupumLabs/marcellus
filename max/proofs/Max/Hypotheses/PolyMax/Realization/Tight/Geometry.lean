import Max.Hypotheses.PolyMax.Realization.Arcs
import Max.Hypotheses.PolyMax.Realization.Inversion
import Max.Hypotheses.PolyMax.Realization.Regular
import Max.Hypotheses.PolyMax.Realization.Tight.Nodes

/-! # Rational physical sites for the two inversion charts

Inversion at a rational parameter preserves rational coordinates. Each
meridian still contains at least three distinct sites, so their union
cannot lie in an affine plane. Applying the same inversion again recovers
the precise complex products needed for the abstract modes.
-/

namespace Max.Hypotheses.PolyMax.Realization.Tight

open Modes Inversion Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The squared inversion radius and all squared distances to the center
are rational. The input points need not be on the unit sphere. -/
theorem J_rational {ι : Type*} {p : ι → Space} (a : ℚ) (ha : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    (rp : ∃ v : ι → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j) :
    ∃ v : ι → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = (J a ∘ p) i j := by
  obtain ⟨v, hv⟩ := rp
  let c (j : Fin 3) : ℚ := if j = 1 then a⁻¹ else 0
  have hc (j) : (c j : ℝ) = ((a : ℝ)⁻¹ • e) j := by
    by_cases h : j = 1 <;> simp [c, e, h]
  let d (i) := ∑ j, (v i j - c j)^2
  have hd (i) : (d i : ℝ) = dist (p i) ((a : ℝ)⁻¹ • e)^2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    unfold d
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [hv, hc, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  let b (i) := (1-a^2) / a^2 / d i
  have hb (i) : (b i : ℝ) = hJ a (p i)^2 := by
    rw [hJ, div_pow, div_pow, radius_sq ha h1, ← hd]
    simp [b]
  refine ⟨fun i j => b i * (v i j - c j) + c j, fun i j => ?_⟩
  push_cast
  simp only [hb, hv, hc, Function.comp_apply, J_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]

/-- Three distinct nodes on each meridian suffice for spanning after inversion. -/
theorem J_span {N : ℕ} {p : Fin N → Space} {a : ℝ} (ha : 0 < a) (h1 : a < 1)
    (inj : Function.Injective p) (unit : ∀ i, ‖p i‖ = 1)
    {s t : Finset (Fin N)} (xy : ∀ l ∈ s, OnPlane 0 1 (p l))
    (yz : ∀ l ∈ t, OnPlane 1 2 (p l)) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card) :
    ¬ Coplanar ℝ (Set.range (J a ∘ p)) := by
  intro plane
  obtain ⟨g, hg, c, level⟩ := Planar.normal plane
  have part {i j : Fin 3} {r : Finset (Fin N)} (ne : i ≠ j) (axis : i = 1 ∨ j = 1)
      (flat : ∀ l ∈ r, OnPlane i j (p l)) (size : 3 ≤ r.card) : g i = 0 ∧ g j = 0 := by
    refine circle_normal_zero (p := fun l : r => J a (p l.val)) ne
      ((J_injective ha h1).comp (inj.comp Subtype.val_injective))
      (fun l => J_unit ha h1 (unit l.val)) ?_ (by simpa using size)
      (b := c) (fun l => level _ (Set.mem_range_self l.val))
    intro l b hi hj
    exact J_coord_zero ha h1 b (by rcases axis with rfl | rfl <;> assumption)
      (flat l l.property b hi hj)
  obtain ⟨g0, g1⟩ := part (by decide) (Or.inr rfl) xy hs
  obtain ⟨_, g2⟩ := part (by decide) (Or.inl rfl) yz ht
  have zero : g = 0 := by ext k; fin_cases k <;> assumption
  simp [zero] at hg

/-- Physical rational sites whose images have the prescribed interpolation
products on both meridians. -/
theorem support {D N : ℕ} (hd : 3 ≤ D) (size : 4*D ≤ N+4)
    (a : ℚ) (ha : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) :
    ∃ p : Fin N → Space, RationalSites p ∧ (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧
      ∀ k ∈ Icc 2 D, ∃ s : Finset (Fin N),
        (∀ l ∈ s, OnPlane (if Even k then 0 else 1) (if Even k then 1 else 2) ((J a ∘ p) l)) ∧
        (2*k < s.card ∨ (2*k = s.card ∧
          ∏ l ∈ s, coord (if Even k then 0 else 1) (if Even k then 1 else 2)
            ((J a ∘ p) l) = Complex.I)) := by
  obtain ⟨u, inj, unit, flat, rat, rules⟩ := nodes hd size
  obtain ⟨s, xy, hs⟩ := rules 2 (mem_Icc.mpr (by omega))
  obtain ⟨t, yz, ht⟩ := rules 3 (mem_Icc.mpr (by omega))
  simp only [if_pos (by decide : Even 2)] at xy
  simp only [if_neg (by decide : ¬ Even 3)] at yz
  have span := J_span ha h1 inj unit xy yz (by omega) (by omega)
  refine ⟨J a ∘ u, ⟨(J_injective ha h1).comp inj, fun i => J_unit ha h1 (unit i),
    span, J_rational a ha h1 rat⟩, ?_, ?_⟩
  · intro i
    exact (flat i).imp (J_coord_zero ha h1 0 (by decide)) (J_coord_zero ha h1 2 (by decide))
  · have eq : J a ∘ (J a ∘ u) = u := funext fun i => J_involutive ha h1 (u i)
    rw [eq]
    exact rules

end
end Max.Hypotheses.PolyMax.Realization.Tight
