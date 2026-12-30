import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependStable
import Mathlib.Analysis.Normed.Group.Quotient

/-! # Two source columns modulo corner adjustments

In the quotient by the eight corner modes a full rank configuration has
dimension two. If separation fails, the projections of the positive source
columns span that quotient as a positive cone. Conic support reduction then
uses at most two columns. All source locations and distances can be rational.
The corner adjustments have signed coefficients and are not extra physical
charges. The reverse implication uses the actual signs on all point sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCone

open Jet Cone Rank Exclusion DependGrid DependOpen DependGeneric DependExact
open ConverseSigned ConverseCone ConverseSparse Module Finset

set_option autoImplicit false
noncomputable section

variable {a b x y : V}

abbrev Space (a b x y : V) := Two ⧸ corner x y a b

/-- Quotient map on paired jets. -/
abbrev reduce (a b x y : V) := (corner x y a b).mkQ

theorem dimension (h : Full a b x y) : finrank ℝ (Space a b x y) = 2 := by
  have d := (corner x y a b).finrank_quotient_add_finrank
  rw [dim_two] at d
  have e := rank_sum x y a b
  rw [full_iff.mp h] at e
  unfold Space
  omega

/-- Unit positive source on the grid. Both observation points are excluded. -/
def atomAt (z : Site x y) : Two := source x y z.val.val

def project (a b x y : V) (z : Site x y) : Space a b x y := reduce a b x y (atomAt z)

theorem mark_zero {z : Site x y} (hit : z.val.val = a ∨ z.val.val = b) :
    project a b x y z = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.subset_span
  rcases hit with h | h
  · exact ⟨0,by rw [atomAt,h]; rfl⟩
  exact ⟨1,by rw [atomAt,h]; rfl⟩

/-- No nonzero nonnegative test survives the passage to the quotient. -/
theorem total (f : Failure a b x y) (hx : Grid x) (hy : Grid y)
    (ha : Good x y a) (hb : Good x y b) (L : Dual ℝ (Space a b x y))
    (h : ∀ z, 0 ≤ L (project a b x y z)) : L = 0 := by
  have hz : L.comp (reduce a b x y) = 0 := by
    apply DependExact.complete f hx hy ha hb
    intro z
    by_cases hit : z.val.val = a ∨ z.val.val = b
    · have e := mark_zero (z := z) hit
      change reduce a b x y (source x y z.val.val) = 0 at e
      simp only [column, generator, LinearMap.comp_apply, map_smul, e, map_zero, smul_zero,
        le_refl]
    simpa [column,generator,polarity,hit,atomAt] using
      (show 0 ≤ (L.comp (reduce a b x y)) (atomAt z) from h z)
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (corner x y a b).mkQ_surjective z
  exact LinearMap.congr_fun hz u

/-- Every paired target can be realized with signed modes and two positive
columns. The selected columns are independent after projection. -/
theorem realize (f : Failure a b x y) (hf : Full a b x y)
    (hx : Grid x) (hy : Grid y) (ha : Good x y a) (hb : Good x y b) (J : Two) :
    ∃ (s : Finset (Site x y)) (w : Site x y → ℝ), s.card ≤ 2 ∧
      LinearIndepOn ℝ (project a b x y) s ∧ (∀ i ∈ s, 0 < w i) ∧
      J - (∑ i ∈ s, w i • atomAt i) ∈ corner x y a b := by
  letI : IsClosed ((corner x y a b) : Set Two) := (corner x y a b).closed_of_finiteDimensional
  obtain ⟨s,w,bd,ind,pos,eq⟩ := sparse
    (universal _ (total f hx hy ha hb) (reduce a b x y J))
  rw [dimension hf] at bd
  refine ⟨s,w,bd,ind,pos,(Submodule.Quotient.eq _).mp ?_⟩
  change reduce a b x y J = reduce a b x y _
  rw [map_sum]
  simp only [map_smul]
  exact eq.symm

/-- A certificate rules out even a signed corner adjustment of a positive
combination. This direction needs neither full rank nor rational data. -/
theorem impossible {ι : Type*} {p : ι → V} {w : ι → ℝ} {s : Finset ι}
    {L : Dual ℝ Two} (opp : Opposite a b x y) (cert : Certificate x y a b L)
    (away : ∀ i ∈ s, p i ≠ x ∧ p i ≠ y) (pos : ∀ i ∈ s, 0 ≤ w i) {J : Two}
    (mx : Dominant J.1) (my : Dominant J.2)
    (eq : J - (∑ i ∈ s, w i • source x y (p i)) ∈ corner x y a b) : False := by
  obtain ⟨xy,_,_,_,_⟩ := distinct opp
  obtain ⟨mem,ne,ok⟩ := (Rank.certificate_iff opp).mp cert
  have e := (Submodule.mem_dualAnnihilator L).mp mem _ eq
  rw [map_sub, sub_eq_zero, map_sum] at e
  apply exclude (Limits.admissible xy ok) (Limits.active xy ok ne) _ mx my
  rw [e]
  exact sum_nonneg (fun i hi => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (pos i hi) (ok _ (away i hi).1 (away i hi).2))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCone
