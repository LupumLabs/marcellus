import Max.Hypotheses.PolyMax.Tetrahedron
import Max.Hypotheses.PolyMax.Field
import Max.Hypotheses.Electrostatics.PositiveLocalization

/-! # Making a compact set lie in a small-field region

The original sites and strengths stay fixed. The excess inverse-cube
mass is chosen first, then the distance of the four extra sites.
-/

namespace Max.Hypotheses.PolyMax.Tetrahedron

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {s t τ : ℝ} {x : Space}

def extend (p : ι → Space) (t : ℝ) := Sum.elim p (sites t)
def charges (q : ι → ℝ) (s t : ℝ) := Sum.elim q (fun i => s⁻¹ * strengths t i)

theorem extend_injective (inj : Function.Injective p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (extend p t) := by
  have sep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, t • p i ≠ vertex j := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (continuous_id.smul continuous_const).continuousAt.eventually_ne
        (by simpa using (norm_pos_iff.mp ((norm_vertex j).symm ▸ pos)).symm)
  filter_upwards [sep.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h hpos
  have ht : 0 < t := hpos
  have ne (i j) : p i ≠ sites t j := by
    intro e
    apply h i j
    rw [e, sites, smul_inv_smul₀ ht.ne']
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (inj e)
  · exact (ne i j e).elim
  · exact (ne j i e.symm).elim
  · exact congrArg Sum.inr (distinct (smul_right_injective Space (inv_ne_zero ht.ne') e))

theorem field_extend (ht : 0 < t) (away : ∀ i, 0 < distance i t x) :
    field (extend p t) (charges q s t) x = field p q x + s⁻¹ • extra t x := by
  rw [← field_eq_extra ht x away, field, Fintype.sum_sum_type, field, field,
    Finset.smul_sum]
  simp only [extend, charges, weight, Sum.elim_inl, Sum.elim_inr, smul_smul, mul_div_assoc]

private def lower (p : ι → Space) (t : ℝ) (x : Space) : ι ⊕ Fin 4 → ℝ :=
  Sum.elim (fun i => dist x (p i)) (fun i => distance i t x)

private def Good (p : ι → Space) (q : ι → ℝ) (τ s t : ℝ) (x : Space) :=
  ∀ i, 0 < lower p t x i ∧ ‖s • field p q x + extra t x‖ <
    τ * lower p t x i * (L / distance 0 t x)^3

private theorem good_near (q : ι → ℝ) (hτ : 0 < τ) (hx : ∀ i, x ≠ p i) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x), Good p q τ z.1.1 z.1.2 z.2 := by
  let a : (ℝ × ℝ) × Space := ((0,0),x)
  have hd (i) : ContinuousAt (fun z => distance i z.1.2 z.2) a :=
    (continuousAt_fst.snd.smul continuousAt_snd).dist continuousAt_const
  have he : ContinuousAt (fun z => extra z.1.2 z.2) a :=
    (smooth_extra x).continuousAt.comp (x := a) (f := fun z : (ℝ × ℝ) × Space => (z.1.2,z.2))
      (continuousAt_fst.snd.prodMk continuousAt_snd)
  have hf : ContinuousAt (fun z => field p q z.2) a :=
    ((contDiffAt_uncurry_field (q := q) hx).continuousAt.comp (x := a)
      (f := fun z : (ℝ × ℝ) × Space => (q,z.2)) (continuousAt_const.prodMk continuousAt_snd))
  refine eventually_all.mpr fun i => ?_
  have hl : ContinuousAt (fun z => lower p z.1.2 z.2 i) a := by
    cases i with
    | inl j => exact continuousAt_snd.dist continuousAt_const
    | inr j => exact hd j
  have hp : 0 < lower p 0 x i := by
    cases i with
    | inl j => exact dist_pos.mpr (hx j)
    | inr j => simpa only [lower, Sum.elim_inr, distance_zero] using! pos
  have h0 : distance 0 a.1.2 a.2 ≠ 0 := by simpa [a, distance_zero] using pos.ne'
  refine (continuousAt_const.eventually_lt hl hp).and
    (((continuousAt_fst.fst.smul hf).add he).norm.eventually_lt
      ((continuousAt_const.mul hl).mul ((continuousAt_const.div (hd 0) h0).pow 3)) ?_)
  simp only [a, Pi.add_apply, zero_smul, extra_zero, zero_add, norm_zero, distance_zero, div_self pos.ne',
    one_pow, mul_one]
  exact mul_pos hτ hp

private theorem Good.small (h : Good p q τ s t x) (hs : 0 < s) (ht : 0 < t)
    (ht1 : t ≤ 1) (hτ : 0 < τ) :
    x ∈ smallField (extend p t) (charges q s t) τ := by
  have hd (j) : 0 < distance j t x := (h (.inr j)).1
  have le (i) : lower p t x i ≤ dist x (extend p t i) := by
    cases i with
    | inl i => exact le_rfl
    | inr j =>
      change distance j t x ≤ dist x (sites t j)
      have e := norm_smul t (x - sites t j)
      rw [Real.norm_of_nonneg ht.le, smul_sub, sites, smul_inv_smul₀ ht.ne'] at e
      rw [distance, dist_eq_norm, e]
      change t * dist x (sites t j) ≤ dist x (sites t j)
      exact mul_le_of_le_one_left dist_nonneg ht1
  refine ⟨fun i => dist_pos.mp ((h i).1.trans_le (le i)), ?_⟩
  have hw : (L / distance 0 t x)^3 ≤ s * ∑ i, |weight (extend p t) (charges q s t) x i| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun i _ => abs_nonneg (weight (extend p t) (charges q s t) x i))
      (Finset.mem_univ (.inr 0))) hs.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le)
    change _ ≤ s * (s⁻¹ * strengths t 0 / dist x (sites t 0)^3)
    rw [← weight_eq ht, weight, mul_div_assoc, mul_inv_cancel_left₀ hs.ne']
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dist x (extend p t i))
  apply lt_of_mul_lt_mul_left _ hs.le
  rw [← Real.norm_of_nonneg hs.le, ← norm_smul, field_extend ht hd, smul_add,
    Real.norm_of_nonneg hs.le, smul_inv_smul₀ hs.ne', scale, hi]
  refine (h i).2.trans_le ?_
  rw [show s * (τ * (dist x (extend p t i) * _)) =
    τ * dist x (extend p t i) * (s * ∑ j, |weight (extend p t) (charges q s t) x j|) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le i) hτ.le) hw
    (by have := pos; have := hd 0; positivity) (by positivity)

/-- The same open neighborhood works for all sufficiently distant vertices. -/
theorem cover_compact (q : ι → ℝ) (hτ : 0 < τ) {K : Set Space}
    (compact : IsCompact K) (away : ∀ x ∈ K, ∀ i, x ≠ p i) :
    ∃ s : ℝ, 0 < s ∧ ∃ U : Set Space, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), U ⊆ smallField (extend p t) (charges q s t) τ := by
  let G := {z : (ℝ × ℝ) × Space | Good p q τ z.1.1 z.1.2 z.2}
  have sub : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ K ⊆ interior G := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = (0,0) at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (good_near q hτ (away x hx))
  obtain ⟨V,U,hV,hU,h0,hK,h⟩ :=
    generalized_tube_lemma isCompact_singleton compact isOpen_interior sub
  obtain ⟨A,hA,B,hB,rect⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds (h0 (mem_singleton _)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,sa⟩ := (hp.and (mem_nhdsWithin_of_mem_nhds hA : ∀ᶠ s in 𝓝[>] 0, s ∈ A)).exists
  refine ⟨s,hs,U,hU,hK,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hB,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht tb ht1
  intro x hx
  have ok : Good p q τ s t x := interior_subset (h (a := ((s,t),x)) ⟨rect ⟨sa,tb⟩,hx⟩)
  exact ok.small hs ht (le_of_lt ht1) hτ

end
end Max.Hypotheses.PolyMax.Tetrahedron
