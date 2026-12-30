import Max.Hypotheses.PolyMax.Balance.Lattice.Local
import Max.Hypotheses.PolyMax.Balance.Lattice.Selection
import Max.Hypotheses.PolyMax.Balance.Lattice.Tangent

/-! # Common ratio and regularity of the entire off-plane locus

With the uniform positive row, choose the background amplitudes close
enough to the nominal pair. All exceptional equilibria must lie on
the common bisector. Off the site plane, the regular-value condition
now applies to every equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {s : ℝ} {u z : ℝ × ℝ} {x : Space}

theorem off_height (h : x ∉ affineSpan ℝ (range (sites m s))) : x 2 ≠ 0 := by
  let L : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  let P := (LinearMap.ker L).toAffineSubspace
  have sub : affineSpan ℝ (range (sites m s)) ≤ P := fun y hy => plane m s y hy
  intro zero
  have hx : x ∈ P := zero
  have lt : affineSpan ℝ (range (sites m s)) < P := lt_of_le_not_ge sub (fun e => h (e hx))
  have ne : (affineSpan ℝ (range (sites m s)) : Set Space).Nonempty :=
    ⟨_,subset_affineSpan ℝ _ (mem_range_self (.inl 0))⟩
  have low := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty lt ne)
  have strict : P < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    one_ne_zero (show !₂[(0:ℝ),0,1] 2 = (0:ℝ) from
      (show (!₂[0,0,1] : Space) ∈ P by rw [e]; exact AffineSubspace.mem_top ℝ _ _))
  have high := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty strict ⟨x,hx⟩)
  rw [direction_affineSpan,dimension] at low
  rw [AffineSubspace.direction_top,finrank_top,show Module.finrank ℝ Space = 3 by simp [Space]]
    at high
  omega

theorem point_of_zero (hs : 0 < s) (hx : x 0 = 0) :
    point s (x 1/s,x 2/s) = x := by
  ext i
  fin_cases i <;> simp [point,hx,Matrix.cons_val_two,mul_div_cancel₀ _ hs.ne']

theorem target_of_exceptional (hs : 0 < s)
    (h : Exceptional (sites m s) (charges m s u) (point s z)) :
    target m s z = u := by
  have tot : total m s u z = 0 := (total_eq m hs u z).symm.trans h.2
  have ax := (components m hs u z).2.1
  rw [force,h.1.2,PiLp.zero_apply,tot,zero_mul,zero_sub] at ax
  have e : (target m s z).1 = u.1 := by
    change first m s z = _
    rw [first_error m s u z,tot,neg_eq_zero.mp ax.symm]
    ring
  have d : amplitude s (target m s z) = amplitude s u := by
    rw [amplitude_target,second_error m s u z,tot,neg_eq_zero.mp ax.symm]
    ring
  rw [amplitude,amplitude,e] at d
  exact Prod.ext e (mul_left_cancel₀ hs.ne' (by linarith))

/-- Choose a regular value from the same open set as the concentration
and simultaneous window conditions. -/
theorem choose_controlled (m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u : ℝ × ℝ, Choice m s u ∧ Controlled m s u := by
  let good (s : ℝ) (u : ℝ × ℝ) := (0 < s → Controlled m s u) ∧
    0 < u.1 ∧ 0 < amplitude s u ∧
    ∀ i : Window m, ∃ z ∈ inside i, target m s z = u ∧ 0 < slope s u z
  have joint : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), good p.1 p.2 := by
    have pos : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < amplitude p.1 p.2 :=
      (show ContinuousAt (fun p : ℝ × ℝ × ℝ => amplitude p.1 p.2) (0,1,0) by
        unfold amplitude; fun_prop).eventually (lt_mem_nhds (by norm_num [amplitude]))
    have fst : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < p.2.1 :=
      continuousAt_snd.fst.eventually (lt_mem_nhds zero_lt_one)
    exact (controlled m).and (fst.and (pos.and (eventually_all.mpr reach)))
  rw [nhds_prod_eq] at joint
  filter_upwards [joint.curry.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  have pos := Measure.measure_pos_of_mem_nhds (μ := Measure.addHaar)
    (show {u | good s u} ∈ 𝓝 (1,0) from h)
  by_contra bad
  apply pos.ne'
  apply measure_mono_null _ (Parametric.critical_image Measure.addHaar (target m s))
  intro u hu
  change good s u at hu
  by_contra outside
  refine bad ⟨u,⟨hu.2.1,hu.2.2.1,hu.2.2.2,fun z hz eq => ?_⟩,hu.1 hs⟩
  by_contra singular
  exact outside ⟨z,⟨diff_target m s hz,singular⟩,eq⟩

theorem uniform_active (hs : 0 < s) : 0 < (2/31)*s^3 ∧ (2/31)*s^3 < s^3 :=
  ⟨by positivity,by linarith [pow_pos hs 3]⟩

theorem Choice.off_regular (c : Choice m s u) (hs : 0 < s) (ctl : Controlled m s u)
    (hit : Equilibrium (sites m s) (charges m s u) x)
    (out : x ∉ affineSpan ℝ (range (sites m s))) :
    x 0 = 0 ∧ Nondegenerate (sites m s) (charges m s u) x := by
  have h := exceptional_of_off_span hit out
  obtain ⟨zero,pos⟩ := ctl _ (fun _ => uniform_active hs) _ h
  let z := (x 1/s,x 2/s)
  have p : point s z = x := point_of_zero hs zero
  have nz : z.2 ≠ 0 := div_ne_zero (off_height out) hs.ne'
  rw [← p] at h pos
  have eq := target_of_exceptional hs h
  rw [correction_point] at pos
  exact ⟨zero,p ▸ Lattice.regular hs nz eq pos (c.regular z nz eq)⟩

/-- Every off-plane equilibrium is regular and has the prescribed ratio.
The number of *selected* equilibria is only a lower bound. -/
theorem off_plane_lower (m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < amplitude s u ∧
      (∀ x, Equilibrium (sites m s) (charges m s u) x →
        x ∉ affineSpan ℝ (range (sites m s)) →
        Nondegenerate (sites m s) (charges m s u) x ∧
        dist x (sites m s (.inl 0)) = dist x (sites m s (.inl 1))) ∧
      ∃ x : Window m × Bool → Space, Function.Injective x ∧ ∀ k,
        x k ∉ affineSpan ℝ (range (sites m s)) ∧
        Equilibrium (sites m s) (charges m s u) (x k) := by
  filter_upwards [choose_controlled m,self_mem_nhdsWithin] with s h hs
  obtain ⟨u,c,ctl⟩ := h
  refine ⟨u,c.fst_pos,c.snd_pos,?_,?_⟩
  · intro x hx out
    obtain ⟨zero,reg⟩ := c.off_regular hs ctl hx out
    refine ⟨reg,?_⟩
    rw [← point_of_zero hs zero]
    exact (dist_near _ _ (Or.inl rfl)).trans (dist_near _ _ (Or.inr rfl)).symm
  obtain ⟨z,inj,roots⟩ := c.points
  refine ⟨point s ∘ z,(point_injective hs).comp inj,fun k => ?_⟩
  obtain ⟨nz,hit,_⟩ := roots k
  exact ⟨off m hs nz,equilibrium hs nz hit⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice
