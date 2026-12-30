import Max.Hypotheses.PolyMax.Sheet.Selective.Support

/-! # Simultaneous stability across all sign choices

The exceptional windows are uniform on a neighborhood of the background
in strength space. Every open set of strengths contains rational vectors
regular on every sheet, with nonzero entries and all signed masses nonzero.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Selective

open Electrostatics Realization Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {N : ℕ} {p : Fin N → Space} {w : Fin N → ℝ}

private theorem transform_continuous (s : Signs N) :
    Continuous (fun q : Fin N → ℝ => charges q s) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

private def transform (s : Signs N) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) where
  toFun q := charges q s
  invFun q := charges q s
  left_inv q := by ext i; cases h : s i <;> simp [charges,polarity,h]
  right_inv q := by ext i; cases h : s i <;> simp [charges,polarity,h]
  continuous_toFun := transform_continuous s
  continuous_invFun := transform_continuous s

private def regularSet (p : Fin N → Space) : Set (Fin N → ℝ) :=
  {q | (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧ {x | Equilibrium p q x}.Finite ∧
    ∀ x, Equilibrium p q x → Nondegenerate p q x}

private theorem open_regular [NeZero N] (hp : Function.Injective p) :
    IsOpen (regularSet p) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨nz,mass,_,reg⟩
  have nonzero : ∀ᶠ r in 𝓝 q, ∀ i, r i ≠ 0 := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually_ne (nz i)
  have total : Continuous (fun r : Fin N → ℝ => ∑ i, r i) := by fun_prop
  filter_upwards [nonzero,total.continuousAt.eventually_ne mass,
    (signed_exact_count hp nz mass reg).2] with r hr hm h
  exact ⟨hr,hm,h.1,h.2.2⟩

/-- All sheets, including the two constant ones, can be made regular
and nonneutral by arbitrarily small rational changes of strengths. -/
theorem frequently_regular [NeZero N] (sites : RationalSites p) (q : Fin N → ℝ) :
    ∃ᶠ r in 𝓝 q, ∀ s : Signs N, RegularWeights p (charges r s) := by
  have dense : Dense (regularSet p) := fun y => mem_closure_iff_frequently.mpr
    ((frequently_regular_signed_weights sites.span sites.inj y).mono fun _ h => h.2)
  let A (s : Signs N) := transform s ⁻¹' regularSet p
  have op (s : Signs N) : IsOpen (A s) :=
    (open_regular sites.inj).preimage (transform s).continuous
  have all : Dense (⋂ s, A s) := dense_iInter_of_isOpen op fun s =>
    dense.preimage (transform s).isOpenMap
  have rat : DenseRange (fun (v : Fin N → ℚ) i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin N => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  rw [← frequently_frequently_nhds]
  refine (mem_closure_iff_frequently.mp (all q)).mono fun r hr => ?_
  refine ((mem_closure_iff_frequently.mp (rat r)).and_eventually
    ((isOpen_iInter_of_finite op).mem_nhds hr)).mono ?_
  rintro _ ⟨⟨v,rfl⟩,hv⟩ s
  obtain ⟨nz,mass,fin,reg⟩ := Set.mem_iInter.mp hv s
  refine ⟨⟨fun i => if s i then v i else -v i,?_⟩,nz,mass,fin,reg⟩
  ext i
  cases h : s i <;> simp [charges,polarity,h]

private theorem field_ne (unit : ∀ i, ‖p i‖ = 1)
    (h : ∃ j, (∑ i, w i * p i j) ≠ 0) : field p w 0 ≠ 0 := by
  obtain ⟨j,ne⟩ := h
  intro eq
  apply ne
  have a := congrArg (fun y : Space => y j) eq
  simpa [field_eq,weight,dist_zero_left,unit,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply] using a

/-- Every equilibrium on every nonconstant re-signing remains in a fixed
annulus, uniformly over an open neighborhood of the background strengths. -/
theorem Selects.annulus [NeZero N] (sel : Selects p w) (unit : ∀ i, ‖p i‖ = 1) :
    ∃ r R : ℝ, 0 < r ∧ 1 < R ∧ ∀ᶠ q in 𝓝 w, ∀ s : Signs N, Mixed s →
      ∀ x, Equilibrium p (charges q s) x → r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  have away (i) : (0 : Space) ≠ p i := by
    intro eq
    simpa [← eq] using unit i
  have inside : ∀ᶠ z in 𝓝 (w,(0 : Space)), ∀ s : Signs N, Mixed s →
      field p (charges z.1 s) z.2 ≠ 0 := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : Mixed s
    · have c : Continuous (fun z : (Fin N → ℝ) × Space => (charges z.1 s,z.2)) :=
        ((transform_continuous s).comp continuous_fst).prodMk continuous_snd
      have smooth := (contDiffAt_uncurry_field (q := charges w s) away).continuousAt
      have cont : ContinuousAt (fun z : (Fin N → ℝ) × Space => field p (charges z.1 s) z.2)
          (w,0) := smooth.comp (x := (w,0)) (g := Function.uncurry (field p))
        (f := fun z : (Fin N → ℝ) × Space => (charges z.1 s,z.2)) c.continuousAt
      exact (cont.eventually_ne (field_ne unit (sel s h).2)).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ mixed => (h mixed).elim
  obtain ⟨U,hU,V,hV,good⟩ := mem_nhds_prod_iff.mp inside
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp hV
  have outside : ∀ᶠ R in atTop, ∀ s : Signs N, ∀ᶠ q in 𝓝 w, Mixed s →
      ∀ x, Equilibrium p (charges q s) x → ‖x‖ ≤ R := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : Mixed s
    · obtain ⟨R,_,near⟩ := exterior_exclusion p (sel s h).1
      have fix : Continuous (fun q : Fin N → ℝ => (p,charges q s)) :=
        continuous_const.prodMk (transform_continuous s)
      filter_upwards [eventually_ge_atTop R] with B big
      exact (fix.continuousAt.eventually near).mono fun _ hb _ x hx => (hb x hx).trans big
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ mixed => (h mixed).elim
  obtain ⟨R,far,h⟩ := (outside.and (eventually_gt_atTop 1)).exists
  refine ⟨r,R,pos,h,?_⟩
  filter_upwards [hU,eventually_all.mpr far] with q hq bound s hs x hx
  refine ⟨le_of_not_gt fun lt => ?_, bound s hs x hx⟩
  have hxV := small (by simpa using lt : x ∈ Metric.ball (0 : Space) r)
  exact good (a := (q,x)) ⟨hq,hxV⟩ s hs hx.2

end
end Max.Hypotheses.PolyMax.Sheet.Selective
