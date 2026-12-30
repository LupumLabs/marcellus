import Max.Hypotheses.PolyMax.Challenge.Mountain.Lower
import Max.Hypotheses.PolyMax.Index.Signed.Infinity

/-! # A nonzero dipole contributes no extra peak

The inverted potential after division by the radial factor is smooth
at the origin. At zero total charge its value is zero and its first
derivative is the dipole. Its positive set maps into the positive set
of the original potential.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology Real Index.Infinity Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private def atom (a y : Space) := (√(1 - 2 * ⟪a,y⟫ + ‖a‖^2 * ‖y‖^2))⁻¹

private def chart (p : Fin n → Space) (q : Fin n → ℝ) (y : Space) :=
  ∑ i, q i * atom (p i) y

private theorem smooth_chart (p : Fin n → Space) (q : Fin n → ℝ) :
    ContDiffAt ℝ 2 (chart p q) 0 := by
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_
  unfold atom
  have h : ContDiffAt ℝ 2 (fun y : Space => 1 - 2 * ⟪p i,y⟫ + ‖p i‖^2 * ‖y‖^2) 0 :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).add
      (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
  exact (h.sqrt (by simp)).inv (by simp)

private theorem slope (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) :
    fderiv ℝ (chart p q) 0 v = ⟪∑ i, q i • p i,v⟫ := by
  have derivative (a : Space) : HasFDerivAt (atom a) (innerSL ℝ a) 0 := by
    have h := ((((innerSL ℝ a).hasFDerivAt (x := 0)).const_mul 2).const_sub 1).fun_add
      ((hasStrictFDerivAt_norm_sq (0 : Space)).hasFDerivAt.const_mul (‖a‖ ^ 2))
    have t := (hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : Space) (h.sqrt (by simp))
    convert! t using 1
    ext u
    simp
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (derivative (p i)).const_mul (q i)
  unfold chart
  rw [h.fderiv]
  simp [sum_apply,sum_inner,real_inner_smul_left]

private theorem chart_zero (p : Fin n → Space) (mass : ∑ i, q i = 0) : chart p q 0 = 0 := by
  simp [chart,atom,mass]

private theorem value (p : Fin n → Space) (q : Fin n → ℝ) {x : Space} (hx : x ≠ 0) :
    chart p q (invert x) = ‖x‖ * potential q p x := by
  have hn := norm_pos_iff.mpr hx
  unfold chart potential Kelvin.potential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : 1 - 2 * ⟪p i,invert x⟫ + ‖p i‖^2 * ‖invert x‖^2 = (dist x (p i) / ‖x‖)^2 := by
    rw [norm_invert hx,invert,real_inner_smul_right,real_inner_comm x (p i),
      dist_eq_norm,div_pow,norm_sub_sq_real]
    field_simp
  rw [atom,eq,sqrt_sq (div_nonneg dist_nonneg hn.le),inv_div]
  ring

private theorem twice {x : Space} (hx : x ≠ 0) : invert (invert x) = x := by
  rw [invert,norm_invert hx,inv_pow,inv_inv,invert,smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

private theorem far : Tendsto invert (𝓝[≠] 0) (cocompact Space) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  apply (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (norm_invert hy).symm

private theorem near : Tendsto invert (cocompact Space) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_norm_cocompact_atTop.inv_tendsto_atTop.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with y hy
  exact (norm_invert (norm_pos_iff.mp hy)).symm

theorem dipole_end (mass : ∑ i, q i = 0) (dip : ∑ i, q i • p i ≠ 0) :
    EndUp p q := by
  let D := interior (insert (0:Space) (invert ⁻¹' (range p)ᶜ))
  have dom : 0 ∈ D := mem_interior_iff_mem_nhds.mpr
    (insert_mem_nhds_iff.mpr (far ((finite_range p).isCompact.compl_mem_cocompact)))
  have inc : 0 < fderiv ℝ (chart p q) 0 (∑ i, q i • p i) := by
    rw [slope]
    exact real_inner_self_pos.mpr dip
  obtain ⟨⟨s,le,loc⟩,freq⟩ := ascending isOpen_interior dom (smooth_chart p q) inc
  let g (y : Space) : Sphere := invert y
  let A := {y ∈ D | chart p q 0 < chart p q y}
  let B := {z ∈ univ | height p q OnePoint.infty < height p q z}
  have nz {y} (hy : y ∈ A) : y ≠ 0 := fun e => hy.2.ne (e ▸ rfl)
  have sub : MapsTo g A B := by
    intro y hy
    have off : invert y ∉ range p := (interior_subset hy.1).resolve_left (nz hy)
    have ne : invert y ≠ 0 := by
      rw [← norm_ne_zero_iff,norm_invert (nz hy)]
      exact inv_ne_zero (norm_ne_zero_iff.mpr (nz hy))
    have pos := hy.2
    rw [chart_zero p mass,← twice (nz hy),value p q ne] at pos
    refine ⟨mem_univ _,?_⟩
    change 0 < height p q (invert y)
    rw [ordinary off,arctan_pos]
    exact pos_of_mul_pos_right pos (norm_nonneg _)
  have con : ContinuousOn g A := by
    intro y hy
    have h : ContinuousAt invert y := by
      unfold invert
      fun_prop (disch := exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nz hy)))
    exact (OnePoint.continuous_coe.continuousAt.comp h).continuousWithinAt
  constructor
  · classical
    refine ⟨s.image g,Finset.card_image_le.trans le,?_⟩
    rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact,eventually_sup,eventually_map]
    refine ⟨?_,eventually_pure.mpr (fun h => (lt_irrefl _ h).elim)⟩
    filter_upwards [near.eventually loc,(finite_range p).isCompact.compl_mem_cocompact,
      tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x h off hx up
    have xn := norm_pos_iff.mp hx
    change 0 < height p q x at up
    rw [ordinary off,arctan_pos] at up
    obtain ⟨a,ha,hit⟩ := h (by rw [chart_zero p mass,value p q xn]; exact mul_pos hx up)
    have piece : IsPreconnected (connectedComponentIn A a) := isPreconnected_connectedComponentIn
    have lift := piece.image g (con.mono (connectedComponentIn_subset A a))
    have base : a ∈ A := connectedComponentIn_nonempty_iff.mp ⟨_,hit⟩
    refine ⟨g a,Finset.mem_image_of_mem g ha,lift.subset_connectedComponentIn (F := B)
      (mem_image_of_mem g (mem_connectedComponentIn base))
      (image_subset_iff.mpr (fun _ hy => sub (connectedComponentIn_subset A a hy))) ?_⟩
    exact ⟨invert x,hit,congrArg OnePoint.some (twice xn)⟩
  · have t : Tendsto g (𝓝[≠] 0) (𝓝 (OnePoint.infty : Sphere)) :=
      (OnePoint.tendsto_coe_infty.comp (by rw [coclosedCompact_eq_cocompact]; exact far))
    apply t.frequently
    rw [frequently_nhdsWithin_iff]
    exact (freq.and_eventually (isOpen_interior.eventually_mem dom)).mono
      fun _ h => ⟨(sub ⟨h.2,h.1⟩).2,nz ⟨h.2,h.1⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
