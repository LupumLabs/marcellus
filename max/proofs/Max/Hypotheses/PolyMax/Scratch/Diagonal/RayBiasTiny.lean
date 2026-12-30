import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasReach

/-! # Near the five-site fold both scale tests fail

On an explicit Borel neighborhood, the unsigned slope scale and every
eligible signed monopole have size at least one sixteenth. The field
and spatial radius may be required to lie below arbitrary thresholds.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTiny

open Electrostatics RayBiasSites Resolution.SplitScale Finset
open RaySplit RayDipoleInside RayDipoleFee Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {x : Space} {t B δ : ℝ} {i : Fin 5} {s : Finset (Fin 5)}

def tiny (t B δ : ℝ) : Set Space :=
  {x | ‖x‖ < 1/2 ∧ ‖x‖ < δ ∧ ‖field sites (charges t) x‖ < δ ∧
    B * ‖field sites (charges t) x‖ < 1/16}

theorem measurable (t B δ : ℝ) : MeasurableSet (tiny t B δ) := by
  have hf := (RayReached.field_measurable sites (charges t)).norm
  exact (measurableSet_lt measurable_norm measurable_const).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt hf measurable_const).inter
        (measurableSet_lt (measurable_const.mul hf) measurable_const)))

theorem neighborhood (B : ℝ) (small : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, |t| < R → ∀ x, ‖x‖ < R → x ∈ tiny t B δ := by
  let g (y : ℝ × Space) := (charges y.1,y.2)
  have hg : ContinuousAt g 0 := ((varying.comp continuous_fst).prodMk continuous_snd).continuousAt
  have c0 : ContinuousAt (fun a : (Fin 5 → ℝ) × Space => field sites a.1 a.2) (g 0) :=
    RayBiasShield.joint off (charges 0)
  have h : ContinuousAt (fun y : ℝ × Space => ‖field sites (charges y.1) y.2‖) 0 :=
    (c0.comp hg).norm
  have near : ∀ᶠ y : ℝ × Space in 𝓝 0, y.2 ∈ tiny y.1 B δ := by
    have c := (continuous_snd (X := ℝ) (Y := Space)).norm.continuousAt (x := (0:ℝ×Space))
    exact (c.eventually (gt_mem_nhds (by norm_num))).and
      ((c.eventually (gt_mem_nhds (by simpa))).and
        ((h.eventually (gt_mem_nhds (by simpa [zero]))).and
          ((continuousAt_const.mul h).eventually (gt_mem_nhds (by norm_num [zero])))))
  obtain ⟨r,pos,inside⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨r,pos,fun t ht x hx => inside (y := (t,x)) ?_⟩
  simpa [dist_zero_right,Prod.norm_def,Real.norm_eq_abs] using And.intro ht hx

theorem upper (close : ‖x‖ < 1/2) : dist x (sites 0) ≤ 2 := by
  have h := dist_triangle x 0 (sites 0)
  rw [dist_zero_right,radius,show radii 0 = 1 from rfl] at h
  linarith

theorem unsigned (close : ‖x‖ < 1/2) (t : ℝ) :
    1/16 ≤ gap sites x * Conditioned.slope sites (charges t) x := by
  have low : 1/2 ≤ gap sites x := by
    apply le_inf'
    intro j _
    have h := dist_triangle 0 x (sites j)
    rw [radius,dist_zero_left] at h
    have : 1 ≤ radii j := by fin_cases j <;> norm_num [radii]
    linarith
  have lower : 1/8 ≤ Conditioned.slope sites (charges t) x := by
    apply le_trans _ (single_le_sum (f := fun j => |charges t j| / dist x (sites j)^3)
      (fun _ _ => by positivity) (mem_univ 0))
    have p : 0 < dist x (sites 0) := (by norm_num : (0:ℝ) < 1/2).trans_le
      (low.trans (nearest sites x 0))
    change 1/8 ≤ |(1:ℝ)| / _
    rw [abs_one,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ dist_nonneg (upper close) 3]
  exact (by norm_num : (1:ℝ)/16 = 1/2*(1/8)).trans_le
    (mul_le_mul low lower (by norm_num) (by positivity))

theorem signed (close : ‖x‖ < 1/2) (short : t < 1/16)
    (h : Layout sites x (sites i) s) :
    1/16 ≤ RayDipoleFee.scale sites (charges t) (sites i) s x := by
  have mem : i ∈ s := by
    by_contra bad
    have e := h.far i (mem_compl.mpr bad)
    rw [dist_self] at e
    linarith only [e,h.pos]
  have net_low : 1/4 ≤ net (charges t) s := (lower short i).trans
    (single_le_sum (f := charges t) (fun j _ => (pos short j).le) mem)
  have d : dist x (sites i)^2 ≤ 2^2 :=
    pow_le_pow_left₀ dist_nonneg ((h.least 0).trans (upper close)) _
  refine le_trans ?_ (le_max_left ..)
  rw [le_div_iff₀ (pow_pos h.pos _)]
  linarith only [d,net_low,le_abs_self (net (charges t) s)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTiny
