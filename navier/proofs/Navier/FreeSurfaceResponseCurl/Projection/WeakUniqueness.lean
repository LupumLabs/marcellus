import Navier.FreeSurfaceResponseCurl.Projection.Weak

/-! Positive definiteness on physical velocity fields gives uniqueness on the slab. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Stretching Transport Set
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def realModal (p : Parameters) (w b : DepthPolynomials) (r : ℝ) (m i : Fin 3) : PhaseVector :=
  Stretching.modalVelocity p (responseBand.frequency m) (evaluateDepth w m r)
    (evaluateDepth (differentiateDepth w) m r) (evaluateDepth b m r) i

private theorem realModal_continuous (p : Parameters) (w b : DepthPolynomials)
    (m i : Fin 3) (ph : Fin 2) : Continuous (fun r => realModal p w b r m i ph) := by
  have eval_cont (f : DepthPolynomials) (s : Fin 2) : Continuous (fun r => evaluateDepth f m r s) :=
    (f m s).continuous
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact eval_cont w ph
  · simp only [realModal, Stretching.modalVelocity, Fin.lastCases_castSucc, horizontalCoefficient, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases ph <;> simp only [phaseTurn_apply]
    · exact ((eval_cont (differentiateDepth w) 1).const_mul _).add ((eval_cont b 0).const_mul _)
    · exact ((eval_cont (differentiateDepth w) 0).neg.const_mul _).add ((eval_cont b 1).const_mul _)

private theorem kineticPair_self_eq (p : Parameters) (w b : DepthPolynomials) :
    kineticPair p (physicalVelocity p w b) (physicalVelocity p w b) =
      ∫ r in (0 : ℝ)..1, ∑ i, ∑ m, ∑ ph, (realModal p w b r m i ph) ^ 2 := by
  rw [kineticPair, columnMean_unitDepth]
  congr 1
  funext r
  simp_rw [physicalVelocity_eq_height, depthCoordinate_at]
  change normalizedMean p (fun x => ∑ i, physicalHeight p (fun m => realModal p w b r m i) x *
    physicalHeight p (fun m => realModal p w b r m i) x) = _
  rw [normalizedMean_sum]
  · simp only [physicalHeight_mean_pair, pow_two]
  · intro i
    exact (physicalHeight_continuous _ _).mul (physicalHeight_continuous _ _)

private theorem modal_zero_of_kineticPair_zero (p : Parameters) (w b : DepthPolynomials)
    (zeroPair : kineticPair p (physicalVelocity p w b) (physicalVelocity p w b) = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (m i : Fin 3) (ph : Fin 2) : realModal p w b r m i ph = 0 := by
  let f (r : ℝ) := ∑ i, ∑ m, ∑ ph, (realModal p w b r m i ph) ^ 2
  have nnPhase (r : ℝ) (i m : Fin 3) : 0 ≤ ∑ ph, (realModal p w b r m i ph) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nnMode (r : ℝ) (i : Fin 3) : 0 ≤ ∑ m, ∑ ph, (realModal p w b r m i ph) ^ 2 :=
    Finset.sum_nonneg fun m _ => nnPhase r i m
  have nn (r : ℝ) : 0 ≤ f r := Finset.sum_nonneg fun i _ => nnMode r i
  have fcont : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun ph _ =>
      (realModal_continuous p w b m i ph).pow 2
  have fr : f r = 0 := by
    by_contra nonzero
    have pos : 0 < f r := lt_of_le_of_ne (nn r) (Ne.symm nonzero)
    have integral := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (show (0 : ℝ) < 1 by norm_num) (continuous_const (y := (0 : ℝ))).continuousOn fcont.continuousOn
      (fun r _ => nn r) ⟨r, hr, pos⟩
    rw [kineticPair_self_eq] at zeroPair
    change (∫ r in (0 : ℝ)..1, f r) = 0 at zeroPair
    simp [zeroPair] at integral
  have fi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nnMode r i)).1 fr i (Finset.mem_univ i)
  have fim := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => nnPhase r i m)).1 fi m (Finset.mem_univ m)
  have fimp := (Finset.sum_eq_zero_iff_of_nonneg (fun ph _ => sq_nonneg (realModal p w b r m i ph))).1
    fim ph (Finset.mem_univ ph)
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp fimp

theorem kineticPair_self_zero_on_slab (p : Parameters) (w b : DepthPolynomials)
    (zeroPair : kineticPair p (physicalVelocity p w b) (physicalVelocity p w b) = 0)
    {z : ℝ} (hz : z ∈ Icc (-p.physical.1.depth) 0) (x : Horizontal) :
    physicalVelocity p w b z x = 0 := by
  have hr : depthCoordinate p z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hz.1]) p.physical.2.depth.le, ?_⟩
    exact (div_le_iff₀ p.physical.2.depth).mpr (by linarith [hz.2])
  funext i
  rw [physicalVelocity_eq_height]
  have modalZero : (fun m => realModal p w b (depthCoordinate p z) m i) = 0 := by
    funext m
    apply PiLp.ext
    intro ph
    exact modal_zero_of_kineticPair_zero p w b zeroPair hr m i ph
  change physicalHeight p (fun m => realModal p w b (depthCoordinate p z) m i) x = 0
  rw [modalZero]
  simp [physicalHeight, bandHeight, height_apply]

private theorem kineticPair_sub_right (p : Parameters) (a u v : SlabVelocity)
    (sa : SmoothVelocity a) (su : SmoothVelocity u) (sv : SmoothVelocity v) :
    kineticPair p a (fun z x i => u z x i - v z x i) = kineticPair p a u - kineticPair p a v := by
  unfold kineticPair
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have continuous (v : SlabVelocity) (sv : SmoothVelocity v) :
      Continuous (packed fun z x => ∑ i, a z x i * v z x i) := by
    exact continuous_finsetSum _ fun i _ => ((sa i).mul (sv i)).continuous
  exact columnMean_sub p (continuous u su) (continuous v sv)

/-- Two active velocities satisfying every physical weak equation coincide on the slab. -/
theorem kineticProjection_unique_on_slab (p : Parameters) (order : Order) (acceleration : SlabVelocity)
    (u v : RealRate)
    (hu : ∀ test : RealRate, kineticPair p (activeVelocity p order test) (activeVelocity p order u) =
      kineticPair p (activeVelocity p order test) acceleration)
    (hv : ∀ test : RealRate, kineticPair p (activeVelocity p order test) (activeVelocity p order v) =
      kineticPair p (activeVelocity p order test) acceleration)
    {z : ℝ} (hz : z ∈ Icc (-p.physical.1.depth) 0) (x : Horizontal) :
    activeVelocity p order u z x = activeVelocity p order v z x := by
  let d : RealRate := fun s m ph i => u s m ph i - v s m ph i
  let D := activeVelocity p order d
  have diff : D = fun z x i => activeVelocity p order u z x i - activeVelocity p order v z x i := by
    simpa only [D, d, neg_one_mul, sub_eq_add_neg] using activeVelocity_add_scaled p order u v (-1)
  have zeroPair : kineticPair p D D = 0 := by
    conv_lhs => arg 3; rw [diff]
    rw [kineticPair_sub_right p _ _ _ (activeVelocity_smooth p order d)
      (activeVelocity_smooth p order u) (activeVelocity_smooth p order v), hu d, hv d, sub_self]
  have zeroAt := kineticPair_self_zero_on_slab p (realActiveProfile order d .poloidal)
    (realActiveProfile order d .transverse) zeroPair hz x
  change D z x = 0 at zeroAt
  rw [diff] at zeroAt
  funext i
  exact sub_eq_zero.mp (congrFun zeroAt i)

end
end Navier.FreeSurfaceResponseCurl.Projection
