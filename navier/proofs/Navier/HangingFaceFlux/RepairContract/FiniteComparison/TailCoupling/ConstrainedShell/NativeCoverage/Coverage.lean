import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Gluing
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Elimination

/-! Rotation identifies the actual polynomial native space with glued intact-cell streams. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open MeasureTheory Polynomial Finset Matrix RectangularSweep RangeCertificate PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep.Reflection (square State)
open PhysicalMovingQuotient

def chart (c : Fin 5) (s t : ℝ) : ℂ := let K := square (packetCellToSweep c)
  ⟨K.left+K.side*s,K.bottom+K.side*t⟩

private theorem chart_x (c : Fin 5) (s t : ℝ) :
    HasDerivAt (fun x => chart c x t) (side c • (1:ℂ)) s := by
  let K := square (packetCellToSweep c)
  have line (a b : ℝ) : chart c a b =
      ((K.left+K.side*a : ℝ):ℂ)+((K.bottom+K.side*b : ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [chart,K]
  simp_rw [line]
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id s).const_mul K.side).const_add K.left)
  simpa [K] using h.add_const (((K.bottom+K.side*t : ℝ):ℂ)*Complex.I)

private theorem chart_y (c : Fin 5) (s t : ℝ) :
    HasDerivAt (fun y => chart c s y) (side c • Complex.I) t := by
  let K := square (packetCellToSweep c)
  have line (a b : ℝ) : chart c a b =
      ((K.left+K.side*a : ℝ):ℂ)+((K.bottom+K.side*b : ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [chart,K]
  simp_rw [line]
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).const_mul K.side).const_add K.bottom)
  simpa [K,Complex.real_smul] using
    (h.mul_const Complex.I).const_add ((K.left+K.side*s : ℝ):ℂ)

theorem rot_state {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    Reflection.rot (state ξ (packetCellToSweep c)) (chart c s t) =
      ⟨velocity ξ c 0 s t,velocity ξ c 1 s t⟩ := by
  let u := state ξ (packetCellToSweep c)
  let D := fderiv ℝ u.val (chart c s t)
  have ku := (Reflection.stream_smooth u).differentiable one_ne_zero (chart c s t)
  have hx : HasDerivAt (fun x => potential ξ c x t) (side c*D 1) s := by
    simp_rw [← view_state]
    change HasDerivAt (u.val ∘ fun x => chart c x t) _ s
    simpa only [D,map_smul,smul_eq_mul] using ku.hasFDerivAt.comp_hasDerivAt s (chart_x c s t)
  have hy : HasDerivAt (potential ξ c s) (side c*D Complex.I) t := by
    change HasDerivAt (fun y => potential ξ c s y) _ t
    simp_rw [← view_state]
    change HasDerivAt (u.val ∘ chart c s) _ t
    simpa only [D,map_smul,smul_eq_mul] using ku.hasFDerivAt.comp_hasDerivAt t (chart_y c s t)
  have dx := hx.unique (potential_x hξ c s t)
  have dy := hy.unique (potential_y hξ c s t)
  have hs := (square (packetCellToSweep c)).side_pos.ne'
  change (⟨D Complex.I,-D 1⟩:ℂ)=_
  apply Complex.ext
  · exact mul_left_cancel₀ hs dy
  · change -D 1=_
    have eqn : D 1= -velocity ξ c 1 s t := mul_left_cancel₀ hs (by linarith only [dx])
    rw [eqn,neg_neg]

theorem field_state {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) :
    Reflection.field (state ξ)=evalRTk k ξ := by
  apply WithLp.ofLp_injective
  funext d
  obtain ⟨c,rfl⟩ := packetCellToSweep.surjective d
  let d := packetCellToSweep c
  have ha : ((Reflection.field (state ξ) d : Reflection.V d) : ℂ → ℂ) =ᵐ[volume.restrict (square d).cell]
      Reflection.rot (state ξ d) := by
    unfold Reflection.field Reflection.fieldCell
    apply MemLp.coeFn_toLp
    have hc := Reflection.rot_continuous (state ξ d)
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      ((square d).integrable_cell (hc.norm.pow 2).continuousOn)
  apply Lp.ext
  filter_upwards [ha,evalRTk_ae k ξ d] with z hs he
  rw [hs,he]
  have hz : chart c (locX d z) (locY d z)=z := by
    apply Complex.ext <;> simp [chart,locX,locY,d,mul_comm (square _).side,
      div_mul_cancel₀ _ (square _).side_pos.ne']
  change Reflection.rot (state ξ (packetCellToSweep c)) z=⟨velocity ξ c 0 (locX d z) (locY d z),
    velocity ξ c 1 (locX d z) (locY d z)⟩
  simpa only [hz] using rot_state hξ c (locX d z) (locY d z)

/-- The real span of the rational padded kernel is taken in this physical stream image. -/
def streamImage (k : ℕ) := (capped (k+1) ⊓ Reflection.Glued).map Reflection.field

private theorem rational_parts {ι : Type*} [Finite ι] (x : ι → ℝ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ξ : Fin n → ι → ℚ), LinearIndependent ℚ w ∧
      x=∑ j, w j • (fun i => (ξ j i : ℝ)) := by
  let S := Submodule.span ℚ (Set.range x)
  letI : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ S
  let e (i : ι) : S := ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩
  refine ⟨_,fun j => (b j : ℝ),fun j i => b.repr (e i) j,
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype S),?_⟩
  funext i
  simpa only [map_sum,map_smul,Submodule.subtype_apply,Finset.sum_apply,Pi.smul_apply,
    Rat.smul_def,smul_eq_mul,mul_comm,e] using (congrArg S.subtype (b.sum_repr (e i))).symm

theorem real_padded_reconstruction {k : ℕ} (y : Fin (fieldSize five.rects.length k) → ℝ)
    (hw : evalRTkReal k y ∈ RT0Weak.weakKernel) : evalRTkReal k y ∈ streamImage k := by
  obtain ⟨m,w,ξ,li,hy⟩ := rational_parts y
  let A := padded five k (nativeRows five k)
  have hz : (A.map (Rat.castHom ℝ)) *ᵥ y=0 := (nativeKernelReal_iff k y).2 hw
  have hn (j : Fin m) : ξ j ∈ nativeKernel five k := by
    change A *ᵥ ξ j=0
    funext r
    have eqn : (A.map (Rat.castHom ℝ) *ᵥ y) r=0 := congrFun hz r
    rw [← Matrix.mulVecLin_apply,hy,map_sum] at eqn
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply] at eqn
    have cast (l : Fin m) : ((A *ᵥ ξ l) r : ℝ) =
        (A.map (Rat.castHom ℝ) *ᵥ fun i => (ξ l i : ℝ)) r := RingHom.map_mulVec (Rat.castHom ℝ) A (ξ l) r
    simp_rw [← cast] at eqn
    exact Fintype.linearIndependent_iff.mp li (fun l => (A *ᵥ ξ l) r)
      (by simpa only [Rat.smul_def,mul_comm] using eqn) j
  rw [hy,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul,evalRTkReal_cast]
  exact Submodule.smul_mem _ _ ⟨state (ξ j),⟨state_caps _,state_glued (hn j)⟩,field_state (hn j)⟩

/-- The measured weak native space is exactly the rotated zero-exterior scalar polynomial space
on the original five cells. This includes real coefficient vectors at every registered order. -/
theorem native_eq_streamImage (k : ℕ) : nativeSpace k=streamImage k := by
  apply le_antisymm
  · rintro _ ⟨⟨y,rfl⟩,hw⟩
    rw [← evalRTkReal_compact] at hw ⊢
    exact real_padded_reconstruction _ hw
  · rintro _ ⟨u,⟨hc,hg⟩,rfl⟩
    exact ⟨field_capped hc,WeakSpace.gluedCurlClosure_le_weakKernel
      ((Reflection.Glued.map Reflection.field).le_topologicalClosure ⟨u,hg,rfl⟩)⟩

theorem native_coverage (n : ℕ) :
    nativeSpace (n+1) ≤ streamSpan n ⊔ (evaluate n).range := by
  rw [native_eq_streamImage]
  rintro _ ⟨u,⟨hc,hg⟩,rfl⟩
  exact capped_glued_field n hc hg

theorem unitFiber_eq_native (n : ℕ) : unitFiber n=nativeUnitFiber n :=
  unitFiber_eq_native_of_stream_span n (native_coverage n)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
