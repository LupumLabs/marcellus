import Max.Remeshing.TetrahedronMoments

/-! Scalar integration by parts on an affine tetrahedron, with a common
ordered reference triangle for the four surface terms. -/

namespace Max.TetrahedronGreen

open MeasureTheory TetrahedronMoments

set_option autoImplicit false

noncomputable section

abbrev FacePoint := ℝ × ℝ
def faceReference : Set FacePoint := triangle 1

/-- Omit vertex i and give the other vertices, in increasing order, the
weights (1−u−v,u,v). The tetrahedron vertices are the origin and the axes. -/
def referenceFacet (i : Fin 4) (q : FacePoint) : Point :=
  ![(1 - q.1 - q.2, q.1, q.2), (0, q.1, q.2), (q.1, 0, q.2), (q.1, q.2, 0)] i

def weightDerivative (i : Fin 4) (v : Point) : ℝ := ![-v.1-v.2.1-v.2.2, v.1, v.2.1, v.2.2] i

theorem facet_interpolation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : Fin 4) (q : FacePoint) (w : Fin 4 → V) :
    ∑ j, barycentric (referenceFacet i q) j • w j =
      ∑ k : Fin 3, (![1 - q.1 - q.2, q.1, q.2] : Fin 3 → ℝ) k • w (i.succAbove k) := by
  have omitted : barycentric (referenceFacet i q) i = 0 := by
    fin_cases i <;> simp [barycentric, referenceFacet, Matrix.cons_val]; ring
  have retained (k : Fin 3) : barycentric (referenceFacet i q) (i.succAbove k) =
      (![1 - q.1 - q.2, q.1, q.2] : Fin 3 → ℝ) k := by
    fin_cases i <;> fin_cases k <;> try rfl
    · change 1 - 0 - q.1 - q.2 = 1 - q.1 - q.2
      ring
    · change 1 - q.1 - 0 - q.2 = 1 - q.1 - q.2
      ring
    · change 1 - q.1 - q.2 - 0 = 1 - q.1 - q.2
      ring
  rw [Fin.sum_univ_succAbove _ i, omitted, zero_smul, zero_add]
  simp only [retained]

private theorem triangle_integral {g : FacePoint → ℝ} (hg : Continuous g) :
    (∫ q in faceReference, g q) = ∫ x in (0 : ℝ)..1, ∫ y in 0..1-x, g (x,y) :=
  integral_triangle 1 zero_le_one hg

theorem faceReference_isCompact : IsCompact faceReference := by
  apply ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩

theorem faceReference_integrable {g : FacePoint → ℝ} (hg : Continuous g) :
    IntegrableOn g faceReference := hg.continuousOn.integrableOn_compact faceReference_isCompact

private theorem integral_invariant {E : Type*} [MeasureSpace E] (T : E ≃ᵐ E)
    (pres : MeasurePreserving T) (s : Set E) (hs : T ⁻¹' s = s) (g : E → ℝ) :
    (∫ x in s, g (T x)) = ∫ x in s, g x := by
  have h := pres.restrict_preimage_emb T.measurableEmbedding s
  rw [hs] at h
  exact h.integral_comp T.measurableEmbedding g

private theorem triangle_swap (g : FacePoint → ℝ) :
    (∫ q in faceReference, g (q.2,q.1)) = ∫ q in faceReference, g q := by
  apply integral_invariant (MeasurableEquiv.prodComm : FacePoint ≃ᵐ FacePoint) Measure.measurePreserving_swap
  ext ⟨x,y⟩
  change (0 ≤ y ∧ 0 ≤ x ∧ y+x ≤ 1) ↔ (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1)
  rw [add_comm y]; tauto

private theorem triangle_reflect (g : FacePoint → ℝ) (hg : Continuous g) :
    (∫ q in faceReference, g (q.1,1-q.1-q.2)) = ∫ q in faceReference, g q := by
  have reflected : Continuous (fun q : FacePoint => g (q.1,1-q.1-q.2)) := hg.comp (by fun_prop)
  rw [triangle_integral reflected, triangle_integral hg]
  apply intervalIntegral.integral_congr
  intro x _
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-x) (fun y => g (x,y)) (1-x))

private def cycleFace (q : FacePoint) : FacePoint := (q.2,1-q.1-q.2)

private theorem triangle_cycle (g : FacePoint → ℝ) (hg : Continuous g) :
    (∫ q in faceReference, g (cycleFace q)) = ∫ q in faceReference, g q := by
  calc
    _ = ∫ q in faceReference, g (q.2,1-q.2-q.1) := by
      apply setIntegral_congr_fun (s := faceReference) ?_ (fun q _ => ?_)
      · exact (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
      · unfold cycleFace; congr 2; ring
    _ = ∫ q in faceReference, g (q.1,1-q.1-q.2) := triangle_swap (fun q => g (q.1,1-q.1-q.2))
    _ = _ := triangle_reflect g hg

private def cycle : Point ≃L[ℝ] Point :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)

private theorem tetrahedron_cycle (g : Point → ℝ) :
    (∫ p in reference, g (cycle p)) = ∫ p in reference, g p := by
  let T : Point ≃ᵐ Point := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have pres : MeasurePreserving T :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  apply integral_invariant T pres
  ext ⟨x,y,z⟩
  change (0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ x ∧ y+z+x ≤ 1) ↔ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1)
  rw [show y+z+x=x+y+z by ring]; tauto

private theorem slice_integral (g h : Point → ℝ) (hg : Continuous g) (hh : Continuous h)
    (derivative : ∀ x y z : ℝ, HasDerivAt (fun t => g (x,y,t)) (h (x,y,z)) z) :
    (∫ p in reference, h p) =
      (∫ q in faceReference, g (q.1,q.2,1-q.1-q.2)) - ∫ q in faceReference, g (q.1,q.2,0) := by
  have upper : Continuous (fun q : FacePoint => g (q.1,q.2,1-q.1-q.2)) := hg.comp (by fun_prop)
  have lower : Continuous (fun q : FacePoint => g (q.1,q.2,0)) := hg.comp (by fun_prop)
  have inner (x y : ℝ) :
      (∫ z in 0..1-x-y, h (x,y,z)) = g (x,y,1-x-y) - g (x,y,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => derivative x y z)
      ((hh.comp (show Continuous (fun z : ℝ => (x,y,z)) by fun_prop)).intervalIntegrable _ _)
  rw [integral_reference hh, ← integral_sub (faceReference_integrable upper) (faceReference_integrable lower),
    triangle_integral (upper.sub lower)]
  simp only [inner]

private theorem slice_direction (T : Point →L[ℝ] Point) (f : Point → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ p in reference, fderiv ℝ f (T p) (T (0,0,1))) =
      (∫ q in faceReference, f (T (q.1,q.2,1-q.1-q.2))) -
        ∫ q in faceReference, f (T (q.1,q.2,0)) := by
  apply slice_integral (fun p => f (T p)) _ (hf.continuous.comp T.continuous)
    (((hf.continuous_fderiv (by norm_num)).comp T.continuous).clm_apply continuous_const)
  intro x y z
  have path : HasDerivAt (fun t : ℝ => (x,y,t)) ((0,0,1) : Point) z :=
    (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt z
    (T.hasFDerivAt.comp_hasDerivAt z path))

private theorem top_integrals (f : Point → ℝ) (hf : Continuous f) :
    ((∫ q in faceReference, f (q.1,q.2,1-q.1-q.2)) =
      ∫ q in faceReference, f (referenceFacet 0 q)) ∧
    ((∫ q in faceReference, f (q.2,1-q.1-q.2,q.1)) =
      ∫ q in faceReference, f (referenceFacet 0 q)) := by
  have cancel (x y : ℝ) : 1 - y - (1-x-y) = x := by ring
  have h := triangle_cycle (fun q => f (1-q.1-q.2,q.1,q.2)) (hf.comp (by fun_prop))
  have h' := triangle_cycle (fun q => f (q.1,q.2,1-q.1-q.2)) (hf.comp (by fun_prop))
  simp only [cycleFace, cancel] at h h'
  exact ⟨h, h'.trans h⟩

/-- Directional integration by parts on the unit reference tetrahedron. -/
theorem reference_directional_integral (f : Point → ℝ) (hf : ContDiff ℝ 1 f) (v : Point) :
    (∫ p in reference, fderiv ℝ f p v) =
      ∑ i : Fin 4, (-weightDerivative i v) * ∫ q in faceReference, f (referenceFacet i q) := by
  let I (w : Point) := ∫ p in reference, fderiv ℝ f p w
  let F (i : Fin 4) := ∫ q in faceReference, f (referenceFacet i q)
  obtain ⟨top, top'⟩ := top_integrals f hf.continuous
  have dz : I (0,0,1) = F 0 - F 3 := calc
    _ = (∫ q in faceReference, f (q.1,q.2,1-q.1-q.2)) -
        ∫ q in faceReference, f (q.1,q.2,0) := slice_direction (ContinuousLinearMap.id ℝ Point) f hf
    _ = _ := congrArg (· - F 3) top
  have dy : I (0,1,0) = F 0 - F 2 := calc
    _ = ∫ p in reference, fderiv ℝ f (cycle p) (0,1,0) :=
      (tetrahedron_cycle (fun p => fderiv ℝ f p (0,1,0))).symm
    _ = (∫ q in faceReference, f (q.2,1-q.1-q.2,q.1)) -
        ∫ q in faceReference, f (q.2,0,q.1) := slice_direction cycle.toContinuousLinearMap f hf
    _ = _ := congrArg₂ (· - ·) top' (triangle_swap (fun q => f (q.1,0,q.2)))
  have dx : I (1,0,0) = F 0 - F 1 := calc
    _ = ∫ p in reference, fderiv ℝ f (cycle p) (1,0,0) :=
      (tetrahedron_cycle (fun p => fderiv ℝ f p (1,0,0))).symm
    _ = ∫ p in reference, fderiv ℝ f (cycle (cycle p)) (1,0,0) :=
      (tetrahedron_cycle (fun p => fderiv ℝ f (cycle p) (1,0,0))).symm
    _ = _ := slice_direction (cycle.toContinuousLinearMap.comp cycle.toContinuousLinearMap) f hf
  have decomp (p : Point) : fderiv ℝ f p v =
      v.1 * fderiv ℝ f p (1,0,0) + v.2.1 * fderiv ℝ f p (0,1,0) +
      v.2.2 * fderiv ℝ f p (0,0,1) := by
    calc
      _ = fderiv ℝ f p (v.1 • (1,0,0) + v.2.1 • (0,1,0) + v.2.2 • (0,0,1)) :=
        congrArg _ (by ext <;> simp)
      _ = _ := by rw [map_add, map_add, map_smul, map_smul, map_smul]; rfl
  have integ (w : Point) : IntegrableOn (fun p => fderiv ℝ f p w) reference :=
    integrableOn_reference ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hx := (integ (1,0,0)).const_mul v.1
  have hy := (integ (0,1,0)).const_mul v.2.1
  have hz := (integ (0,0,1)).const_mul v.2.2
  have hxy : IntegrableOn (fun p => v.1 * fderiv ℝ f p (1,0,0) + v.2.1 * fderiv ℝ f p (0,1,0))
      reference := hx.add hy
  simp_rw [decomp]
  rw [integral_add hxy hz, integral_add hx hy]
  simp only [integral_const_mul]
  change v.1 * I (1,0,0) + v.2.1 * I (0,1,0) + v.2.2 * I (0,0,1) = ∑ i, _ * F i
  rw [dx,dy,dz, Fin.sum_univ_four]
  change _ = -(-v.1-v.2.1-v.2.2)* F 0 + -v.1*F 1 + -v.2.1*F 2 + -v.2.2*F 3
  ring

/-- The directional integral over an affine tetrahedron as four oriented
integrals over the same reference triangle. -/
theorem affine_directional_integral (A : Point ≃L[ℝ] Point) (o v : Point) (f : Point → ℝ)
    (hf : ContDiff ℝ 1 f) :
    (∫ p in (fun t => A t + o) '' reference, fderiv ℝ f p v) =
      ∑ i : Fin 4, (-|A.toContinuousLinearMap.det| * weightDerivative i (A.symm v)) *
        ∫ q in faceReference, f (A (referenceFacet i q) + o) := by
  let g (p : Point) := f (A p + o)
  have hg : ContDiff ℝ 1 g := hf.comp (A.contDiff.add contDiff_const)
  have deriv (p : Point) : fderiv ℝ g p (A.symm v) = fderiv ℝ f (A p + o) v := by
    have h := ((hf.differentiable (by norm_num) (A p + o)).hasFDerivAt.comp p
      (A.toContinuousLinearMap.hasFDerivAt.add_const o)).fderiv
    calc
      _ = (fderiv ℝ f (A p + o)) (A (A.symm v)) :=
        congrArg (fun L : Point →L[ℝ] ℝ => L (A.symm v)) h
      _ = _ := by rw [A.apply_symm_apply]
  rw [integral_affine_image]
  simp_rw [← deriv]
  rw [reference_directional_integral g hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [g]
  ring

end

end Max.TetrahedronGreen

/-- info: 'Max.TetrahedronGreen.affine_directional_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TetrahedronGreen.affine_directional_integral
