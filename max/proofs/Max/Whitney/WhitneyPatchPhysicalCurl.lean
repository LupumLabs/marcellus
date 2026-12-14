import Max.Whitney.WhitneyPatchFrame

/-! Local and global physical curl forms in one oriented Whitney edge frame. -/

namespace Max.WhitneyPatchPhysicalCurl

open MeasureTheory TetrahedronMoments AffineTetrahedralOverlap WhitneyTetrahedralMoments WhitneyPatchFrame

set_option autoImplicit false

noncomputable section

variable {C E : Type*} {cells : C → Tet} [Fintype E] (frame : Frame cells E)

/-- Curl Gram on the active coordinates of the owned cells, using zero extension in the common frame. -/
def localCurl (ownedCells : Finset C) (h : ℝ) :
    LinearMap.BilinForm ℝ (frame.active ownedCells → ℝ) :=
  (patchCurlForm cells frame.incident ownedCells h).compl₁₂
    (extend (frame.active ownedCells)) (extend (frame.active ownedCells))

theorem localCurl_isPosSemidef (ownedCells : Finset C) (h : ℝ) (hh : 0 < h) :
    (localCurl frame ownedCells h).IsPosSemidef := by
  have H := patchCurlForm_isPosSemidef cells frame.incident ownedCells h hh
  exact ⟨⟨fun x y => H.isSymm.eq (extend _ x) (extend _ y)⟩,
    ⟨fun x => H.isNonneg.nonneg (extend _ x)⟩⟩

private theorem curlRow_restrict {s : Finset C} {c : C} (hc : c ∈ s) (k : Fin 3) (x : E → ℝ) :
    curlRow cells frame.incident c k (extend (frame.active s) (fun e => x e.val)) =
      curlRow cells frame.incident c k x := by
  classical
  simp only [curlRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ frame.active s
  · simp [he]
  · simp [frame.absent hc he, curlColumnQ]

theorem localCurl_restrict (s : Finset C) (h : ℝ) (x y : E → ℝ) :
    localCurl frame s h (fun e => x e.val) (fun e => y e.val) =
      patchCurlForm cells frame.incident s h x y := by
  simp only [localCurl, LinearMap.compl₁₂_apply, patchCurlForm_apply]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [curlRow_restrict frame hc]

/-- Each cell has exactly one owner, and every active edge is restricted in the common orientation. -/
theorem partition_curl [Fintype C] (owner : C → Bool) (h : ℝ) (x y : E → ℝ) :
    localCurl frame (owned owner false) h (fun e => x e.val) (fun e => y e.val) +
    localCurl frame (owned owner true) h (fun e => x e.val) (fun e => y e.val) =
      patchCurlForm cells frame.incident Finset.univ h x y := by
  simp only [localCurl_restrict, patchCurlForm_apply]
  apply sum_owned

private theorem scaled_field_apply (c : C) (x : E → ℝ) (h : ℝ) (y : Point) (k : Fin 3) :
    scaledForm h (frame.field c x) y k = ∑ e, x e * scaledForm h (frame.basis c e) y k := by
  simp only [scaledForm, Frame.field, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype E] in
private theorem basis_component_diff (c : C) (e : E) (h : ℝ) (x : Point) (j k : Fin 3) :
    DifferentiableAt ℝ (fun r : ℝ => scaledForm h (frame.basis c e) (x + r • axis j) k) 0 := by
  cases he : frame.incident c e with
  | none => simp [Frame.basis, he, scaledForm]
  | some ends =>
    simp only [Frame.basis, he, scaledForm, whitney, weight, Plane.atPoint, Fin.sum_univ_three,
      coord, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    fun_prop

private theorem field_partial (c : C) (x : E → ℝ) (h : ℝ) (y : Point) (j k : Fin 3) :
    partialComponent (scaledForm h (frame.field c x)) y j k =
      ∑ e, x e * partialComponent (scaledForm h (frame.basis c e)) y j k := by
  simp only [partialComponent, scaled_field_apply]
  rw [deriv_fun_sum (fun e _ => (basis_component_diff frame c e h y j k).const_mul (x e))]
  simp only [deriv_const_mul_field]

omit [Fintype E] in
private theorem basis_curl (c : C) (e : E) (h : ℝ) (y : Point) (k : Fin 3) :
    curl (scaledForm h (frame.basis c e)) y k =
      h⁻¹ ^ 2 * (curlColumnQ (cells c) (frame.incident c e) k : ℝ) := by
  cases he : frame.incident c e with
  | none =>
    fin_cases k <;> simp [Frame.basis, he, scaledForm, curl, partialComponent, curlColumnQ,
      Matrix.cons_val]
  | some ends =>
    fin_cases k <;> simp [Frame.basis, he, curl_scaledForm, curl_whitney, curlColumnQ, curlQ,
      grad, cross_apply, Matrix.cons_val]

/-- Classical curl of the scaled Whitney expansion, evaluated at any physical point in one cell. -/
theorem field_curl (c : C) (x : E → ℝ) (h : ℝ) (y : Point) (k : Fin 3) :
    curl (scaledForm h (frame.field c x)) y k = h⁻¹ ^ 2 * curlRow cells frame.incident c k x := by
  have linear : curl (scaledForm h (frame.field c x)) y k =
      ∑ e, x e * curl (scaledForm h (frame.basis c e)) y k := by
    fin_cases k <;> simp [curl, Matrix.cons_val, field_partial, mul_sub, Finset.sum_sub_distrib]
  rw [linear]
  simp only [basis_curl, curlRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem scaled_volume (c : C) (h : ℝ) (hh : 0 < h) :
    volume.real ((fun x : Point => h • x) '' carrier (cells c)) = h ^ 3 * (volumeQ (cells c) : ℝ) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  open scoped Pointwise in
    change (volume (h • carrier (cells c))).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume hh.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hh.le _)]
  simp only [Point, Module.finrank_prod, Module.finrank_self]
  rw [← measureReal_def, realVolume]

/-- The full Gram pairs arbitrary global coefficient vectors by integrating their classical
Cartesian curls in metres on the owned mesh cells. Taking equal vectors gives curl energy. -/
theorem global_curl_physical [Fintype C] (h : ℝ) (hh : 0 < h) (x y : E → ℝ) :
    patchCurlForm cells frame.incident Finset.univ h x y =
      ∑ c, ∫ q in (fun p : Point => h • p) '' carrier (cells c),
        curl (scaledForm h (frame.field c x)) q ⬝ᵥ curl (scaledForm h (frame.field c y)) q := by
  rw [patchCurlForm_apply]
  apply Finset.sum_congr rfl
  intro c _
  simp only [dotProduct, field_curl, integral_const, MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul, measureReal_restrict_apply, scaled_volume c h hh]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp

end

end Max.WhitneyPatchPhysicalCurl

/-- info: 'Max.WhitneyPatchPhysicalCurl.localCurl_isPosSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalCurl.localCurl_isPosSemidef

/-- info: 'Max.WhitneyPatchPhysicalCurl.partition_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalCurl.partition_curl

/-- info: 'Max.WhitneyPatchPhysicalCurl.field_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalCurl.field_curl

/-- info: 'Max.WhitneyPatchPhysicalCurl.global_curl_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalCurl.global_curl_physical
