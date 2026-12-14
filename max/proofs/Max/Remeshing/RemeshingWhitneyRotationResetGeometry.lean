import Max.Remeshing.RemeshingWhitneyNoDwellControls

/-! # The six translated Whitney triangles of the rotation/reset menu

Each channel has two triangles with material parameters one and seven halves.
The first triangle of the first channel is bisected at the refined phase.
All native fields retain their original oriented edge and face coefficients.
-/

namespace Max.RemeshingWhitneyRotationReset

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open MeasureTheory Set Matrix

namespace Geometry

abbrev Component := Fin 3 × Fin 2

open RemeshingWhitneyNoDwellGeometry (Mesh Point Face coarseFace coarseMesh fineMesh faceCarrier
  triangleDet electricMass magneticMass curlMatrix magneticRead magneticLift electricRead electricLift
  faceElectricMass whitney dot rotation vertex point lineIntegral)

def patchFine (p : Bool) (i : Component) : Bool := p && decide (i = (0, 0))

abbrev ESize := RemeshingWhitneyNoDwellLocal.electricDimension
abbrev BSize := RemeshingWhitneyNoDwellLocal.magneticDimension

def mesh : (f : Bool) → Mesh (ESize f) (BSize f)
  | false => coarseMesh
  | true => fineMesh

noncomputable def material (j : Fin 2) : ℝ := if j = 0 then 1 else 7 / 2

theorem material_bounds (j : Fin 2) : 0 < material j ∧ material j ≤ 7 / 2 := by
  fin_cases j <;> norm_num [material]

theorem oriented_faces (f : Bool) (i : Fin (BSize f)) : 0 < triangleDet ((mesh f).face i) := by
  cases f <;> fin_cases i <;> decide +kernel

noncomputable section

/-- Channels occupy columns two units apart. The two material triangles occupy distinct rows. -/
def offset (i : Component) : Point := (2 * i.1.val, 2 * i.2.val)

def place (i : Component) (x : Point) : Point := x + offset i

def carrier (i : Component) : Set Point := place i '' faceCarrier coarseFace

theorem disjoint_carriers : Pairwise (fun i j : Component => Disjoint (carrier i) (carrier j)) := by
  have bounds (i : Component) (x : Point) (h : x ∈ carrier i) :
      2 * (i.1.val : ℝ) ≤ x.1 ∧ x.1 ≤ 2 * i.1.val + 1 ∧
      2 * (i.2.val : ℝ) ≤ x.2 ∧ x.2 ≤ 2 * i.2.val + 1 := by
    obtain ⟨a, ha, rfl⟩ := h
    rw [RemeshingWhitneyNoDwellGeometry.coarse_carrier] at ha
    rcases ha with ⟨hx, hy, hsum⟩
    dsimp [place, offset]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have unique_index {n : ℕ} (i j : Fin n) (x : ℝ)
      (hi : 2 * (i.val : ℝ) ≤ x) (hi' : x ≤ 2 * i.val + 1)
      (hj : 2 * (j.val : ℝ) ≤ x) (hj' : x ≤ 2 * j.val + 1) : i = j := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith
    · have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      linarith
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨il, ir, ib, it⟩ := bounds i x hx
  obtain ⟨jl, jr, jb, jt⟩ := bounds j x hy
  exact hij (Prod.ext (unique_index _ _ _ il ir jl jr) (unique_index _ _ _ ib it jb jt))

theorem faces_cover (p : Bool) (i : Component) :
    place i '' (⋃ k, faceCarrier ((mesh (patchFine p i)).face k)) = carrier i := by
  have cover (b : Bool) : (⋃ k, faceCarrier ((mesh b).face k)) = faceCarrier coarseFace := by
    cases b with
    | false =>
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        exact hk
      · exact fun hx => ⟨0, hx⟩
    | true =>
      rw [← RemeshingWhitneyNoDwellGeometry.bisected_carrier]
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      · exact fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  rw [cover, carrier]

/-- Translation preserves every face integral used by the assembled masses and flux rows. -/
theorem integral_place (i : Component) (t : Face) (ht : triangleDet t ≠ 0) (f : Point → ℝ) :
    (∫ x in place i '' faceCarrier t, f (x - offset i)) = ∫ x in faceCarrier t, f x := by
  rw [RemeshingWhitneyNoDwellGeometry.integral_faceChart t ht, faceCarrier, Set.image_image]
  simp only [place]
  rw [RemeshingWhitneyNoDwellGeometry.integral_faceChart_translate t ht]
  simp only [add_sub_cancel_right]

theorem electric_mass_integrals (i : Component) (f : Bool) (a b : Fin (ESize f)) :
    (electricMass (mesh f) a b : ℝ) =
      ∑ k, ∫ x in place i '' faceCarrier ((mesh f).face k),
        dot (whitney ((mesh f).face k) ((mesh f).edge a) (x - offset i))
          (whitney ((mesh f).face k) ((mesh f).edge b) (x - offset i)) := by
  unfold electricMass
  simp only [of_apply, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_place i _ (oriented_faces f k).ne' (fun y =>
    dot (whitney _ _ y) (whitney _ _ y)),
    RemeshingWhitneyNoDwellGeometry.integral_faceElectricMass _ (oriented_faces f k).ne']

private theorem face_constant (i : Component) (t : Face) (ht : triangleDet t ≠ 0) (a : ℝ) :
    (∫ _ in place i '' faceCarrier t, a) =
      ∫ _ in RemeshingWhitneyNoDwellGeometry.componentPoint 0 '' faceCarrier t, a := by
  rw [integral_place i t ht (fun _ => a),
    RemeshingWhitneyNoDwellGeometry.integral_component_translate 0 t ht (fun _ => a)]

theorem magnetic_mass_read_lift_integrals (i : Component) (f : Bool) (k : Fin (BSize f)) :
    let t := (mesh f).face k
    let area := RemeshingWhitneyNoDwellGeometry.triangleArea
    (∫ _ in place i '' faceCarrier t, ((1 : ℝ) / (area t : ℝ)) ^ 2) = (magneticMass (mesh f) k k : ℝ) ∧
    (∫ _ in place i '' faceCarrier t, (1 : ℝ) / (area t : ℝ)) = (magneticRead (mesh f) k : ℝ) ∧
    (∫ _ in place i '' faceCarrier t, (1 : ℝ) / (area coarseFace : ℝ)) =
      (magneticLift (mesh f) k : ℝ) := by
  dsimp only
  simp_rw [face_constant i _ (oriented_faces f k).ne']
  exact ⟨RemeshingWhitneyNoDwellGeometry.integral_componentMagneticMass _ _ 0 (oriented_faces f k).ne',
    RemeshingWhitneyNoDwellGeometry.integral_componentMagneticRead _ _ 0 (oriented_faces f k).ne',
    RemeshingWhitneyNoDwellGeometry.integral_componentMagneticLift _ _ 0 (oriented_faces f k).ne'⟩

theorem lineIntegral_place (i : Component) (a b : Point) (f : Point → Point) :
    lineIntegral (place i a) (place i b) (fun x => f (x - offset i)) = lineIntegral a b f := by
  simp only [lineIntegral, place]
  apply intervalIntegral.integral_congr
  intro s _
  rw [show b + offset i - (a + offset i) = b - a by abel]
  dsimp only
  rw [show a + offset i + s • (b - a) - offset i = a + s • (b - a) by abel]

theorem electric_lift_integral (i : Component) (f : Bool) (k : Fin (ESize f)) :
    lineIntegral (place i (point (vertex ((mesh f).edge k).1)))
      (place i (point (vertex ((mesh f).edge k).2))) (fun x => rotation (x - offset i)) =
      (electricLift (mesh f) k : ℝ) := by
  rw [lineIntegral_place]
  exact RemeshingWhitneyNoDwellGeometry.lineIntegral_affineEdgeIntegral _ _ _
    RemeshingWhitneyNoDwellGeometry.point_rotationQ RemeshingWhitneyNoDwellGeometry.rotation_affine

/-- The native mass and incidence operators are calculated from the face and edge lists. -/
theorem patch_assembly (f : Bool) (μ : ℝ) :
    RemeshingWhitneyNoDwellLocal.mass f =
        (18 : ℝ) • (RemeshingWhitneyControls.realMat (electricMass (mesh f))).toBilin' ∧
    RemeshingWhitneyNoDwellLocal.magnetic f μ =
        (μ / 2) • (RemeshingWhitneyControls.realMat (magneticMass (mesh f))).toBilin' ∧
    RemeshingWhitneyNoDwellLocal.curl f =
        (RemeshingWhitneyControls.realMat (curlMatrix (mesh f))).toLin' := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

/-- Both native reads and both lifts use the oriented Whitney circulation and flux coefficients. -/
theorem patch_rows (f : Bool) :
    RemeshingWhitneyNoDwellLocal.readE f =
      dotProductBilin ℝ ℝ (RemeshingWhitneyControls.realVec (electricRead (mesh f))) ∧
    RemeshingWhitneyNoDwellLocal.readB f =
      dotProductBilin ℝ ℝ (RemeshingWhitneyControls.realVec (magneticRead (mesh f))) ∧
    RemeshingWhitneyNoDwellLocal.liftE f = LinearMap.toSpanSingleton ℝ _
      (RemeshingWhitneyControls.realVec (electricLift (mesh f))) ∧
    RemeshingWhitneyNoDwellLocal.liftB f = LinearMap.toSpanSingleton ℝ _
      (RemeshingWhitneyControls.realVec (magneticLift (mesh f))) := by
  cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def curlRightInverse : (f : Bool) → RemeshingWhitneyControls.Mat (ESize f) (BSize f)
  | false => !![1; 0; 0]
  | true => !![1, 0; 0, -1; 0, 0; 0, 0; 0, 0]

theorem patch_curl_surjective (f : Bool) : Function.Surjective (RemeshingWhitneyNoDwellLocal.curl f) := by
  have inv : curlMatrix (mesh f) * curlRightInverse f = 1 := by
    cases f <;> decide +kernel
  intro b
  refine ⟨(RemeshingWhitneyControls.realMat (curlRightInverse f)).toLin' b, ?_⟩
  rw [(patch_assembly f 1).2.2, ← toLin'_mul_apply, ← RemeshingWhitneyControls.realMat_mul,
    inv, RemeshingWhitneyControls.realMat_one]
  simp

end
end Geometry

open Geometry (Component patchFine material)
open RemeshingWhitneyNoDwellLocal renaming Electric → PatchE, Magnetic → PatchB,
  mass → patchMass, magnetic → patchMagnetic, curl → patchCurl, advance → patchAdvance

abbrev Electric (p : Bool) := (i : Component) → PatchE (patchFine p i)
abbrev Magnetic (p : Bool) := (i : Component) → PatchB (patchFine p i)
abbrev State (p : Bool) := Electric p × Magnetic p

theorem field_dimensions :
    Module.finrank ℝ (Electric false) = 18 ∧ Module.finrank ℝ (Magnetic false) = 6 ∧
    Module.finrank ℝ (Electric true) = 20 ∧ Module.finrank ℝ (Magnetic true) = 7 := by
  simp only [Electric, Magnetic, Module.finrank_pi_fintype, PatchE, PatchB,
    CommSemiring.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  decide +kernel

noncomputable section

/-- Block assembly on disjoint components in their integral coordinates. -/
def assemble {X : Component → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) : BilinForm ℝ ((i : Component) → X i) :=
  ∑ i, (G i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem assemble_apply {X : Component → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) (x y : ∀ i, X i) : assemble G x y = ∑ i, G i (x i) (y i) := by
  simp only [assemble, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply]

private theorem assembled_metric {X : Component → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) (pos : ∀ i, IsMetric (G i)) : IsMetric (assemble G) where
  symm := ⟨fun x y => by
    simp only [assemble_apply]
    exact Finset.sum_congr rfl fun i _ => (pos i).symm.eq _ _⟩
  pos x hx := by
    rw [assemble_apply]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    apply Finset.sum_pos' _ ⟨j, Finset.mem_univ j, (pos j).pos _ hj⟩
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · exact ((pos i).pos _ hi).le

def mass (p : Bool) : BilinForm ℝ (Electric p) := assemble fun i => patchMass (patchFine p i)

def magnetic (p : Bool) : BilinForm ℝ (Magnetic p) :=
  assemble fun i => patchMagnetic (patchFine p i) (material i.2)

theorem mass_metric (p : Bool) : IsMetric (mass p) :=
  assembled_metric _ fun i => RemeshingWhitneyNoDwellLocal.mass_metric (patchFine p i)

theorem magnetic_metric (p : Bool) : IsMetric (magnetic p) :=
  assembled_metric _ fun i => RemeshingWhitneyNoDwellLocal.magnetic_metric _ (Geometry.material_bounds i.2).1

def physical (p : Bool) (x : State p) : ℝ := VariableStepLeapfrog.physicalEnergy (mass p) (magnetic p) x

theorem metric_nonneg {X : Type*} [AddCommGroup X] [Module ℝ X] {G : BilinForm ℝ X}
    (h : IsMetric G) (z : X) : 0 ≤ G z z := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  · exact (h.pos z hz).le

theorem physical_nonneg (p : Bool) (x : State p) : 0 ≤ physical p x :=
  add_nonneg (metric_nonneg (mass_metric p) x.1) (metric_nonneg (magnetic_metric p) x.2)

def curl (p : Bool) : Electric p →ₗ[ℝ] Magnetic p :=
  LinearMap.pi fun i => (patchCurl (patchFine p i)).comp (LinearMap.proj i)

theorem curl_surjective (p : Bool) : Function.Surjective (curl p) := by
  intro x
  choose y hy using fun i => Geometry.patch_curl_surjective (patchFine p i) (x i)
  exact ⟨y, funext hy⟩

theorem curl_ranks :
    Module.finrank ℝ (LinearMap.range (curl false)) = 6 ∧
    Module.finrank ℝ (LinearMap.range (curl true)) = 7 := by
  rw [LinearMap.range_eq_top.mpr (curl_surjective false), finrank_top,
    LinearMap.range_eq_top.mpr (curl_surjective true), finrank_top]
  exact ⟨field_dimensions.2.1, field_dimensions.2.2.2⟩

/-- The synchronized step advances every pair of local native fields before remapping. -/
def advance (p : Bool) : State p →ₗ[ℝ] State p :=
  let localStep i := (patchAdvance (patchFine p i) (material i.2)).comp
    (((LinearMap.proj i).comp (LinearMap.fst ℝ _ _)).prod ((LinearMap.proj i).comp (LinearMap.snd ℝ _ _)))
  (LinearMap.pi fun i => (LinearMap.fst ℝ _ _).comp (localStep i)).prod
    (LinearMap.pi fun i => (LinearMap.snd ℝ _ _).comp (localStep i))

theorem advance_is_synchronized (p : Bool) (x : State p) :
    VariableStepLeapfrog.Step (mass p) (magnetic p) (curl p) 1 x (advance p x) 0 := by
  constructor
  · intro z
    simp only [mass, magnetic, assemble_apply, one_mul, LinearMap.zero_apply, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have h := (RemeshingWhitneyNoDwellLocal.advance_is_synchronized
      (patchFine p i) (material i.2) (x.1 i, x.2 i)).ampere (z i)
    rw [one_mul, LinearMap.zero_apply, add_zero] at h
    exact h
  · funext i
    exact (RemeshingWhitneyNoDwellLocal.advance_is_synchronized
      (patchFine p i) (material i.2) (x.1 i, x.2 i)).faraday

/-- The full CFL bound includes the additional child-face oscillator at the fine phase. -/
theorem cfl (p : Bool) : VariableStepStability.CFL (mass p) (magnetic p) (curl p) 1 (1 / 8) := by
  intro x
  simp only [StaggeredLeapfrog.stiffness_apply, mass, magnetic, assemble_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have localCFL : VariableStepStability.CFL (patchMass (patchFine p i))
      (patchMagnetic (patchFine p i) (material i.2)) (patchCurl (patchFine p i)) 1 (1 / 8) := by
    cases h : patchFine p i with
    | false =>
      exact RemeshingWhitneyNoDwellLocal.cfl_coarse (Geometry.material_bounds i.2).1 (Geometry.material_bounds i.2).2
    | true =>
      have hi : i = (0, 0) := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      subst i
      simpa [material] using RemeshingWhitneyNoDwellLocal.cfl_fine
  exact localCFL (x i)

end

end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.curl_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.curl_ranks

/-- info: 'Max.RemeshingWhitneyRotationReset.advance_is_synchronized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.advance_is_synchronized

/-- info: 'Max.RemeshingWhitneyRotationReset.cfl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.cfl

/-- info: 'Max.RemeshingWhitneyRotationReset.Geometry.disjoint_carriers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.Geometry.disjoint_carriers

/-- info: 'Max.RemeshingWhitneyRotationReset.Geometry.electric_mass_integrals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.Geometry.electric_mass_integrals

/-- info: 'Max.RemeshingWhitneyRotationReset.Geometry.magnetic_mass_read_lift_integrals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.Geometry.magnetic_mass_read_lift_integrals

/-- info: 'Max.RemeshingWhitneyRotationReset.Geometry.electric_lift_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.Geometry.electric_lift_integral
