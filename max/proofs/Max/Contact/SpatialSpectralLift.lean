import Max.BackwardEuler.LeapfrogModalStep
import Max.BackwardEuler.RecurrentStepCertificate
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! # Lifting a modal path estimate in the physical mass norms

The electric and magnetic inner products are the two admitted, fixed mass forms.
The positive singular frequencies of curl must be covered by the modal estimate.
The electric kernel and the orthogonal complement of the magnetic curl range are stationary.
-/

namespace Max.SpatialSpectralLift

open LeapfrogModalStep RecurrentStepCertificate
open scoped RealInnerProductSpace

set_option autoImplicit false

noncomputable section

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

abbrev FieldState (E B : Type*) := WithLp 2 (E × B)

/-- The synchronized update in the two physical mass metrics. -/
def fieldStep (C : E →ₗ[ℝ] B) (h : ℝ) : FieldState E B →ₗ[ℝ] FieldState E B :=
  let e := WithLp.fstₗ 2 ℝ E B
  let b := WithLp.sndₗ 2 ℝ E B
  let half := b - (h / 2) • (C ∘ₗ e)
  let next := e + h • (C.adjoint ∘ₗ half)
  (WithLp.linearEquiv 2 ℝ (E × B)).symm.toLinearMap ∘ₗ
    next.prod (half - (h / 2) • (C ∘ₗ next))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
theorem field_norm_sq (x : FieldState E B) :
    ‖x‖ ^ 2 = VariableStepLeapfrog.physicalEnergy (innerₗ E) (innerₗ B) (WithLp.ofLp x) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [VariableStepLeapfrog.physicalEnergy]

variable (C : E →ₗ[ℝ] B)

theorem fieldStep_fst (h : ℝ) (x : FieldState E B) :
    (fieldStep C h x).fst = x.fst + h • C.adjoint (x.snd - (h / 2) • C x.fst) := rfl

theorem fieldStep_snd (h : ℝ) (x : FieldState E B) :
    (fieldStep C h x).snd =
      x.snd - (h / 2) • C x.fst - (h / 2) • C (fieldStep C h x).fst := rfl

theorem fieldStep_is_step (h : ℝ) (x : FieldState E B) :
    VariableStepLeapfrog.Step (innerₗ E) (innerₗ B) C h (WithLp.ofLp x)
      (WithLp.ofLp (fieldStep C h x)) 0 := by
  constructor
  · intro w
    change ⟪(fieldStep C h x).fst - x.fst, w⟫ = _
    change ⟪(fieldStep C h x).fst - x.fst, w⟫ = h * ⟪x.snd - (h / 2) • C x.fst, C w⟫ + 0
    rw [fieldStep_fst, add_sub_cancel_left, real_inner_smul_left, C.adjoint_inner_left, add_zero]
  · rfl

/-- The linear field update is the unique solution of the unforced synchronized equations. -/
theorem step_iff (h : ℝ) (x y : FieldState E B) :
    VariableStepLeapfrog.Step (innerₗ E) (innerₗ B) C h (WithLp.ofLp x) (WithLp.ofLp y) 0 ↔
      y = fieldStep C h x := by
  refine ⟨fun hy => ?_, fun hxy => hxy ▸ fieldStep_is_step C h x⟩
  have exactStep := fieldStep_is_step C h x
  have he : y.fst = (fieldStep C h x).fst := by
    apply ext_inner_right ℝ
    intro w
    have eq := (hy.ampere w).trans (exactStep.ampere w).symm
    simpa only [innerₗ_apply_apply, WithLp.ofLp_fst, inner_sub_left, sub_left_inj] using eq
  apply (WithLp.linearEquiv 2 ℝ (E × B)).injective
  apply Prod.ext he
  exact hy.faraday.trans (by rw [WithLp.ofLp_fst, he]; exact exactStep.faraday.symm)

/-- Arrival defect corresponding to submitted half and endpoint fields. -/
theorem field_state_defect (h : ℝ) (x y : FieldState E B) (half : B) :
    let r := VariableStepDefect.residuals (innerₗ E) (innerₗ B) C h (WithLp.ofLp x)
      (WithLp.ofLp y) half 0
    let d := y - fieldStep C h x
    innerₗ E d.fst = r.coupledAmpere (innerₗ B) C h ∧
      d.snd = r.netKick - (h / 2) • C d.fst :=
  VariableStepDefect.state_defect (fieldStep_is_step C h x) (WithLp.ofLp y) half

/-- A mass-orthonormal electric and magnetic pair embeds the two physical modal amplitudes. -/
def modeEmbed (u : E) (b : B) (z : ModalState) : FieldState E B :=
  WithLp.toLp 2 (z 0 • u, z 1 • b)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
theorem norm_modeEmbed {u : E} {b : B} (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (z : ModalState) :
    ‖modeEmbed u b z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [modeEmbed, norm_smul, hu, hb]

theorem fieldStep_modeEmbed {s : ℝ} {u : E} {b : B}
    (hcu : C u = s • b) (hcb : C.adjoint b = s • u) (h : ℝ) (z : ModalState) :
    fieldStep C h (modeEmbed u b z) = modeEmbed u b (modalStep (h * s) z) := by
  obtain ⟨he, hb⟩ := modalStep_coords (h * s) z
  apply (WithLp.linearEquiv 2 ℝ (E × B)).injective
  apply Prod.ext
  · change (fieldStep C h _).fst = _
    simp only [fieldStep_fst, modeEmbed, WithLp.toLp_fst, WithLp.toLp_snd, map_smul, hcu, hcb,
      smul_smul, ← sub_smul, ← add_smul, he]
    congr 1
    ring
  · change (fieldStep C h _).snd = _
    simp only [fieldStep_snd, fieldStep_fst, modeEmbed, WithLp.toLp_fst, WithLp.toLp_snd,
      map_smul, hcu, hcb, smul_smul, ← sub_smul, ← add_smul, hb]
    congr 1
    ring

theorem fieldStep_kernel {u : E} {b : B} (hu : C u = 0) (hb : C.adjoint b = 0) (h : ℝ) :
    fieldStep C h (WithLp.toLp 2 (u, b)) = WithLp.toLp 2 (u, b) := by
  apply (WithLp.linearEquiv 2 ℝ (E × B)).injective
  apply Prod.ext
  · change (fieldStep C h _).fst = _
    simp [fieldStep_fst, hu, hb]
  · change (fieldStep C h _).snd = _
    simp [fieldStep_snd, fieldStep_fst, hu, hb]

/-- Coverage concerns every actual positive squared-frequency eigenpair in the mass metric. -/
def Covers (band : Set ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → (∃ u : E, u ≠ 0 ∧ C.adjoint (C u) = s ^ 2 • u) → s ∈ band

theorem covers_Icc_of_stiffness {S : ℝ} (hS : 0 ≤ S)
    (bound : ∀ u, ‖C u‖ ^ 2 ≤ S ^ 2 * ‖u‖ ^ 2) : Covers C (Set.Icc 0 S) := by
  rintro s hs ⟨u, hu, he⟩
  have eq : ‖C u‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← C.adjoint_inner_left, he, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have h := bound u
  rw [eq] at h
  exact ⟨hs.le, (sq_le_sq₀ hs.le hS).1 ((mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp h)⟩

/-- A complete electric eigenbasis with normalized partners. At zero frequency the
magnetic partner is zero. The remaining magnetic subspace is the kernel of the adjoint. -/
structure Decomposition where
  electric : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E
  frequency : Fin (Module.finrank ℝ E) → ℝ
  magnetic : Fin (Module.finrank ℝ E) → B
  nonneg : ∀ i, 0 ≤ frequency i
  curl_electric : ∀ i, C (electric i) = frequency i • magnetic i
  adjoint_magnetic : ∀ i, C.adjoint (magnetic i) = frequency i • electric i
  zero_magnetic : ∀ i, frequency i = 0 → magnetic i = 0

/-- Singular frequencies and partners from the finite-dimensional real spectral theorem. -/
def decomposition : Decomposition C := by
  let u := C.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let s (i : Fin (Module.finrank ℝ E)) := C.singularValues i
  have eig (i) : C.adjoint (C (u i)) = s i ^ 2 • u i := by
    rw [show s i ^ 2 = _ from C.sq_singularValues_fin rfl i]
    exact C.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  refine ⟨u, s, fun i => (s i)⁻¹ • C (u i), fun i => C.singularValues_nonneg i, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : s i = 0
    · have hz : C.adjoint (C (u i)) = 0 := by simp [eig, hi]
      have hk : u i ∈ (C.adjoint ∘ₗ C).ker := hz
      rw [C.ker_adjoint_comp_self] at hk
      simpa [hi] using hk
    · simp [smul_smul, hi]
  · intro i
    by_cases hi : s i = 0
    · simp [hi]
    · rw [map_smul, eig, smul_smul]
      congr 1
      field_simp
  · intro i hi
    simp [hi]

/-- Electric and magnetic amplitudes obtained by mass-inner-product projection. -/
def modeCoord (u : E) (b : B) (x : FieldState E B) : ModalState :=
  WithLp.toLp 2 ![⟪u, x.fst⟫, ⟪b, x.snd⟫]

theorem modeCoord_fieldStep {s : ℝ} {u : E} {b : B}
    (hcu : C u = s • b) (hcb : C.adjoint b = s • u) (h : ℝ) (x : FieldState E B) :
    modeCoord u b (fieldStep C h x) = modalStep (h * s) (modeCoord u b x) := by
  have hc (v : E) : ⟪b, C v⟫ = s * ⟪u, v⟫ := by
    rw [← C.adjoint_inner_left, hcb, real_inner_smul_left]
  have ha (v : B) : ⟪u, C.adjoint v⟫ = s * ⟪b, v⟫ := by
    rw [C.adjoint_inner_right, hcu, real_inner_smul_left]
  obtain ⟨he, hb⟩ := modalStep_coords (h * s) (modeCoord u b x)
  apply PiLp.ext
  intro i
  fin_cases i
  · refine Eq.trans ?_ he.symm
    change ⟪u, (fieldStep C h x).fst⟫ = (1 - (h * s) ^ 2 / 2) * ⟪u, x.fst⟫ + h * s * ⟪b, x.snd⟫
    rw [fieldStep_fst, inner_add_right, real_inner_smul_right, ha, inner_sub_right,
      real_inner_smul_right, hc]
    ring
  · refine Eq.trans ?_ hb.symm
    change ⟪b, (fieldStep C h x).snd⟫ =
      -(h * s) * (1 - (h * s) ^ 2 / 4) * ⟪u, x.fst⟫ + (1 - (h * s) ^ 2 / 2) * ⟪b, x.snd⟫
    rw [fieldStep_snd, inner_sub_right, inner_sub_right, real_inner_smul_right, hc,
      real_inner_smul_right, hc, fieldStep_fst, inner_add_right, real_inner_smul_right, ha,
      inner_sub_right, real_inner_smul_right, hc]
    ring

namespace Decomposition

variable {C} (D : Decomposition C)

theorem frequency_mem {band : Set ℝ} (covered : Covers C band) (i)
    (hi : 0 < D.frequency i) : D.frequency i ∈ band := by
  apply covered _ hi
  refine ⟨D.electric i, D.electric.orthonormal.ne_zero i, ?_⟩
  rw [D.curl_electric, map_smul, D.adjoint_magnetic, smul_smul, pow_two]

/-- Distinct positive magnetic partners are orthogonal and each has norm one. -/
theorem magnetic_orthonormal :
    Orthonormal ℝ (fun i : {i // 0 < D.frequency i} => D.magnetic i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have eq : D.frequency i * ⟪D.magnetic i.val, D.magnetic j.val⟫ =
      D.frequency j * ⟪D.electric i.val, D.electric j.val⟫ := by
    rw [← real_inner_smul_left, ← D.curl_electric, ← C.adjoint_inner_right,
      D.adjoint_magnetic, real_inner_smul_right]
  rw [orthonormal_iff_ite.mp D.electric.orthonormal] at eq
  by_cases h : i = j
  · subst j
    simpa using (mul_left_cancel₀ i.prop.ne' (by simpa using eq) :
      ⟪D.magnetic i.val, D.magnetic i.val⟫ = 1)
  · have hn : i.val ≠ j.val := fun h' => h (Subtype.ext h')
    simpa [h] using (show ⟪D.magnetic i.val, D.magnetic j.val⟫ = 0 from
      (mul_eq_zero.mp (by simpa [hn] using eq)).resolve_left i.prop.ne')

/-- Parseval on the magnetic curl range, including repeated eigenvalues and a singular curl. -/
theorem sum_magnetic_sq (v : E) : ∑ i, ⟪D.magnetic i, C v⟫ ^ 2 = ‖C v‖ ^ 2 := by
  calc
    _ = ∑ i, ⟪v, D.electric i⟫ * ⟪D.electric i, C.adjoint (C v)⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [C.adjoint_inner_right, D.curl_electric, real_inner_smul_left, real_inner_comm (D.electric i) v]
      have hi : ⟪D.magnetic i, C v⟫ = D.frequency i * ⟪D.electric i, v⟫ := by
        rw [← C.adjoint_inner_left, D.adjoint_magnetic, real_inner_smul_left]
      rw [hi]
      ring
    _ = ‖C v‖ ^ 2 := by
      rw [D.electric.sum_inner_mul_inner, C.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem sum_mode_sq (x : FieldState E B) (hx : x.snd ∈ C.range) :
    ∑ i, ‖modeCoord (D.electric i) (D.magnetic i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨v, hv⟩ := hx
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change ∑ i, (⟪D.electric i, x.fst⟫ ^ 2 + ⟪D.magnetic i, x.snd⟫ ^ 2) = ‖x‖ ^ 2
  rw [Finset.sum_add_distrib, D.electric.sum_sq_inner_right, ← hv, D.sum_magnetic_sq,
    WithLp.prod_norm_sq_eq_of_L2, hv]

end Decomposition

variable {V : Type*} {Edge : V → V → Type*} {v w : V}
  (label : ∀ v w, Edge v w → ℝ)

/-- Chronological propagation along the actual labeled graph, in one fixed spatial mode. -/
abbrev modalEdge (s : ℝ) (v w : V) (e : Edge v w) : ModalState →ₗ[ℝ] ModalState :=
  modalStep (label v w e * s)

abbrev fieldEdge (v w : V) (e : Edge v w) : FieldState E B →ₗ[ℝ] FieldState E B :=
  fieldStep C (label v w e)

theorem propagate_modeEmbed {s : ℝ} {u : E} {b : B}
    (hcu : C u = s • b) (hcb : C.adjoint b = s • u) (p : Path Edge v w) (z : ModalState) :
    p.propagate (fieldEdge C label) (modeEmbed u b z) =
      modeEmbed u b (p.propagate (modalEdge label s) z) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [Path.propagate, LinearMap.comp_apply, ih]
    exact fieldStep_modeEmbed C hcu hcb _ _

theorem modeCoord_propagate {s : ℝ} {u : E} {b : B}
    (hcu : C u = s • b) (hcb : C.adjoint b = s • u) (p : Path Edge v w) (x : FieldState E B) :
    modeCoord u b (p.propagate (fieldEdge C label) x) =
      p.propagate (modalEdge label s) (modeCoord u b x) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [Path.propagate, LinearMap.comp_apply, fieldEdge, modeCoord_fieldStep C hcu hcb, ih]

theorem propagate_kernel {u : E} {b : B} (hu : C u = 0) (hb : C.adjoint b = 0)
    (p : Path Edge v w) :
    p.propagate (fieldEdge C label) (WithLp.toLp 2 (u, b)) = WithLp.toLp 2 (u, b) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [Path.propagate, LinearMap.comp_apply, ih, fieldEdge, fieldStep_kernel C hu hb]

private theorem propagate_range (p : Path Edge v w) (x : FieldState E B) (hx : x.snd ∈ C.range) :
    (p.propagate (fieldEdge C label) x).snd ∈ C.range := by
  induction p with
  | nil => exact hx
  | snoc p e ih =>
    change (fieldStep C _ _).snd ∈ _
    rw [fieldStep_snd]
    exact C.range.sub_mem (C.range.sub_mem ih (C.range.smul_mem _ (C.mem_range_self _)))
      (C.range.smul_mem _ (C.mem_range_self _))

private theorem propagate_zero (p : Path Edge v w) (z : ModalState) :
    p.propagate (modalEdge label 0) z = z := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [Path.propagate, LinearMap.comp_apply, ih, modalEdge, mul_zero]
    obtain ⟨he, hb⟩ := modalStep_coords 0 z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp_all

/-- A uniform gain on all legal modal paths at each frequency in the stated cover. -/
def ModalBound (band : Set ℝ) (L : ℝ) : Prop :=
  ∀ s ∈ band, ∀ {v w} (p : Path Edge v w) (z : ModalState),
    ‖p.propagate (modalEdge label s) z‖ ≤ L * ‖z‖

private theorem norm_propagate_range {band : Set ℝ} {L : ℝ} (D : Decomposition C)
    (covered : Covers C band) (hL : 1 ≤ L) (modal : ModalBound label band L)
    (p : Path Edge v w) (x : FieldState E B) (hx : x.snd ∈ C.range) :
    ‖p.propagate (fieldEdge C label) x‖ ≤ L * ‖x‖ := by
  have hL₀ := zero_le_one.trans hL
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL₀ (norm_nonneg _))).1
  rw [mul_pow, ← D.sum_mode_sq _ (propagate_range C label p x hx), ← D.sum_mode_sq x hx,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [modeCoord_propagate C label (D.curl_electric i) (D.adjoint_magnetic i), ← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL₀ (norm_nonneg _))).2
  rcases (D.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, propagate_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) hL
  · exact modal _ (D.frequency_mem covered i hi) _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
private theorem norm_add_kernel_sq (x : FieldState E B) (hx : x.snd ∈ C.range)
    (k : B) (hk : k ∈ C.rangeᗮ) :
    ‖x + WithLp.toLp 2 (0, k)‖ ^ 2 = ‖x‖ ^ 2 + ‖k‖ ^ 2 := by
  have orth := Submodule.inner_right_of_mem_orthogonal hx hk
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 x]
  change ‖x.fst + 0‖ ^ 2 + ‖x.snd + k‖ ^ 2 = _
  rw [add_zero, norm_add_sq_real, orth, mul_zero, add_zero, add_assoc]

/-- The physical path has the same gain as every covered modal path. The magnetic kernel
contributes with gain one, including when the dimensions of the two fields differ. -/
theorem norm_propagate_le {band : Set ℝ} {L : ℝ} (covered : Covers C band) (hL : 1 ≤ L)
    (modal : ModalBound label band L) (p : Path Edge v w) (x : FieldState E B) :
    ‖p.propagate (fieldEdge C label) x‖ ≤ L * ‖x‖ := by
  obtain ⟨b, hb, k, hk, split⟩ := C.range.exists_add_mem_mem_orthogonal x.snd
  let y : FieldState E B := WithLp.toLp 2 (x.fst, b)
  have decomp : x = y + WithLp.toLp 2 (0, k) := by
    apply (WithLp.linearEquiv 2 ℝ (E × B)).injective
    exact Prod.ext (add_zero _).symm split
  have fixed := propagate_kernel C label (map_zero C) (show C.adjoint k = 0 by
    rwa [C.orthogonal_range] at hk) p
  have gain := norm_propagate_range C label (decomposition C) covered hL modal p y hb
  have hL₀ := zero_le_one.trans hL
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL₀ (norm_nonneg _))).1
  rw [decomp, map_add, fixed, mul_pow, norm_add_kernel_sq C _ (propagate_range C label p y hb) k hk,
    norm_add_kernel_sq C y hb k hk, mul_add]
  apply add_le_add
  · simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL₀ (norm_nonneg _))).2 gain
  · apply le_mul_of_one_le_left (sq_nonneg _)
    simpa using (sq_le_sq₀ zero_le_one hL₀).2 hL

/-- The same gain applies on the actual suffix after each injection, including the last
arrival whose suffix is empty. -/
theorem norm_suffixAfter_le {band : Set ℝ} {L : ℝ} (covered : Covers C band)
    (hL : 1 ≤ L) (modal : ModalBound label band L) (p : Path Edge v w) (j : Fin p.length)
    (d : FieldState E B) :
    ‖(p.suffixAfter j).2.propagate (fieldEdge C label) d‖ ≤ L * ‖d‖ :=
  norm_propagate_le C label covered hL modal _ d

/-- Comparing a perturbed physical trajectory to the lossless reference on the same path.
The sum charges the physical norm of each coupled state defect at its arrival. -/
theorem norm_evolve_sub_le_radius {band : Set ℝ} {L initial total : ℝ} (covered : Covers C band)
    (hL : 1 ≤ L) (modal : ModalBound label band L) (p : Path Edge v w)
    (d : Fin p.length → FieldState E B) (x y : FieldState E B)
    (hx : ‖x - y‖ ≤ initial) (hd : (∑ j, ‖d j‖) ≤ total) :
    ‖p.evolve (fieldEdge C label) d x - p.propagate (fieldEdge C label) y‖ ≤ L * (initial + total) := by
  rw [p.evolve_sub_propagate]
  exact p.norm_evolve_le_radius _ (zero_le_one.trans hL)
    (fun q z => norm_propagate_le C label covered hL modal q z) d (x - y) hx hd

end
end Max.SpatialSpectralLift

/-- info: 'Max.SpatialSpectralLift.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.decomposition

/-- info: 'Max.SpatialSpectralLift.step_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.step_iff

/-- info: 'Max.SpatialSpectralLift.field_state_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.field_state_defect

/-- info: 'Max.SpatialSpectralLift.propagate_modeEmbed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.propagate_modeEmbed

/-- info: 'Max.SpatialSpectralLift.norm_propagate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.norm_propagate_le

/-- info: 'Max.SpatialSpectralLift.norm_suffixAfter_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.norm_suffixAfter_le

/-- info: 'Max.SpatialSpectralLift.norm_evolve_sub_le_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLift.norm_evolve_sub_le_radius
