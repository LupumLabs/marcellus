import Max.Frontiers.MixedPairing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Relative exactness and physical mass orthogonality exclude curl-free carriers of
common residuals. On a fixed feasible patch, a single supported lift controls every
nonnegative curl weight via the two full-patch endpoint minima. -/

namespace Max.PatchRepairLength

open Matrix Max.MixedPairing

set_option autoImplicit false

variable {𝕜 E N F U : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [Fintype E] [Fintype N] [Fintype F] [Fintype U]

section Curl

variable (G : Matrix E N 𝕜) (M : Matrix E E 𝕜) (C : Matrix F E 𝕜)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Evaluating the assembled row against a potential recovers the mass pairing
with the corresponding gradient. -/
theorem mass_row_pairing (a : N → 𝕜) (w : E → 𝕜) :
    a ⬝ᵥ ((Gᵀ * M) *ᵥ w) = mixed M (G *ᵥ a) w := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

omit [Fintype F] [IsStrictOrderedRing 𝕜] in
/-- Relative exactness makes a curl-free field a gradient. Equal assembled
rows and volume-orthogonal fields force the first field to vanish. -/
theorem eq_zero_of_common_curl_free
    (exactness : LinearMap.ker C.mulVecLin ≤ LinearMap.range G.mulVecLin)
    (positive : ∀ x : E → 𝕜, x ≠ 0 → 0 < energy M x)
    {u v : E → 𝕜} (curlFree : C *ᵥ u = 0)
    (common : (Gᵀ * M) *ᵥ u = (Gᵀ * M) *ᵥ v) (disjointMass : mixed M u v = 0) :
    u = 0 := by
  obtain ⟨a, ha⟩ := exactness (show u ∈ LinearMap.ker C.mulVecLin from curlFree)
  change G *ᵥ a = u at ha
  have h := congrArg (fun c => a ⬝ᵥ c) common
  simp only [mass_row_pairing, ha, disjointMass] at h
  by_contra hu
  exact (positive u hu).ne' h

omit [Fintype F] [IsStrictOrderedRing 𝕜] in
/-- A nonzero common residual forces nonzero curl in the first lift when its
ordered mass pairing with the second lift vanishes. -/
theorem curl_ne_zero_of_common
    (exactness : LinearMap.ker C.mulVecLin ≤ LinearMap.range G.mulVecLin)
    (positive : ∀ x : E → 𝕜, x ≠ 0 → 0 < energy M x)
    {u v : E → 𝕜} (common : (Gᵀ * M) *ᵥ u = (Gᵀ * M) *ᵥ v)
    (residual : (Gᵀ * M) *ᵥ u ≠ 0) (disjointMass : mixed M u v = 0) :
    C *ᵥ u ≠ 0 := by
  intro h
  have hu := eq_zero_of_common_curl_free G M C exactness positive h common disjointMass
  exact residual (by simp [hu])

omit [Fintype F] [IsStrictOrderedRing 𝕜] in
/-- Symmetric physical mass makes the common-residual obstruction two-sided. -/
theorem both_curls_ne_zero_of_common
    (exactness : LinearMap.ker C.mulVecLin ≤ LinearMap.range G.mulVecLin)
    (symmetric : M.IsSymm) (positive : ∀ x : E → 𝕜, x ≠ 0 → 0 < energy M x)
    {u v : E → 𝕜} (common : (Gᵀ * M) *ᵥ u = (Gᵀ * M) *ᵥ v)
    (residual : (Gᵀ * M) *ᵥ u ≠ 0) (disjointMass : mixed M u v = 0) :
    C *ᵥ u ≠ 0 ∧ C *ᵥ v ≠ 0 := by
  have reverse : mixed M v u = 0 := by
    rw [mixed_transpose, symmetric.eq, dotProduct_comm]
    exact disjointMass
  exact ⟨curl_ne_zero_of_common G M C exactness positive common residual disjointMass,
    curl_ne_zero_of_common G M C exactness positive common.symm
      (fun zero => residual (common.trans zero)) reverse⟩

omit [Fintype F] [IsStrictOrderedRing 𝕜] in
/-- In the homogeneous tangent space, a zero row and zero curl force the field to
vanish without requiring another private lift. -/
theorem eq_zero_of_rows_and_curl_zero
    (exactness : LinearMap.ker C.mulVecLin ≤ LinearMap.range G.mulVecLin)
    (positive : ∀ x : E → 𝕜, x ≠ 0 → 0 < energy M x)
    {u : E → 𝕜} (rows : (Gᵀ * M) *ᵥ u = 0) (curlFree : C *ᵥ u = 0) : u = 0 := by
  apply eq_zero_of_common_curl_free G M C exactness positive curlFree (v := 0)
  · simpa only [mulVec_zero] using rows
  · simp [mixed]

end Curl

section Endpoint

variable {X Y : Type*} [AddCommGroup X] [Module 𝕜 X] [FiniteDimensional 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- Strict positivity on the tangent alone gives a unique endpoint minimizer on
an inhabited affine fiber, even for a globally singular endpoint metric. -/
theorem exists_unique_endpoint (Q : LinearMap.BilinForm 𝕜 X) (D : X →ₗ[𝕜] Y)
    (symmetric : Q.IsSymm) (tangent : ∀ z, D z = 0 → z ≠ 0 → 0 < Q z z)
    (v : X) :
    ∃! y : X, D y = D v ∧ ∀ z : X, D z = D v → Q y y ≤ Q z z := by
  let T := LinearMap.ker D
  have hcompl : IsCompl T (Q.orthogonal T) := by
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint symmetric.isRefl).2
    apply Submodule.disjoint_def.mpr
    intro z hz orth
    by_contra! h
    exact (tangent z hz h).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.mp orth) z hz)
  obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule 𝕜 X)))
  have hyD : D y = D v := by rw [← hzy, map_add, show D z = 0 from hz, zero_add]
  have strict (u : X) (hu : D u = D v) (hne : u ≠ y) : Q y y < Q u u := by
    have hz' : D (u - y) = 0 := by rw [map_sub, hu, hyD, sub_self]
    have horth := (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) (u - y) hz'
    have hrev : Q y (u - y) = 0 := by rw [symmetric.eq]; exact horth
    have hpos := tangent (u - y) hz' (sub_ne_zero.mpr hne)
    calc
      Q y y < Q y y + Q (u - y) (u - y) := lt_add_of_pos_right _ hpos
      _ = Q (y + (u - y)) (y + (u - y)) := by
        simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
          show Q (u - y) y = 0 from horth, hrev, add_zero, zero_add]
      _ = Q u u := by rw [add_sub_cancel]
  refine ⟨y, ⟨hyD, fun u hu => ?_⟩, ?_⟩
  · by_cases he : u = y
    · simp [he]
    · exact (strict u hu he).le
  · intro u hu
    by_contra hne
    exact (strict u hu.1 hne).not_ge (hu.2 y hyD)

end Endpoint

/-- A normal equation for a possibly infeasible dual test vector gives a global
lower bound on the constrained energy. The endpoint Gram may be singular. -/
theorem dual_endpoint_lower (Q : Matrix U U 𝕜) (D : Matrix N U 𝕜)
    (symmetry : Q.IsSymm) (nonnegative : QuadraticNonnegative Q)
    (y : U → 𝕜) (lam c : N → 𝕜) (normal : Q *ᵥ y = Dᵀ *ᵥ lam)
    {u : U → 𝕜} (feasible : D *ᵥ u = c) :
    2 * (c ⬝ᵥ lam) - energy Q y ≤ energy Q u := by
  have cross : mixed Q u y = c ⬝ᵥ lam := by
    rw [mixed, normal, dotProduct_mulVec, vecMul_transpose, feasible]
  have swap : mixed Q y u = mixed Q u y := by
    rw [mixed_transpose, symmetry.eq, dotProduct_comm]
    rfl
  have h := nonnegative (u - y)
  change 0 ≤ (u - y) ⬝ᵥ (Q *ᵥ (u - y)) at h
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
  change 0 ≤ (energy Q u - mixed Q u y) - (mixed Q y u - energy Q y) at h
  rw [swap, cross] at h
  linarith

/-- A feasible dual test attains its certified value. Every other vector in its
row fiber has at least this energy. -/
theorem stationary_endpoint (Q : Matrix U U 𝕜) (D : Matrix N U 𝕜)
    (symmetry : Q.IsSymm) (nonnegative : QuadraticNonnegative Q)
    (y : U → 𝕜) (lam c : N → 𝕜) (normal : Q *ᵥ y = Dᵀ *ᵥ lam) (realizes : D *ᵥ y = c) :
    energy Q y = c ⬝ᵥ lam ∧ ∀ u : U → 𝕜, D *ᵥ u = c → energy Q y ≤ energy Q u := by
  have value : energy Q y = c ⬝ᵥ lam := by
    rw [energy, mixed, normal, dotProduct_mulVec, vecMul_transpose, realizes]
  refine ⟨value, fun u hu => ?_⟩
  linarith only [value, dual_endpoint_lower Q D symmetry nonnegative y lam c normal hu]

/-- The same vector supplies both numerator costs. The lower bounds hold over
the full feasible fiber, so the factor applies to every feasible comparison at once. -/
theorem all_weights_of_endpoint_bounds {X : Type*} (mass curl : X → 𝕜)
    (feasible : Set X) (v : X) (hv : v ∈ feasible) {a b : 𝕜} (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ u ∈ feasible, a ≤ mass u) (hk : ∀ u ∈ feasible, b ≤ curl u) :
    ∀ t : 𝕜, 0 ≤ t → ∀ u ∈ feasible,
      mass v + t * curl v ≤ max (mass v / a) (curl v / b) * (mass u + t * curl u) := by
  let F := max (mass v / a) (curl v / b)
  have hF : 0 ≤ F := (div_nonneg (ha.le.trans (hm v hv)) ha.le).trans (le_max_left _ _)
  have hm' : mass v ≤ F * a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have hk' : curl v ≤ F * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  intro t ht u hu
  calc
    mass v + t * curl v ≤ F * a + t * (F * b) :=
      add_le_add hm' (mul_le_mul_of_nonneg_left hk' ht)
    _ = F * (a + t * b) := by ring
    _ ≤ F * (mass u + t * curl u) :=
      mul_le_mul_of_nonneg_left (add_le_add (hm u hu) (mul_le_mul_of_nonneg_left (hk u hu) ht)) hF

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype U] in
private lemma symmetric_pullback (M : Matrix E E 𝕜) (J : Matrix E U 𝕜) (h : M.IsSymm) :
    (Jᵀ * M * J).IsSymm := by
  change (Jᵀ * M * J)ᵀ = Jᵀ * M * J
  rw [transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]

/-- Fixed-instance mass and curl endpoint minima exist for a nonzero common residual.
The supported witness belongs to the original private chart. The comparison ranges
over every vector satisfying the full rows and all weights, including zero. -/
theorem fixed_patch_all_lengths
    (G : Matrix E N 𝕜) (M : Matrix E E 𝕜) (C : Matrix F E 𝕜) (W : Matrix F F 𝕜)
    (J : Matrix E U 𝕜) (injective : Function.Injective J.mulVecLin)
    (exactness : LinearMap.ker C.mulVecLin ≤ LinearMap.range G.mulVecLin)
    (massSymmetric : M.IsSymm) (curlSymmetric : W.IsSymm)
    (massPositive : ∀ x : E → 𝕜, x ≠ 0 → 0 < energy M x)
    (curlPositive : ∀ x : F → 𝕜, x ≠ 0 → 0 < energy W x)
    (support : Submodule 𝕜 (U → 𝕜)) (v : support) {c : N → 𝕜} (nonzero : c ≠ 0)
    (lift : (Gᵀ * M) *ᵥ (J *ᵥ v.val) = c)
    (other : E → 𝕜) (otherLift : (Gᵀ * M) *ᵥ other = c)
    (orthogonal : ∀ u : U → 𝕜, mixed M (J *ᵥ u) other = 0) :
    let D := (Gᵀ * M) * J
    let m (u : U → 𝕜) := energy M (J *ᵥ u)
    let k (u : U → 𝕜) := energy W (C *ᵥ (J *ᵥ u))
    ∃ uM uK : U → 𝕜, D *ᵥ uM = c ∧ D *ᵥ uK = c ∧ 0 < m uM ∧ 0 < k uK ∧
      (∀ u : U → 𝕜, D *ᵥ u = c → m uM ≤ m u ∧ k uK ≤ k u) ∧
      ∀ t : 𝕜, 0 ≤ t → ∀ u : U → 𝕜, D *ᵥ u = c →
        m v.val + t * k v.val ≤ max (m v.val / m uM) (k v.val / k uK) * (m u + t * k u) := by
  classical
  dsimp only
  let D := ((Gᵀ * M) * J).mulVecLin
  let A := C * J
  let massGram := Jᵀ * M * J
  let curlGram := Aᵀ * W * A
  have hm (u : U → 𝕜) : massGram.toBilin' u u = energy M (J *ᵥ u) := by
    rw [show massGram = Jᵀ * M * J from rfl, ← M.toBilin'_comp J J]
    exact M.toBilin'_apply' _ _
  have hk (u : U → 𝕜) : curlGram.toBilin' u u = energy W (C *ᵥ (J *ᵥ u)) := by
    rw [show curlGram = Aᵀ * W * A from rfl, ← W.toBilin'_comp A A, mulVec_mulVec]
    exact W.toBilin'_apply' _ _
  have hD (u : U → 𝕜) : D u = (Gᵀ * M) *ᵥ (J *ᵥ u) := (mulVec_mulVec ..).symm
  have hv : D v.val = c := (hD _).trans lift
  have hJ (u : U → 𝕜) (hu : u ≠ 0) : J *ᵥ u ≠ 0 := fun h =>
    hu (injective (show J.mulVecLin u = J.mulVecLin 0 from h.trans J.mulVecLin.map_zero.symm))
  have symMass : massGram.toBilin'.IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (symmetric_pullback M J massSymmetric)
  have symCurl : curlGram.toBilin'.IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (symmetric_pullback W A curlSymmetric)
  obtain ⟨uM, ⟨hM, minM⟩, _⟩ := exists_unique_endpoint massGram.toBilin' D symMass (fun u _ hu =>
    (hm u).symm ▸ massPositive _ (hJ u hu)) v.val
  have tangentCurl (u : U → 𝕜) (hu : D u = 0) (hne : u ≠ 0) : 0 < curlGram.toBilin' u u := by
    rw [hk]
    apply curlPositive
    intro h
    exact hJ u hne (eq_zero_of_rows_and_curl_zero G M C exactness massPositive
      ((hD u).symm.trans hu) h)
  obtain ⟨uK, ⟨hK, minK⟩, _⟩ := exists_unique_endpoint curlGram.toBilin' D symCurl tangentCurl v.val
  rw [hv] at hM hK minM minK
  simp only [hm] at minM
  simp only [hk] at minK
  have posM : 0 < energy M (J *ᵥ uM) := by
    apply massPositive
    intro h
    exact nonzero (by rw [← hM, hD, h, mulVec_zero])
  have posK : 0 < energy W (C *ᵥ (J *ᵥ uK)) :=
    curlPositive _ (curl_ne_zero_of_common G M C exactness massPositive
      (((hD uK).symm.trans hK).trans otherLift.symm)
      (fun h => nonzero (hK.symm.trans ((hD uK).trans h))) (orthogonal uK))
  refine ⟨uM, uK, hM, hK, posM, posK, fun u hu => ⟨minM u hu, minK u hu⟩, ?_⟩
  exact all_weights_of_endpoint_bounds _ _ {u | D u = c} v.val hv posM posK minM minK

end Max.PatchRepairLength
