import Mhd.Frontiers.RankOneKypLocalGrowth

/-! Strict feasible arcs through the joint tangent cone and sharpness of collision growth. -/

namespace Mhd.RankOneKypCollisionGrowth

open Matrix Filter RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds
open RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypJointVariation
open RankOneKypStorageRigidity RankOneKypLocalGrowth RankOneKypOuterProjection
open RankOneKypWitness (StrictFeasible)
open scoped MatrixOrder Matrix.Norms.Operator Topology

noncomputable section

private theorem skew_smul (A B W k : ℝ) :
    scaledSkew (k*A) (k*B) (k*W) = k • scaledSkew A B W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledSkew, cons_val_two, cons_val_three]

private theorem skew_add (A B W a b w : ℝ) :
    scaledSkew (A+a) (B+b) (W+w) = scaledSkew A B W + scaledSkew a b w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledSkew, cons_val_two, cons_val_three, add_comm]

private theorem scaled_zero (r : Root) :
    scaledPencil (centered r.point) r.A r.B r.W 1 = 0 := by
  rw [centered, ← pencil_eq_scaled _ r.W_pos.ne', one_mul, r.pencil_zero]

/-- A quadratic correction preserving both rotations when the first-order direction does. -/
def correction (r : Root) (E : Mat4) (k : ℝ) : Direction :=
  ⟨E, k*r.A, k*r.B, k*r.W, 1⟩

private theorem correction_smul (r : Root) (E : Mat4) (k c : ℝ) :
    lowerVariation (centered r.point) r.A r.B r.W (correction r (c • E) (c*k)) =
      c • lowerVariation (centered r.point) r.A r.B r.W (correction r E k) := by
  simp only [lowerVariation, correction, skew_smul, RankOneKypJointVariation.commutator,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  module

-- The differential along a perspective chord beats the endpoint difference
-- by the exact positive Gram term at the collision.
private theorem chord_variation (r : Root) (P : Mat4) (v : ℝ) :
    let Q := centered r.point
    let k := (v^2-1)/2
    let E := v • P - (1+k) • Q
    lowerVariation Q r.A r.B r.W (correction r E k) =
      scaledPencil P (v*r.A) (v*r.B) (v*r.W) 1 +
        (15/4 : ℝ) • ((P - v • Q) * lowerProjector * (P - v • Q)ᵀ) := by
  dsimp only
  rw [← sub_zero (scaledPencil P _ _ _ _), ← scaled_zero r]
  simp only [lowerVariation, correction, scaledPencil, skew_smul,
    RankOneKypJointVariation.commutator, transpose_smul, transpose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- At fixed rotations the lower differential attains an arbitrarily large
uniform positive margin. Only the verified strict anchor is needed. -/
theorem exists_correction (r : Root) (M : ℝ) (hM : 0 < M) :
    ∃ E : Mat4, ∃ k : ℝ, E.IsSymm ∧ 0 < k ∧
      (lowerVariation (centered r.point) r.A r.B r.W (correction r E k) -
        M • 1).PosSemidef := by
  obtain ⟨U, W, η, hw, hη, _, hU, _, _, hF⟩ :=
    RankOneKypCollisionAnchor.exists_strict_collision_anchor r.terminal_feasible.symmetric
      r.W_pos r.terminal_feasible.pencil_w
  let P := U - (6/5 : ℝ) • 1
  let v := W/r.W
  let k := (v^2-1)/2
  let E := v • P - (1+k) • centered r.point
  let c := M / (η/2)
  have hv : 1 < v := (one_lt_div r.W_pos).mpr hw
  have hk : 0 < k := by dsimp only [k]; nlinarith
  have hc : 0 < c := by dsimp only [c]; positivity
  have hP : P.IsSymm := hU.sub (isSymm_one.smul _)
  have hE : E.IsSymm := (hP.smul _).sub ((centered_symm r.point).smul _)
  have hw' := r.W_pos.trans hw
  have heq : scaledPencil P (v*r.A) (v*r.B) (v*r.W) 1 =
      pencil U (r.A / r.W) (r.B / r.W) W (4/3) := by
    have h : v*r.W = W := div_mul_cancel₀ _ r.W_pos.ne'
    unfold P
    rw [h, ← pencil_eq_scaled U hw'.ne', one_mul]
    congr 1 <;> dsimp only [v] <;> field_simp [r.W_pos.ne']
  have hG := (lowerProjector_posSemidef.mul_mul_conjTranspose_same
    (P - v • centered r.point)).smul (show (0 : ℝ) ≤ 15/4 by norm_num)
  rw [conjTranspose_eq_transpose_of_trivial] at hG
  have hD : (lowerVariation (centered r.point) r.A r.B r.W (correction r E k) -
      (η/2) • 1).PosSemidef := by
    unfold E k
    rw [chord_variation, heq]
    convert hF.add hG using 1
    abel
  refine ⟨c • E, c*k, hE.smul _, mul_pos hc hk, ?_⟩
  rw [correction_smul]
  have he := hD.smul hc.le
  rwa [smul_sub, smul_smul, show c * (η/2) = M from div_mul_cancel₀ _ (by positivity)] at he

/-- The coefficient of the first power of the arc parameter, including its linear correction. -/
def step (d e : Direction) (s : ℝ) : Direction :=
  ⟨d.Q + s • e.Q, d.A + s*e.A, d.B + s*e.B, d.W + s*e.W, d.ρ + s*e.ρ⟩

/-- The second-order remainder after extracting the linear variation of both
coefficients. The parameter `z` is zero at the lower endpoint and one at the upper. -/
private def remainder (r : Root) (d e : Direction) (s z : ℝ) : Mat4 :=
  let v := step d e s
  let Q := centered r.point
  let S := scaledSkew r.A r.B r.W
  let T := scaledSkew v.A v.B v.W
  let C := RankOneKypJointVariation.commutator
  (2 : ℝ) • C v.Q T - (15/4 : ℝ) • (v.Q * lowerProjector * v.Qᵀ) +
    (2*z*e.ρ) • C Q S + (2*z*v.ρ) • (C v.Q S + C Q T + s • C v.Q T)

private theorem expansion (r : Root) (d e : Direction) (s z : ℝ) :
    let v := step d e s
    let Q := centered r.point
    scaledPencil (Q + s • v.Q) (r.A + s*v.A) (r.B + s*v.B) (r.W + s*v.W)
      (1 + s*(z*v.ρ)) =
    s • (lowerVariation Q r.A r.B r.W d + (z*d.ρ) • ratioVariation Q r.A r.B r.W) +
      s^2 • (lowerVariation Q r.A r.B r.W e + remainder r d e s z) := by
  dsimp only
  rw [← zero_add (s • _ + _), ← scaled_zero r]
  simp only [remainder, step, lowerVariation, ratioVariation, scaledPencil, skew_add, skew_smul,
    RankOneKypJointVariation.commutator, transpose_add, transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

private theorem comm_symm {X : Mat4} (hX : X.IsSymm) (a b w : ℝ) :
    (RankOneKypJointVariation.commutator X (scaledSkew a b w)).IsSymm := by
  have hT : (scaledSkew a b w)ᵀ = -scaledSkew a b w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledSkew, cons_val_two, cons_val_three]
  rw [Matrix.IsSymm, RankOneKypJointVariation.commutator, transpose_sub, transpose_mul,
    transpose_mul, hT, hX.eq, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

private theorem remainder_symm (r : Root) {d e : Direction} (hd : d.Q.IsSymm)
    (he : e.Q.IsSymm) (s z : ℝ) : (remainder r d e s z).IsSymm := by
  have hv : (step d e s).Q.IsSymm := hd.add (he.smul _)
  have hQ := centered_symm r.point
  have hg := lowerProjector_posSemidef.mul_mul_conjTranspose_same (step d e s).Q
  rw [conjTranspose_eq_transpose_of_trivial] at hg
  exact ((((comm_symm hv _ _ _).smul _).sub
    ((isHermitian_iff_isSymm.mp hg.isHermitian).smul _)).add
      ((comm_symm hQ _ _ _).smul _)).add
    ((((comm_symm hv _ _ _).add (comm_symm hQ _ _ _)).add
      ((comm_symm hv _ _ _).smul _)).smul _)

private theorem continuous_remainder (r : Root) (d e : Direction) (z : ℝ) :
    Continuous (fun s : ℝ => remainder r d e s z) := by
  simp only [remainder, step, skew_add, skew_smul, RankOneKypJointVariation.commutator]
  fun_prop

private theorem norm_lower (X : Mat4) (hX : X.IsSymm) {M : ℝ} (h : ‖X‖ ≤ M) :
    (X + M • 1).PosSemidef := by
  have hb : (M • (1 : Mat4) - -X).PosSemidef := by
    apply Matrix.le_iff.mp
    rw [← Algebra.algebraMap_eq_smul_one]
    exact le_algebraMap_of_spectrum_le (fun t ht =>
      (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans
        (by rwa [norm_neg]))) (isHermitian_iff_isSymm.mpr hX.neg).isSelfAdjoint
  rwa [sub_neg_eq_add, add_comm] at hb

private theorem remainder_bound (r : Root) {d e : Direction} (hd : d.Q.IsSymm)
    (he : e.Q.IsSymm) (hρ : e.ρ = 1) (z : ℝ) {M : ℝ}
    (hM : ‖remainder r d (correction r 0 0) 0 z‖ < M) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (remainder r d e s z + M • 1).PosSemidef := by
  have h : ‖remainder r d e 0 z‖ < M := by simpa [remainder, step, correction, hρ] using hM
  filter_upwards [((continuous_remainder r d e z).norm.continuousAt
    (x := 0)).eventually (gt_mem_nhds h)] with s hs
  exact norm_lower _ (remainder_symm r hd he s z) (le_of_lt hs)

private theorem storage_bounds (r : Root) {d e : Direction} (hd : d.Q.IsSymm)
    (he : e.Q.IsSymm) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      let U := storage r.point + s • (step d e s).Q
      (U - (1/2 : ℝ) • 1).PosDef ∧ ((2 : ℝ) • 1 - U).PosDef := by
  have hc : Continuous (fun s => ‖s • (step d e s).Q‖) := by
    simp only [step]
    fun_prop
  have hz : ‖(0 : ℝ) • (step d e 0).Q‖ < 3/20 := by norm_num
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with s hs
  let X := s • (step d e s).Q
  have hx : ‖X‖ < 3/20 := hs
  have hX : X.IsSymm := (hd.add (he.smul _)).smul _
  constructor
  · convert r.storage_bounds.1.add_posSemidef (norm_lower X hX hx.le) using 1
    dsimp only [X]
    module
  · have hn : ‖-X‖ ≤ 1/4 := by rw [norm_neg]; linarith only [hx]
    convert r.storage_bounds.2.add_posSemidef (norm_lower _ hX.neg hn) using 1
    dsimp only [X]
    module

private theorem strict_endpoint (r : Root) (d e : Direction) (s z M : ℝ)
    (hs : 0 < s) (hs' : s^2 ≤ 1/12) (hw : 0 < r.W + s*(step d e s).W)
    (hl : (storage r.point + s • (step d e s).Q - (1/2 : ℝ) • 1).PosDef)
    (hu : ((2 : ℝ) • 1 - (storage r.point + s • (step d e s).Q)).PosDef)
    (hd : (lowerVariation (centered r.point) r.A r.B r.W d +
      (z*d.ρ) • ratioVariation (centered r.point) r.A r.B r.W).PosSemidef)
    (he : (lowerVariation (centered r.point) r.A r.B r.W e - (M+22) • 1).PosSemidef)
    (hR : (remainder r d e s z + M • 1).PosSemidef) :
    let v := step d e s
    let W := r.W + s*v.W
    (pencil (storage r.point + s • v.Q) ((r.A + s*v.A)/W) ((r.B + s*v.B)/W)
      ((1 + s*(z*v.ρ))*W) (4/3 - s^2) - s^2 • 1).PosDef := by
  let v := step d e s
  let W := r.W + s*v.W
  have hterm : (pencil (storage r.point + s • v.Q) ((r.A + s*v.A)/W) ((r.B + s*v.B)/W)
      ((1 + s*(z*v.ρ))*W) (4/3) - (22*s^2) • 1).PosSemidef := by
    rw [pencil_eq_scaled _ hw.ne', add_sub_right_comm, ← centered, expansion]
    convert (hd.smul hs.le).add ((he.add hR).smul (sq_nonneg s)) using 1
    module
  have hrest := pencil_restore_margin hl.posSemidef hu.posSemidef (sq_nonneg s) hs' hterm
  have hm : 0 < 22*s^2 - 96*s^2/5 - s^2 := by linarith only [sq_pos_of_pos hs]
  convert PosDef.posSemidef_add hrest ((PosDef.one : (1 : Mat4).PosDef).smul hm) using 1
  module

/-- A quadratic arc in the variables of the joint variation, with restoration
parameter `4/3 - s²` and strictly certified pencil margin `s²`. -/
def StrictArc (r : Root) (d e : Direction) (s : ℝ) : Prop :=
  let v := step d e s
  let W := r.W + s*v.W
  StrictFeasible (storage r.point + s • v.Q) ((r.A + s*v.A)/W) ((r.B + s*v.B)/W)
    W (1+s*v.ρ) (4/3-s^2) (s^2)

/-- Every jointly linearly feasible direction at the exact collision is realized
by a quadratic arc in the original strict problem. No rank condition on either
linearized endpoint is required. -/
theorem strict_arc_of_variations (r : Root) (d : Direction) (hd : d.Q.IsSymm)
    (hρ : 0 ≤ d.ρ)
    (h₀ : (lowerVariation (centered r.point) r.A r.B r.W d).PosSemidef)
    (h₁ : (upperVariation (centered r.point) r.A r.B r.W d).PosSemidef) :
    ∃ E : Mat4, ∃ k : ℝ, E.IsSymm ∧ 0 < k ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), StrictArc r d (correction r E k) s := by
  let R := fun z : ℝ => remainder r d (correction r 0 0) 0 z
  let M := ‖R 0‖ + ‖R 1‖ + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨E, k, hE, hk, he⟩ := exists_correction r (M+22) (by linarith)
  let e := correction r E k
  have hS : e.Q.IsSymm := hE
  have ha := remainder_bound r hd hS rfl 0 (M := M)
    (show ‖R 0‖ < M by unfold M; linarith only [norm_nonneg (R 1)])
  have hb := remainder_bound r hd hS rfl 1 (M := M)
    (show ‖R 1‖ < M by unfold M; linarith only [norm_nonneg (R 0)])
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), s^2 < 1/12 := by
    exact (show ContinuousAt (fun s : ℝ => s^2) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ)^2 < 1/12))
  have hW : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < r.W + s*(step d e s).W := by
    apply (show ContinuousAt (fun s : ℝ => r.W + s*(step d e s).W) 0 by
      simp only [step]; fun_prop).eventually
    exact lt_mem_nhds (by simpa using r.W_pos)
  have hr : ∀ᶠ s in 𝓝 (0 : ℝ), 1 + s*(step d e s).ρ < 7/5 := by
    exact (show ContinuousAt (fun s : ℝ => 1 + s*(step d e s).ρ) 0 by
      simp only [step]; fun_prop).eventually
        (gt_mem_nhds (by norm_num : 1 + (0 : ℝ) * (step d e 0).ρ < 7/5))
  refine ⟨E, k, hE, hk, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    ha.filter_mono nhdsWithin_le_nhds, hb.filter_mono nhdsWithin_le_nhds,
    (storage_bounds r hd hS).filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds, hW.filter_mono nhdsWithin_le_nhds,
    hr.filter_mono nhdsWithin_le_nhds] with s hs hL hH hU hs' hw hr'
  have hs₀ : 0 < s := hs
  have hρ' : 1 < 1 + s*(step d e s).ρ := by
    simp only [step, e, correction, mul_one]
    exact lt_add_of_pos_right _ (mul_pos hs₀ (add_pos_of_nonneg_of_pos hρ hs₀))
  have hlow := strict_endpoint r d e s 0 M hs₀ hs'.le hw hU.1 hU.2
    (by simpa using h₀) he hL
  have hhigh := strict_endpoint r d e s 1 M hs₀ hs'.le hw hU.1 hU.2
    (by simpa [upperVariation] using h₁) he hH
  refine ⟨r.terminal_feasible.symmetric.add ((hd.add (hS.smul s)).smul s),
    by linarith only [hs'], by linarith only [sq_pos_of_pos hs₀], hw, hρ', hr',
    sq_pos_of_pos hs₀, hU.1, hU.2, ?_, ?_⟩
  · simpa only [zero_mul, mul_zero, add_zero, one_mul] using hlow
  · rw [mul_comm (r.W + _)]
    simpa only [one_mul] using hhigh

/-- Tangents supported in storage, with the frequency, ratio and rotations fixed. -/
def storageDirection (X : Mat4) : Direction := ⟨X, 0, 0, 0, 0⟩

-- Six storage entries feed four independent pencil positions.
private def evenStorage (u b v t p f : ℝ) : Mat4 :=
  !![u, 0, 0, v; 0, b, t, 0; 0, t, p, 0; v, 0, 0, f]

private theorem gram_entry (X Y : Mat4) (i j : Fin 4) :
    (X * lowerProjector * Yᵀ) i j = X i 2 * Y j 2 + X i 3 * Y j 3 := by
  rw [mul_apply]
  norm_num [lowerProjector, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three]

private theorem evenVariation (r : Root) (u b v t p f : ℝ)
    (h₁ : 2*r.A*(u-b) + (2*r.W-15/4*r.z)*t - 15/4*r.w*v = 0)
    (h₂ : -2*r.W*u - 2*r.A*t - (2*r.B+15/4*r.y)*v + (2*r.W-15/4*r.z)*p = 0)
    (h₃ : 2*r.A*v + (2*r.B-15/4*r.y)*t - 15/4*r.w*f = 0)
    (h₄ : (2*r.B-15/4*r.y)*p - (2*r.B+15/4*r.y)*f - 2*r.W*v = 0) :
    lowerVariation (centered r.point) r.A r.B r.W
      (storageDirection (evenStorage u b v t p f)) = 0 := by
  rw [centered_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lowerVariation, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, gram_entry] <;>
    norm_num [storageDirection, evenStorage, scaledSkew,
      RankOneKypJointVariation.commutator, mul_apply, vecMul, dotProduct,
      Fin.sum_univ_four, cons_val_two, cons_val_three, Root.point] <;>
    first | ring1 | linear_combination h₁ | linear_combination h₂ | linear_combination h₃ |
      linear_combination h₄

/-- A two-parameter family in the kernel that the parity projection discards.
The parameters are exactly the entries at (0,3) and (1,2). -/
def hidden (r : Root) (v t : ℝ) : Mat4 :=
  let f := (2*r.A*v + (2*r.B-15/4*r.y)*t) / (15/4*r.w)
  let p := ((2*r.B+15/4*r.y)*f + 2*r.W*v) / (2*r.B-15/4*r.y)
  let u := (-2*r.A*t - (2*r.B+15/4*r.y)*v + (2*r.W-15/4*r.z)*p) / (2*r.W)
  let b := u + ((2*r.W-15/4*r.z)*t - 15/4*r.w*v) / (2*r.A)
  evenStorage u b v t p f

theorem hidden_entries (r : Root) (v t : ℝ) :
    hidden r v t 0 3 = v ∧ hidden r v t 1 2 = t := ⟨rfl, rfl⟩

theorem hidden_symm (r : Root) (v t : ℝ) : (hidden r v t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hidden_variation (r : Root) (v t : ℝ) :
    lowerVariation (centered r.point) r.A r.B r.W (storageDirection (hidden r v t)) = 0 := by
  have h₁ : 2*r.A ≠ 0 := (mul_pos (by norm_num) r.A_pos).ne'
  have h₂ : 2*r.W ≠ 0 := (mul_pos (by norm_num) r.W_pos).ne'
  have h₃ : 15/4*r.w ≠ 0 := (mul_pos (by norm_num) r.w_pos).ne'
  have h₄ : 2*r.B-15/4*r.y ≠ 0 := by linarith only [r.B_pos, r.y_neg]
  unfold hidden
  apply evenVariation
  · rw [sub_add_cancel_left, mul_neg, mul_div_cancel₀ _ h₁]
    ring
  · rw [neg_mul, neg_mul, mul_div_cancel₀ _ h₂]
    ring
  · rw [mul_div_cancel₀ _ h₃, sub_self]
  · rw [mul_div_cancel₀ _ h₄, add_sub_cancel_left, sub_self]

private theorem storage_line (r : Root) (X : Mat4) (s : ℝ)
    (hX : lowerVariation (centered r.point) r.A r.B r.W (storageDirection X) = 0) :
    pencil (storage r.point + s • X) (r.A/r.W) (r.B/r.W) r.W (4/3) =
      -(15/4*s^2) • (X * lowerProjector * Xᵀ) := by
  have hz : scaledSkew 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [scaledSkew, cons_val_two, cons_val_three]
  have h := pencil_eq_scaled (storage r.point + s • X) r.W_pos.ne' r.A r.B 1
  rw [one_mul, add_sub_right_comm, ← centered] at h
  rw [h]
  calc
    _ = scaledPencil (centered r.point) r.A r.B r.W 1 +
      s • lowerVariation (centered r.point) r.A r.B r.W (storageDirection X) +
      -(15/4*s^2) • (X * lowerProjector * Xᵀ) := by
      simp only [lowerVariation, storageDirection, hz, scaledPencil,
        RankOneKypJointVariation.commutator, transpose_add, transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_zero, Matrix.zero_mul]
      module
    _ = _ := by rw [scaled_zero, hX, smul_zero, zero_add, zero_add]

/-- Every nonzero hidden line immediately exits even the closed lower pencil.
The exact loss is a negative semidefinite Gram term of order two. -/
theorem hidden_line_fails (r : Root) (v t : ℝ) (ht : v ≠ 0 ∨ t ≠ 0)
    {s : ℝ} (hs : s ≠ 0) :
    ¬ (pencil (storage r.point + s • hidden r v t) (r.A/r.W) (r.B/r.W)
      r.W (4/3)).PosSemidef := by
  rw [storage_line r _ _ (hidden_variation r v t)]
  intro h
  have hdiag (i : Fin 4) := h.diag_nonneg (i := i)
  rcases ht with hv | ht
  · have hd := hdiag 0
    rw [Matrix.smul_apply, smul_eq_mul, gram_entry] at hd
    norm_num [hidden, evenStorage, cons_val_two, cons_val_three] at hd
    nlinarith only [hd, mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero hv)]
  · have hd := hdiag 1
    rw [Matrix.smul_apply, smul_eq_mul, gram_entry] at hd
    norm_num [hidden, evenStorage, cons_val_two, cons_val_three] at hd
    nlinarith only [hd, mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero ht)]

/-- All the hidden directions bend into the strict physical domain with both
rotations exactly fixed. The cost depends only on the quadratic increments. -/
theorem hidden_strict_arc (r : Root) (v t : ℝ) :
    ∃ E : Mat4, ∃ k : ℝ, E.IsSymm ∧ 0 < k ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        StrictFeasible (storage r.point + s • (hidden r v t + s • E))
          (r.A/r.W) (r.B/r.W) (r.W + s^2*(k*r.W)) (1+s^2) (4/3-s^2) (s^2) := by
  have hl := hidden_variation r v t
  have hu : upperVariation (centered r.point) r.A r.B r.W (storageDirection (hidden r v t)) = 0 :=
    by rw [upperVariation, hl]; simp [storageDirection]
  obtain ⟨E, k, hE, hk, h⟩ := strict_arc_of_variations r (storageDirection (hidden r v t))
    (hidden_symm r v t) le_rfl (hl.symm ▸ PosSemidef.zero) (hu.symm ▸ PosSemidef.zero)
  refine ⟨E, k, hE, hk, ?_⟩
  filter_upwards [h] with s hs
  have hw : 0 < r.W + s^2*(k*r.W) := by have := r.W_pos; positivity
  have heq (x : ℝ) : (x + s^2*(k*x))/(r.W + s^2*(k*r.W)) = x/r.W := by
    field_simp [r.W_pos.ne']
  simpa only [StrictArc, step, storageDirection, correction, zero_add, mul_one, ← mul_assoc s s,
    ← pow_two, heq] using hs

private theorem cost_le (r : Root) (U : Mat4) (a b : ℝ) {k s : ℝ}
    (hs : s^2 ≤ 1) :
    (ofStorage U a b (r.W + s^2*(k*r.W)) (1+s^2)).cost - r.point.cost ≤
      (64*r.W^2*(2*k+k^2))*s^2 := by
  have h : (1+s^2)*(7-5*(1+s^2)) ≤ 2 := by nlinarith only [sq_nonneg s, sq_nonneg (s^2)]
  have h₀ := mul_le_mul_of_nonneg_left h (show 0 ≤ 32*(r.W+s^2*(k*r.W))^2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 64*r.W^2*k^2*s^2 by positivity)
  simp only [ofStorage, ReducedPoint.cost, Root.point]
  nlinarith only [h₀, h₁]

private theorem entry_sq_le (X : Mat4) (i j : Fin 4) : (X i j)^2 ≤ entrySq X := by
  apply (Finset.single_le_sum (f := fun l => (X i l)^2)
    (fun l _ => sq_nonneg (X i l)) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (f := fun k => ∑ l, (X k l)^2)
    (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)

/-- Matching quadratic upper and lower bounds along strict points arbitrarily
close to the collision, even with both physical rotations fixed. The distance
is the full physical distance and the upper constant is independent of radius. -/
theorem quadratic_sharpness (r : Root) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ U : Mat4, ∃ W ρ t m : ℝ,
        let a := r.A/r.W
        let b := r.B/r.W
        let D := physicalDistSq r U a b W ρ
        let J := (ofStorage U a b W ρ).cost - r.point.cost
        StrictFeasible U a b W ρ t m ∧ 0 < D ∧ D < ε ∧ D/160 ≤ J ∧ J ≤ C*D := by
  obtain ⟨E, k, _, hk, harc⟩ := hidden_strict_arc r 1 0
  let a := r.A/r.W
  let b := r.B/r.W
  let U := fun s : ℝ => storage r.point + s • (hidden r 1 0 + s • E)
  let W := fun s : ℝ => r.W + s^2*(k*r.W)
  let D := fun s : ℝ => physicalDistSq r (U s) a b (W s) (1+s^2)
  let K := 64*r.W^2*(2*k+k^2)
  have hK : 0 < K := by have := r.W_pos; unfold K; positivity
  refine ⟨4*K, by positivity, ?_⟩
  intro ε hε
  have hD : Continuous D := by
    unfold D U W physicalDistSq entrySq
    fun_prop
  have hD₀ : D 0 = 0 := by simp [D, W, U, a, b, physicalDistSq, entrySq]
  have hclose : ∀ᶠ s in 𝓝 (0 : ℝ), D s < min ε ((1/10000 : ℝ)^2) :=
    hD.continuousAt.eventually (gt_mem_nhds (by rw [hD₀]; exact lt_min hε (by norm_num)))
  have hentry : ∀ᶠ s in 𝓝 (0 : ℝ), 1/2 < 1 + s*E 0 3 :=
    (show ContinuousAt (fun s : ℝ => 1+s*E 0 3) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num : 1/2 < 1+(0 : ℝ)*E 0 3))
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), s^2 < 1 :=
    (show ContinuousAt (fun s : ℝ => s^2) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ)^2 < 1))
  obtain ⟨s, hf, hdist, he, hs⟩ := (harc.and ((hclose.filter_mono nhdsWithin_le_nhds).and
    ((hentry.filter_mono nhdsWithin_le_nhds).and
      (hsmall.filter_mono nhdsWithin_le_nhds)))).exists
  obtain ⟨hε', hball⟩ := lt_min_iff.mp hdist
  have hs₀ : 0 < s^2 := hf.margin_pos
  have hentry' := entry_sq_le (U s - storage r.point) 0 3
  rw [show U s - storage r.point = s • (hidden r 1 0 + s • E) by unfold U; abel,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    (hidden_entries r 1 0).1] at hentry'
  have hlow : s^2 ≤ 4 * D s := by
    have hsq : (1/2 : ℝ)^2 ≤ (1+s*E 0 3)^2 := (sq_le_sq₀ (by norm_num)
      (by linarith only [he])).mpr he.le
    have h := mul_le_mul_of_nonneg_left hsq hs₀.le
    dsimp only [D, physicalDistSq]
    rw [show U s - storage r.point = s • (hidden r 1 0 + s • E) by unfold U; abel]
    nlinarith only [h, hentry', sq_nonneg (a-r.A/r.W), sq_nonneg (b-r.B/r.W),
      sq_nonneg (W s-r.W), sq_nonneg (1+s^2-1)]
  refine ⟨U s, W s, 1+s^2, 4/3-s^2, s^2, hf, by change 0 < D s; linarith only [hs₀, hlow],
    hε', ?_, ?_⟩
  · have htrace := (pencil_terminal_of_posSemidef hf.t_lower hf.t_upper.le
      hf.pencil_w_posSemidef).trace_nonneg
    have hg := strict_physical_growth r hf hball.le
    linarith only [hg, htrace, hf.rho_lower]
  · apply (cost_le r (U s) a b (k := k) hs.le).trans
    change K*s^2 ≤ 4*K*D s
    linarith only [mul_le_mul_of_nonneg_left hlow hK.le]

/-- No positive lower growth constant works for any power below two of the
physical distance, on any neighborhood, even on the original strict domain. -/
theorem subquadratic_growth_fails (r : Root) {p c δ : ℝ} (hp : p < 2)
    (hc : 0 < c) (hδ : 0 < δ) :
    ∃ U : Mat4, ∃ W ρ t m : ℝ,
      let a := r.A/r.W
      let b := r.B/r.W
      let D := physicalDistSq r U a b W ρ
      StrictFeasible U a b W ρ t m ∧ 0 < D ∧ D < δ ∧
        (ofStorage U a b W ρ).cost - r.point.cost < c * D ^ (p/2) := by
  obtain ⟨C, hC, h⟩ := quadratic_sharpness r
  have hq : 0 < 1-p/2 := by linarith
  have hcC := div_pos hc hC
  obtain ⟨U, W, ρ, t, m, hf, hD, hd, _, hu⟩ := h (min δ ((c/C)^((1-p/2)⁻¹)))
    (lt_min hδ (Real.rpow_pos_of_pos hcC _))
  obtain ⟨hd', hr⟩ := lt_min_iff.mp hd
  refine ⟨U, W, ρ, t, m, hf, hD, hd', hu.trans_lt ?_⟩
  have hb := (Real.lt_rpow_inv_iff_of_pos hD.le hcC.le hq).mp hr
  rw [Real.rpow_sub hD, Real.rpow_one, div_lt_div_iff₀ (Real.rpow_pos_of_pos hD _) hC] at hb
  rwa [mul_comm C]

/-! ### Tangent cone from arbitrary feasible secants -/

/-- The joint linearized cone in centered storage and scaled rotation variables. -/
def Linearized (r : Root) (d : Direction) : Prop :=
  d.Q.IsSymm ∧ 0 ≤ d.ρ ∧
    (lowerVariation (centered r.point) r.A r.B r.W d).PosSemidef ∧
    (upperVariation (centered r.point) r.A r.B r.W d).PosSemidef

/-- The original open feasible set with the two witness parameters existentially quantified. -/
def StrictPoint (U : Mat4) (a b W ρ : ℝ) : Prop :=
  ∃ t m : ℝ, StrictFeasible U a b W ρ t m

/-- Sequential tangent in scaled coordinates. The steps and the normalized
secants may vary independently, without any regularity or fixed-rank assumption. -/
def IsTangent (r : Root) (P : Mat4 → ℝ → ℝ → ℝ → ℝ → Prop) (d : Direction) : Prop :=
  ∃ s : ℕ → ℝ, ∃ v : ℕ → Direction,
    Tendsto s atTop (𝓝[>] 0) ∧
    Tendsto (fun n => (v n).Q) atTop (𝓝 d.Q) ∧
    Tendsto (fun n => (v n).A) atTop (𝓝 d.A) ∧
    Tendsto (fun n => (v n).B) atTop (𝓝 d.B) ∧
    Tendsto (fun n => (v n).W) atTop (𝓝 d.W) ∧
    Tendsto (fun n => (v n).ρ) atTop (𝓝 d.ρ) ∧
    ∀ᶠ n in atTop,
      let W := r.W + s n*(v n).W
      P (storage r.point + s n • (v n).Q)
        ((r.A + s n*(v n).A)/W) ((r.B + s n*(v n).B)/W) W (1+s n*(v n).ρ)

private theorem symm_limit {f : ℕ → Mat4} {X : Mat4} (h : Tendsto f atTop (𝓝 X))
    (hs : ∀ᶠ n in atTop, (f n).IsSymm) : X.IsSymm := by
  exact tendsto_nhds_unique_of_eventuallyEq ((continuous_id.matrix_transpose.tendsto X).comp h)
    h (hs.mono fun _ hi => hi.eq)

private theorem psd_limit {f : ℕ → Mat4} {X : Mat4} (h : Tendsto f atTop (𝓝 X))
    (hs : ∀ᶠ n in atTop, (f n).PosSemidef) : X.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_iff_isSymm.mpr (symm_limit h (hs.mono fun _ hi =>
      isHermitian_iff_isSymm.mp hi.isHermitian))
  · intro x
    have hc : Continuous (fun M : Mat4 => star x ⬝ᵥ M *ᵥ x) := by
      unfold dotProduct mulVec
      fun_prop
    exact ge_of_tendsto ((hc.tendsto X).comp h) (hs.mono fun _ hi => hi.dotProduct_mulVec_nonneg x)

private theorem skew_limit {v : ℕ → Direction} {d : Direction}
    (ha : Tendsto (fun n => (v n).A) atTop (𝓝 d.A))
    (hb : Tendsto (fun n => (v n).B) atTop (𝓝 d.B))
    (hw : Tendsto (fun n => (v n).W) atTop (𝓝 d.W)) :
    Tendsto (fun n => scaledSkew (v n).A (v n).B (v n).W) atTop
      (𝓝 (scaledSkew d.A d.B d.W)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact tendsto_const_nhds | exact ha | exact hb | exact hw |
      exact ha.neg | exact hb.neg | exact hw.neg

-- The polynomial extension of the pencil divided by the positive step.
private def slope (r : Root) (z : ℝ) (x : Mat4 × Mat4 × ℝ × ℝ) : Mat4 :=
  let Q := centered r.point
  let S := scaledSkew r.A r.B r.W
  let X := x.1
  let T := x.2.1
  let w := z*x.2.2.1
  let s := x.2.2.2
  let C := RankOneKypJointVariation.commutator
  (2 : ℝ) • (C X S + C Q T + s • C X T + w • C (Q+s • X) (S+s • T)) -
    (15/4 : ℝ) • (X * lowerProjector * Qᵀ + Q * lowerProjector * Xᵀ +
      s • (X * lowerProjector * Xᵀ))

private theorem continuous_slope (r : Root) (z : ℝ) : Continuous (slope r z) := by
  unfold slope RankOneKypJointVariation.commutator
  fun_prop

private theorem slope_zero (r : Root) (z : ℝ) (d : Direction) :
    slope r z (d.Q, scaledSkew d.A d.B d.W, d.ρ, 0) =
      lowerVariation (centered r.point) r.A r.B r.W d +
        (z*d.ρ) • ratioVariation (centered r.point) r.A r.B r.W := by
  simp only [slope, zero_smul, add_zero, lowerVariation, ratioVariation]
  module

private theorem slope_eq (r : Root) (s z : ℝ) (d : Direction) (hw : 0 < r.W + s*d.W) :
    s • slope r z (d.Q, scaledSkew d.A d.B d.W, d.ρ, s) =
      pencil (storage r.point + s • d.Q) ((r.A + s*d.A)/(r.W+s*d.W))
        ((r.B + s*d.B)/(r.W+s*d.W)) ((1+s*(z*d.ρ))*(r.W+s*d.W)) (4/3) := by
  rw [pencil_eq_scaled _ hw.ne', add_sub_right_comm, ← centered, ← zero_add (s • _),
    ← scaled_zero r]
  simp only [slope, scaledPencil, skew_add, skew_smul, RankOneKypJointVariation.commutator,
    transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

open RankOneKypRecoveryArcs (TerminalFeasible)

/-- Arbitrary sequences of terminal feasible points have only linearly feasible
limiting secants. This includes the singular zero face of both PSD cones. -/
theorem linearized_of_terminal_tangent (r : Root) (d : Direction)
    (h : IsTangent r TerminalFeasible d) : Linearized r d := by
  obtain ⟨s, v, hs, hQ, ha, hb, hw, hρ, hf⟩ := h
  obtain ⟨hs₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hs
  have hlim := hQ.prodMk_nhds ((skew_limit ha hb hw).prodMk_nhds (hρ.prodMk_nhds hs₀))
  have htest (z : ℝ) (hz : z = 0 ∨ z = 1) :
      (lowerVariation (centered r.point) r.A r.B r.W d +
        (z*d.ρ) • ratioVariation (centered r.point) r.A r.B r.W).PosSemidef := by
    rw [← slope_zero]
    apply psd_limit (((continuous_slope r z).tendsto _).comp hlim)
    filter_upwards [hf, hpos] with n hn hn'
    have hsn : 0 < s n := hn'
    have hp : (s n • slope r z ((v n).Q, scaledSkew (v n).A (v n).B (v n).W,
        (v n).ρ, s n)).PosSemidef := by
      rw [slope_eq r _ _ _ hn.w_pos]
      rcases hz with rfl | rfl
      · simpa only [zero_mul, mul_zero, add_zero, one_mul] using hn.pencil_w
      · rw [one_mul, mul_comm (1+_)]
        exact hn.pencil_v
    simpa only [smul_smul, inv_mul_cancel₀ hsn.ne', one_smul, Function.comp_apply] using
      hp.smul (inv_nonneg.mpr hsn.le)
  refine ⟨symm_limit hQ ?_, ge_of_tendsto hρ ?_, by simpa using htest 0 (Or.inl rfl),
    by simpa [upperVariation] using htest 1 (Or.inr rfl)⟩
  · filter_upwards [hf, hpos] with n hn hn'
    have hsn : 0 < s n := hn'
    have hsym := (hn.symmetric.sub r.terminal_feasible.symmetric).smul (s n)⁻¹
    simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsn.ne', one_smul] using hsym
  · filter_upwards [hf, hpos] with n hn hn'
    have hsn : 0 < s n := hn'
    have hprod : 0 ≤ s n * (v n).ρ := by linarith only [hn.rho_lower]
    exact nonneg_of_mul_nonneg_right hprod hsn

private theorem terminal_tangent_of_strict (r : Root) (d : Direction)
    (h : IsTangent r StrictPoint d) : IsTangent r TerminalFeasible d := by
  obtain ⟨s, v, hs, hQ, ha, hb, hw, hρ, hf⟩ := h
  refine ⟨s, v, hs, hQ, ha, hb, hw, hρ, ?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨t, m, ht⟩ := hn
  exact ⟨ht.w_pos, ht.rho_lower.le, ht.rho_upper, ht.storage_lower.posSemidef,
    ht.storage_upper.posSemidef,
    pencil_terminal_of_posSemidef ht.t_lower ht.t_upper.le ht.pencil_w_posSemidef,
    pencil_terminal_of_posSemidef ht.t_lower ht.t_upper.le ht.pencil_v_posSemidef⟩

private theorem strict_tangent_of_linearized (r : Root) (d : Direction) (h : Linearized r d) :
    IsTangent r StrictPoint d := by
  obtain ⟨hQ, hρ, h₀, h₁⟩ := h
  obtain ⟨E, k, _, _, harc⟩ := strict_arc_of_variations r d hQ hρ h₀ h₁
  let e := correction r E k
  let s := fun n : ℕ => (1 : ℝ)/(n+1)
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs₀, Eventually.of_forall fun n => ?_⟩
    change 0 < (1 : ℝ)/(n+1)
    positivity
  have hscalar (x y : ℝ) : Tendsto (fun n => x + s n*y) atTop (𝓝 x) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := x)).add (hs₀.mul (tendsto_const_nhds (x := y)))
  refine ⟨s, fun n => step d e (s n), hs, ?_, hscalar _ _, hscalar _ _, hscalar _ _,
    hscalar _ _, ?_⟩
  · simpa only [step, zero_smul, add_zero] using
      (tendsto_const_nhds (x := d.Q)).add (hs₀.smul (tendsto_const_nhds (x := e.Q)))
  · filter_upwards [hs.eventually harc] with n hn
    exact ⟨_, _, hn⟩

/-- The tangent cone to the strict problem agrees exactly with the joint
linearized cone, even though the collision itself is outside the strict set. -/
theorem strict_tangent_iff (r : Root) (d : Direction) :
    IsTangent r StrictPoint d ↔ Linearized r d :=
  ⟨fun h => linearized_of_terminal_tangent r d (terminal_tangent_of_strict r d h),
    strict_tangent_of_linearized r d⟩

/-- Passing to the inclusive terminal problem adds no limiting directions. -/
theorem terminal_tangent_iff (r : Root) (d : Direction) :
    IsTangent r TerminalFeasible d ↔ Linearized r d :=
  ⟨linearized_of_terminal_tangent r d,
    fun h => terminal_tangent_of_strict r d (strict_tangent_of_linearized r d h)⟩

/-- The zero-cost tangent directions are precisely the symmetric joint kernel
with zero ratio slope. Every such direction admits a strict quadratic arc. -/
theorem critical_tangent_iff (r : Root) (d : Direction) :
    IsTangent r StrictPoint d ∧ normalizedCostVariation r.W d = 0 ↔
      d.Q.IsSymm ∧ d.ρ = 0 ∧ lowerVariation (centered r.point) r.A r.B r.W d = 0 := by
  rw [strict_tangent_iff]
  have hdual := RankOneKypJointDual.atCollision r
  constructor
  · rintro ⟨⟨hs, hρ, hl, hu⟩, hc⟩
    obtain ⟨hρ', hl', _⟩ := (hdual.costVariation_eq_zero_iff d hs hρ hl hu).mp hc
    exact ⟨hs, hρ', hl'⟩
  · rintro ⟨hs, hρ, hl⟩
    have hu : upperVariation (centered r.point) r.A r.B r.W d = 0 := by
      rw [upperVariation, hρ, hl, zero_smul, zero_add]
    have h : Linearized r d :=
      ⟨hs, hρ.ge, hl.symm ▸ PosSemidef.zero, hu.symm ▸ PosSemidef.zero⟩
    exact ⟨h, (hdual.costVariation_eq_zero_iff d hs hρ.ge h.2.2.1 h.2.2.2).mpr ⟨hρ, hl, hu⟩⟩

end
end Mhd.RankOneKypCollisionGrowth
