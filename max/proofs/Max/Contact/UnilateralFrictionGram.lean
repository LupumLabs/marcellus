import Max.Contact.UnilateralFrictionCertificate

/-! # Exact Gram lifts for unequal circular friction cones

The positive maps between two three-dimensional circular cones are the
image of the positive semidefinite real four-by-four matrices under a linear
reconstruction. Both cone coefficients are strictly positive.
-/

namespace Max.UnilateralFrictionGram

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionCertificate
  UnilateralWrenchEnergy

set_option autoImplicit false

variable {K : Type*}

abbrev Gram (K : Type*) := Matrix (Fin 4) (Fin 4) K

/-- Decode the three symmetric two-by-two blocks of the symmetrized Gram matrix. -/
def reconstruct [Field K] (μ ν : K) (Q : Gram K) : Block K :=
  of ![![(Q 0 0 + Q 1 1 + Q 2 2 + Q 3 3) / (4 * ν),
         (Q 0 0 + Q 1 1 - Q 2 2 - Q 3 3) / (4 * μ * ν),
         (Q 0 2 + Q 2 0 + Q 1 3 + Q 3 1) / (4 * μ * ν)],
       ![(Q 0 0 - Q 1 1 + Q 2 2 - Q 3 3) / 4,
         (Q 0 0 - Q 1 1 - Q 2 2 + Q 3 3) / (4 * μ),
         (Q 0 2 + Q 2 0 - Q 1 3 - Q 3 1) / (4 * μ)],
       ![(Q 0 1 + Q 1 0 + Q 2 3 + Q 3 2) / 4,
         (Q 0 1 + Q 1 0 - Q 2 3 - Q 3 2) / (4 * μ),
         (Q 0 3 + Q 3 0 + Q 1 2 + Q 2 1) / (4 * μ)]]

theorem reconstruct_real (μ ν : ℚ) (Q : Gram ℚ) :
    realMatrix (reconstruct μ ν Q) = reconstruct (μ : ℝ) ν (realMatrix Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reconstruct, realMatrix, Matrix.cons_val_two, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul]

/-- The reconstructed normal entry is the Gram trace scaled by the source coefficient. -/
theorem trace_reconstruct [Field K] [CharZero K] (μ ν : K) (hν : ν ≠ 0) (Q : Gram K) :
    trace Q = 4 * ν * reconstruct μ ν Q 0 0 := by
  simp only [trace, Fin.sum_univ_four, diag_apply, reconstruct, of_apply, cons_val_zero]
  field_simp

/-- Reconstruction is linear in the Gram entries. -/
def reconstructLinear [Field K] (μ ν : K) : Gram K →ₗ[K] Block K where
  toFun := reconstruct μ ν
  map_add' Q R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reconstruct, Matrix.cons_val_two, div_eq_mul_inv] <;> ring
  map_smul' c Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reconstruct, Matrix.cons_val_two, div_eq_mul_inv] <;> ring

@[simp] theorem reconstructLinear_apply [Field K] (μ ν : K) (Q : Gram K) :
    reconstructLinear μ ν Q = reconstruct μ ν Q := rfl

/-- The affine Gram pencil. Its two diagonal blocks are `H₀ ± μ H₁`,
where `Hⱼ` encodes column `j`. The off-diagonal block is `μ H₂` plus
the skew matrix with upper entry `z`. -/
def gramLift [Ring K] (μ ν : K) (A : Block K) (z : K) : Gram K :=
  let a (j : Fin 3) := ν * A 0 j + A 1 j
  let b (j : Fin 3) := A 2 j
  let d (j : Fin 3) := ν * A 0 j - A 1 j
  of ![![a 0 + μ * a 1, b 0 + μ * b 1, μ * a 2, μ * b 2 + z],
       ![b 0 + μ * b 1, d 0 + μ * d 1, μ * b 2 - z, μ * d 2],
       ![μ * a 2, μ * b 2 - z, a 0 - μ * a 1, b 0 - μ * b 1],
       ![μ * b 2 + z, μ * d 2, b 0 - μ * b 1, d 0 - μ * d 1]]

theorem reconstruct_gramLift [Field K] [CharZero K] (μ ν : K) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (A : Block K) (z : K) : reconstruct μ ν (gramLift μ ν A z) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reconstruct, gramLift, Matrix.cons_val_two] <;>
    field_simp <;> ring

theorem gramLift_reconstruct [Field K] [CharZero K] (μ ν : K) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (Q : Gram K) (hQ : Q.IsSymm) :
    gramLift μ ν (reconstruct μ ν Q) ((Q 0 3 - Q 1 2) / 2) = Q := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h30 := hQ.apply 0 3
  have h21 := hQ.apply 1 2
  have h31 := hQ.apply 1 3
  have h32 := hQ.apply 2 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramLift, reconstruct, Matrix.cons_val_two, h10, h20, h30, h21, h31, h32] <;>
    field_simp <;> ring

private theorem gramLift_isSymm (μ ν : ℝ) (A : Block ℝ) (z : ℝ) :
    (gramLift μ ν A z).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def detDirection : Gram ℝ :=
  of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]

private theorem gramLift_eq_add (μ ν : ℝ) (A : Block ℝ) (z : ℝ) :
    gramLift μ ν A z = gramLift μ ν A 0 + z • detDirection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramLift, detDirection, Matrix.cons_val_two] <;> ring

private def qform (Q : Gram ℝ) (w : Fin 4 → ℝ) : ℝ := w ⬝ᵥ (Q *ᵥ w)

private theorem qform_detDirection (w : Fin 4 → ℝ) :
    qform detDirection w = 2 * (w 0 * w 3 - w 1 * w 2) := by
  simp [qform, detDirection, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two]
  ring

private def productVector (s t u v : ℝ) : Fin 4 → ℝ := ![s*u, s*v, t*u, t*v]

/-- A null vector of the determinant direction reshapes to a two-by-two
matrix of rank at most one. -/
private theorem productVector_of_qform_eq_zero (w : Fin 4 → ℝ)
    (h : qform detDirection w = 0) : ∃ s t u v, w = productVector s t u v := by
  rw [qform_detDirection] at h
  have det : w 0 * w 3 = w 1 * w 2 := by linarith only [h]
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · refine ⟨0, 1, w 2, w 3, ?_⟩
      funext i
      fin_cases i <;> simp [productVector, Matrix.cons_val_two, h0, h1]
    · have h2 : w 2 = 0 := (mul_eq_zero.mp (by simpa [h0] using det.symm)).resolve_left h1
      refine ⟨1, w 3 / w 1, w 0, w 1, ?_⟩
      funext i
      fin_cases i <;> simp [productVector, Matrix.cons_val_two, h0, h2, h1]
  · have last : w 3 = w 2 / w 0 * w 1 := by
      field_simp
      linear_combination det
    refine ⟨1, w 2 / w 0, w 0, w 1, ?_⟩
    funext i
    fin_cases i <;> simp [productVector, Matrix.cons_val_two, h0, ← last]

private def rim (μ s t : ℝ) : Vec3 ℝ := ![s^2 + t^2, μ * (s^2 - t^2), 2 * μ * s * t]

private def coneQuadratic (ν : ℝ) (f : Vec3 ℝ) (u v : ℝ) : ℝ :=
  (ν * f 0 + f 1) * u^2 + 2 * f 2 * u * v + (ν * f 0 - f 1) * v^2

private theorem qform_gramLift_product (μ ν : ℝ) (A : Block ℝ) (z s t u v : ℝ) :
    qform (gramLift μ ν A z) (productVector s t u v) =
      coneQuadratic ν (A *ᵥ rim μ s t) u v := by
  simp [qform, gramLift, productVector, coneQuadratic, rim, mulVec, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_three, Matrix.cons_val_two]
  ring

private theorem rim_mem (μ s t : ℝ) : InCone μ (rim μ s t) := by
  refine ⟨by simp [rim]; positivity, ?_⟩
  simp [rim, Matrix.cons_val_two]
  exact le_of_eq (by ring)

/-- A nonnegative binary form has a triangular sum-of-squares factor,
including when its first diagonal entry is zero. -/
private theorem binary_decompose (a b d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : b^2 ≤ a*d) :
    ∃ s t r : ℝ, s^2 = a ∧ s*t = b ∧ t^2 + r^2 = d := by
  rcases ha.eq_or_lt with ha_zero | ha_pos
  · have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [← ha_zero] using hdet) (sq_nonneg b))
    exact ⟨0, 0, Real.sqrt d, by simp [← ha_zero], by simp [hb], by simp [Real.sq_sqrt hd]⟩
  · let s := Real.sqrt a
    let t := b / s
    have hs : 0 < s := Real.sqrt_pos.2 ha_pos
    have hs_sq : s^2 = a := Real.sq_sqrt ha
    have hst : s*t = b := by
      dsimp [t]
      field_simp [ne_of_gt hs]
    have ht_sq : t^2 ≤ d := by
      dsimp [t]
      rw [div_pow, hs_sq]
      exact (div_le_iff₀ ha_pos).2 (by simpa only [mul_comm a d] using hdet)
    refine ⟨s, t, Real.sqrt (d - t^2), hs_sq, hst, ?_⟩
    rw [Real.sq_sqrt (sub_nonneg.2 ht_sq)]
    ring

private theorem binary_iff (a b d : ℝ) :
    (0 ≤ a ∧ 0 ≤ d ∧ b^2 ≤ a*d) ↔
      ∀ u v : ℝ, 0 ≤ a*u^2 + 2*b*u*v + d*v^2 := by
  constructor
  · rintro ⟨ha, hd, hdet⟩ u v
    obtain ⟨s, t, r, hs, hst, htr⟩ := binary_decompose a b d ha hd hdet
    rw [← hs, ← hst, ← htr]
    calc
      0 ≤ (s*u + t*v)^2 + (r*v)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · intro psd
    have ha : 0 ≤ a := by simpa using psd 1 0
    have hd : 0 ≤ d := by simpa using psd 0 1
    refine ⟨ha, hd, ?_⟩
    rcases ha.eq_or_lt with ha_zero | ha_pos
    · have bound : 0 ≤ -(d+2)*b^2 := calc
        _ ≤ a * (-(d+1))^2 + 2*b*(-(d+1))*b + d*b^2 := psd (-(d+1)) b
        _ = _ := by rw [← ha_zero]; ring
      rw [← ha_zero, zero_mul]
      by_contra! hb
      exact (mul_neg_of_neg_of_pos (by linarith only [hd] : -(d+2) < 0) hb).not_ge bound
    · apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ ha_pos
      calc
        0 ≤ a*b^2 + 2*b*b*(-a) + d*(-a)^2 := psd b (-a)
        _ = a * (a*d - b^2) := by ring

private theorem cone_entries (ν : ℝ) (hν : 0 < ν) (f : Vec3 ℝ) :
    InCone ν f ↔
      0 ≤ ν*f 0 + f 1 ∧ 0 ≤ ν*f 0 - f 1 ∧ (f 2)^2 ≤ (ν*f 0 + f 1) * (ν*f 0 - f 1) := by
  constructor
  · rintro ⟨hn, h⟩
    have normal := mul_nonneg hν.le hn
    have square : (f 1)^2 ≤ (ν*f 0)^2 := by linarith only [h, sq_nonneg (f 2)]
    have bound := sq_le_sq.mp square
    rw [abs_of_nonneg normal] at bound
    exact ⟨by linarith only [bound, neg_le_abs (f 1)],
      by linarith only [bound, le_abs_self (f 1)], by nlinarith only [h]⟩
  · rintro ⟨ha, hd, hdet⟩
    have normal : 0 ≤ ν*f 0 := by linarith only [ha, hd]
    exact ⟨nonneg_of_mul_nonneg_right normal hν, by nlinarith only [hdet]⟩

private theorem cone_iff_coneQuadratic (ν : ℝ) (hν : 0 < ν) (f : Vec3 ℝ) :
    InCone ν f ↔ ∀ u v, 0 ≤ coneQuadratic ν f u v :=
  (cone_entries ν hν f).trans (binary_iff _ _ _)

/-- Two parametrized rim vectors suffice for any cone load. -/
private theorem rim_decompose (μ : ℝ) (hμ : 0 < μ) (f : Vec3 ℝ) (hf : InCone μ f) :
    ∃ s t r : ℝ, rim μ s t + rim μ 0 r = f := by
  obtain ⟨ha, hd, hdet⟩ := (cone_entries μ hμ f).mp hf
  let a := (μ*f 0 + f 1) / (2*μ)
  let b := f 2 / (2*μ)
  let d := (μ*f 0 - f 1) / (2*μ)
  have scale : 0 ≤ 2*μ := by positivity
  have det : b^2 ≤ a*d := by
    dsimp [a, b, d]
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right hdet (sq_nonneg _)
  obtain ⟨s, t, r, hs, hst, htr⟩ :=
    binary_decompose a b d (div_nonneg ha scale) (div_nonneg hd scale) det
  refine ⟨s, t, r, ?_⟩
  funext i
  fin_cases i
  · change s^2+t^2+(0^2+r^2) = f 0
    calc
      _ = s^2 + (t^2+r^2) := by ring
      _ = a + d := by rw [hs, htr]
      _ = f 0 := by dsimp [a, d]; field_simp [ne_of_gt hμ]; ring
  · change μ*(s^2-t^2)+μ*(0^2-r^2) = f 1
    calc
      _ = μ * (s^2 - (t^2+r^2)) := by ring
      _ = μ * (a - d) := by rw [hs, htr]
      _ = f 1 := by dsimp [a, d]; field_simp [ne_of_gt hμ]; ring
  · change 2*μ*s*t+2*μ*0*r = f 2
    calc
      _ = 2*μ*(s*t) := by ring
      _ = 2*μ*b := by rw [hst]
      _ = f 2 := by dsimp [b]; field_simp [ne_of_gt hμ]

private theorem coneQuadratic_add (ν : ℝ) (f g : Vec3 ℝ) (u v : ℝ) :
    coneQuadratic ν (f + g) u v = coneQuadratic ν f u v + coneQuadratic ν g u v := by
  simp [coneQuadratic]
  ring

private theorem gram_psd_iff (Q : Gram ℝ) :
    Q.PosSemidef ↔ Q.IsSymm ∧ ∀ w, 0 ≤ qform Q w := by
  simp only [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, star_trivial, qform]

/-- A block preserves the cone exactly when its affine Gram pencil has
a positive semidefinite value. -/
theorem mapsCone_iff_gramLift (μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν) (A : Block ℝ) :
    MapsCone μ ν A ↔ ∃ z : ℝ, (gramLift μ ν A z).PosSemidef := by
  constructor
  · intro maps
    have pos : ∃ w, 0 < qform detDirection w := by
      refine ⟨![1,0,0,1], ?_⟩
      rw [qform_detDirection]
      change (0 : ℝ) < 2 * (1*1 - 0*0)
      norm_num
    have neg : ∃ w, qform detDirection w < 0 := by
      refine ⟨![1,0,0,-1], ?_⟩
      rw [qform_detDirection]
      change (2 * (1*(-1) - 0*0) : ℝ) < 0
      norm_num
    have valid (w : Fin 4 → ℝ) (h : qform detDirection w = 0) :
        0 ≤ qform (gramLift μ ν A 0) w := by
      obtain ⟨s, t, u, v, rfl⟩ := productVector_of_qform_eq_zero w h
      rw [qform_gramLift_product]
      exact (cone_iff_coneQuadratic ν hν _).mp (maps _ (rim_mem μ s t)) u v
    obtain ⟨l, bound⟩ := multiplier_of_null_nonnegative detDirection (gramLift μ ν A 0) pos neg valid
    refine ⟨-l, (gram_psd_iff _).mpr ⟨gramLift_isSymm μ ν A _, fun w => ?_⟩⟩
    rw [gramLift_eq_add, neg_smul, ← sub_eq_add_neg]
    simpa only [qform, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg] using bound w
  · rintro ⟨z, hz⟩ f hf
    apply (cone_iff_coneQuadratic ν hν _).mpr
    intro u v
    obtain ⟨s, t, r, split⟩ := rim_decompose μ hμ f hf
    rw [← split, mulVec_add, coneQuadratic_add]
    have nonnegative := ((gram_psd_iff _).mp hz).2
    apply add_nonneg <;> rw [← qform_gramLift_product μ ν A z] <;> exact nonnegative _

/-- Reconstruction maps the PSD cone onto all blocks preserving the
unequal friction cones, including blocks on the boundary. -/
theorem mapsCone_iff_gram (μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν) (A : Block ℝ) :
    MapsCone μ ν A ↔ ∃ Q : Gram ℝ, Q.PosSemidef ∧ reconstruct μ ν Q = A := by
  rw [mapsCone_iff_gramLift μ ν hμ hν]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨gramLift μ ν A z, hz, reconstruct_gramLift μ ν (ne_of_gt hμ) (ne_of_gt hν) A z⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨(Q 0 3 - Q 1 2) / 2, ?_⟩
    rwa [gramLift_reconstruct μ ν (ne_of_gt hμ) (ne_of_gt hν) Q (isHermitian_iff_isSymm.mp hQ.1)]

end Max.UnilateralFrictionGram
