import Mhd.Frontiers.RankOneKypCollisionBase
import Mhd.Frontiers.RankOneKypOuterProjection

/-! Recovery of the storage entries deleted by the parity projection. -/

namespace Mhd.RankOneKypStorageRigidity

open Matrix RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds
open RankOneKypLowerCertificates RankOneKypOuterProjection

noncomputable section

/-- Squared Frobenius norm of a storage or pencil matrix. -/
def entrySq (M : Mat4) : ℝ := ∑ i, ∑ j, (M i j) ^ 2

theorem entrySq_nonneg (M : Mat4) : 0 ≤ entrySq M := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem entrySq_eq_zero {M : Mat4} : entrySq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    unfold entrySq at h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j
      (Finset.mem_univ j)
    simpa using hj
  · rintro rfl
    simp [entrySq]

/-- The storage entries deleted by the parity projection, measured from the
diagonal reference `(6/5)I`. -/
def forgotten (U : Mat4) : Mat4 := U - storage (ofStorage U 0 0 0 0)

private theorem forgotten_eq (U : Mat4) (hU : U.IsSymm) :
    forgotten U = !![U 0 0 - 6 / 5, 0, 0, U 0 3;
      0, U 1 1 - 6 / 5, U 1 2, 0;
      0, U 1 2, U 2 2 - 6 / 5, 0;
      U 0 3, 0, 0, U 3 3 - 6 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [forgotten, storage, ofStorage, Matrix.sub_apply, cons_val_two, cons_val_three,
      hU.apply 0 1, hU.apply 0 2, hU.apply 0 3, hU.apply 1 2, hU.apply 1 3, hU.apply 2 3] <;>
    simp only [sub_eq_zero] <;>
    first | rfl | exact hU.apply 0 2 | exact hU.apply 0 3 | exact hU.apply 1 2 |
      exact hU.apply 1 3 | exact hU.apply 2 3

/-- The retained storage distance counts each independent off-diagonal entry twice. -/
theorem storageSq_eq (p q : ReducedPoint) :
    entrySq (storage p - storage q) =
      2 * ((p.x - q.x) ^ 2 + (p.z - q.z) ^ 2 + (p.w - q.w) ^ 2 + (p.y - q.y) ^ 2) := by
  norm_num [entrySq, storage, Matrix.sub_apply, Fin.sum_univ_four, cons_val_two, cons_val_three]
  ring

/-- Pythagoras for the retained and forgotten storage entries. -/
theorem storageSq_decomp {U : Mat4} (hU : U.IsSymm) (q : ReducedPoint) (a b W ρ : ℝ) :
    entrySq (U - storage q) =
      entrySq (storage (ofStorage U a b W ρ) - storage q) + entrySq (forgotten U) := by
  rw [storageSq_eq, forgotten_eq U hU]
  norm_num [entrySq, storage, ofStorage, Matrix.sub_apply, Fin.sum_univ_four,
    cons_val_two, cons_val_three, hU.apply 0 1, hU.apply 0 2, hU.apply 0 3,
    hU.apply 1 2, hU.apply 1 3, hU.apply 2 3]
  ring

private theorem gram_entry (M : Mat4) (i j : Fin 4) :
    (M * lowerProjector * Mᵀ) i j = M i 2 * M j 2 + M i 3 * M j 3 := by
  rw [Matrix.mul_apply]
  norm_num [lowerProjector, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three]

private theorem gram_trace (M : Mat4) :
    (M * lowerProjector * Mᵀ).trace = entrySq (M * lowerProjector) := by
  simp only [Matrix.trace, entrySq]
  congr 1
  ext i
  change (M * lowerProjector * Mᵀ) i i = _
  rw [gram_entry]
  norm_num [lowerProjector, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three, sq]

/-- The projected trace is the full trace plus the forgotten Gram penalty. -/
theorem trace_decomp {U : Mat4} (hU : U.IsSymm) (a b W ρ : ℝ) :
    (pencil (storage (ofStorage U a b W ρ)) a b W (4 / 3)).trace =
      (pencil U a b W (4 / 3)).trace + (15 / 4) * entrySq (forgotten U * lowerProjector) := by
  rw [projected_pencil_eq hU]
  simp only [Matrix.trace_add, Matrix.trace_smul, trace_conjugate, smul_eq_mul, gram_trace]
  change (1 / 2 : ℝ) * ((pencil U a b W (4 / 3)).trace + (pencil U a b W (4 / 3)).trace) +
      15 / 4 * entrySq (forgotten U * lowerProjector) = _
  ring

/-- The full trace is bounded by its projected counterpart at any terminal point. -/
theorem trace_le {U : Mat4} {a b W ρ : ℝ} (hU : U.IsSymm) :
    (pencil U a b W (4 / 3)).trace ≤ (pencil (storage (ofStorage U a b W ρ)) a b W (4 / 3)).trace := by
  rw [trace_decomp hU]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (entrySq_nonneg _))

private theorem abs_entry_le_trace {F : Mat4} (hF : F.PosSemidef)
    {i j : Fin 4} (hij : i ≠ j) : |F i j| ≤ F.trace := by
  have hdiag : 0 ≤ F i i + F j j := add_nonneg hF.diag_nonneg hF.diag_nonneg
  have hsym := (isHermitian_iff_isSymm.mp hF.isHermitian).apply i j
  have hminor := (hF.submatrix (![i, j] : Fin 2 → Fin 4)).det_nonneg
  norm_num [det_fin_two, submatrix, hsym] at hminor
  have hentry : |F i j| ≤ F i i + F j j := by
    rw [← abs_of_nonneg hdiag, ← sq_le_sq]
    nlinarith only [hminor, sq_nonneg (F i i), sq_nonneg (F j j)]
  refine hentry.trans ?_
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : Fin 4 => F k k) (s := {i, j}) (t := Finset.univ)
    (Finset.subset_univ _) (fun _ _ _ => hF.diag_nonneg)
  simpa [Matrix.trace, Finset.sum_pair hij] using hsum

private theorem pencil_odd_entries (U : Mat4) (hU : U.IsSymm) (a b W ρ : ℝ) :
    let p := ofStorage U a b W ρ
    let E := forgotten U
    let F := pencil U a b W (4 / 3)
    F 0 1 = 2 * p.A * (E 0 0 - E 1 1) +
      ((2 * p.W - 15 / 4 * p.z) * E 1 2 - 15 / 4 * p.w * E 0 3) ∧
    F 0 2 = -2 * p.W * E 0 0 +
      (-(2 * p.A) * E 1 2 - (2 * p.B + 15 / 4 * p.y) * E 0 3 +
        (2 * p.W - 15 / 4 * p.z) * E 2 2) := by
  dsimp only
  rw [forgotten_eq U hU]
  constructor <;>
    simp only [pencil_terminal_eq, Matrix.sub_apply, Matrix.add_apply, terminalPenalty,
      Matrix.smul_apply, gram_entry] <;>
    norm_num [drift, J0, skew, ofStorage, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply,
      vecMul, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three, Fin.ext_iff,
      hU.apply 0 1, hU.apply 0 2, hU.apply 0 3, hU.apply 1 2, hU.apply 1 3, hU.apply 2 3] <;>
    ring

private theorem abs_linear_bound {a b c x y z L H : ℝ}
    (ha : a ^ 2 + b ^ 2 + c ^ 2 ≤ L ^ 2) (hx : x ^ 2 + y ^ 2 + z ^ 2 ≤ H ^ 2)
    (hL : 0 ≤ L) (hH : 0 ≤ H) : |a * x + b * y + c * z| ≤ L * H := by
  rw [← abs_of_nonneg (mul_nonneg hL hH), ← sq_le_sq]
  calc
    _ ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have h := add_nonneg (add_nonneg (sq_nonneg (a * y - b * x))
        (sq_nonneg (a * z - c * x))) (sq_nonneg (b * z - c * y))
      nlinarith only [h]
    _ ≤ L ^ 2 * H ^ 2 := mul_le_mul ha hx (by positivity) (by positivity)
    _ = (L * H) ^ 2 := by ring

private theorem sq_le_of_abs_le {x r : ℝ} (h : |x| ≤ r) : x ^ 2 ≤ r ^ 2 :=
  sq_le_sq.mpr (h.trans (le_abs_self r))

/-- The full first pencil controls the deleted storage entries throughout the
rational box. The trace on the right is the projected trace. -/
theorem rigidity {U : Mat4} {a b W ρ : ℝ} (hU : U.IsSymm)
    (hF : (pencil U a b W (4 / 3)).PosSemidef)
    (hA : 1 ≤ (ofStorage U a b W ρ).A ∧ (ofStorage U a b W ρ).A ≤ 2)
    (hB : 1 ≤ (ofStorage U a b W ρ).B ∧ (ofStorage U a b W ρ).B ≤ 2)
    (hW : 1 ≤ W ∧ W ≤ 3)
    (hz : |(ofStorage U a b W ρ).z| ≤ 1)
    (hw : |(ofStorage U a b W ρ).w| ≤ 1)
    (hy : |(ofStorage U a b W ρ).y| ≤ 1)
    (htrace : (pencil (storage (ofStorage U a b W ρ)) a b W (4 / 3)).trace ≤ 1) :
    entrySq (forgotten U) ≤ 120 * (pencil (storage (ofStorage U a b W ρ)) a b W (4 / 3)).trace := by
  let p := ofStorage U a b W ρ
  let E := forgotten U
  let F := pencil U a b W (4 / 3)
  let τ := F.trace
  let τbar := (pencil (storage p) a b W (4 / 3)).trace
  let u := E 0 0
  let e := E 1 1
  let v := E 0 3
  let t := E 1 2
  let r := E 2 2
  let f := E 3 3
  let H := Real.sqrt (v ^ 2 + t ^ 2 + r ^ 2 + f ^ 2)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = v ^ 2 + t ^ 2 + r ^ 2 + f ^ 2 := Real.sq_sqrt (by positivity)
  have hgram : entrySq (E * lowerProjector) = H ^ 2 := by
    rw [hHsq]
    dsimp [E, v, t, r, f]
    rw [forgotten_eq U hU]
    norm_num [entrySq, lowerProjector, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three]
  have hE : entrySq E ≤ u ^ 2 + e ^ 2 + 2 * H ^ 2 := by
    rw [hHsq]
    dsimp [E, u, e, v, t, r, f]
    rw [forgotten_eq U hU]
    norm_num [entrySq, Fin.sum_univ_four, cons_val_two, cons_val_three]
    nlinarith only [sq_nonneg (U 2 2 - 6 / 5), sq_nonneg (U 3 3 - 6 / 5)]
  have hτ : 0 ≤ τ := hF.trace_nonneg
  have hτeq : τbar = τ + (15 / 4) * H ^ 2 := by
    rw [← hgram]
    exact trace_decomp hU a b W ρ
  have hτbar : τ ≤ τbar := trace_le hU
  have hτ1 : τ ≤ 1 := hτbar.trans htrace
  have h13 : |F 0 2| ≤ τ := abs_entry_le_trace hF (by decide)
  have h12 : |F 0 1| ≤ τ := abs_entry_le_trace hF (by decide)
  have hW' : 1 ≤ p.W ∧ p.W ≤ 3 := hW
  change 1 ≤ p.A ∧ p.A ≤ 2 at hA
  change 1 ≤ p.B ∧ p.B ≤ 2 at hB
  change |p.z| ≤ 1 at hz
  change |p.w| ≤ 1 at hw
  change |p.y| ≤ 1 at hy
  rw [abs_le] at hz hw hy
  have ha : |-(2 * p.A)| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hA.1, hA.2]
  have hb : |-(2 * p.B + 15 / 4 * p.y)| ≤ 31 / 4 := by
    rw [abs_le]; constructor <;> linarith only [hB.1, hB.2, hy.1, hy.2]
  have hc : |2 * p.W - 15 / 4 * p.z| ≤ 39 / 4 := by
    rw [abs_le]; constructor <;> linarith only [hW'.1, hW'.2, hz.1, hz.2]
  have hd : |-(15 / 4 * p.w)| ≤ 15 / 4 := by
    rw [abs_le]; constructor <;> linarith only [hw.1, hw.2]
  have h13c : |-(2 * p.A) * t + -(2 * p.B + 15 / 4 * p.y) * v +
      (2 * p.W - 15 / 4 * p.z) * r| ≤ 14 * H := by
    apply abs_linear_bound _ _ (by norm_num) hH
    · linarith only [sq_le_of_abs_le ha, sq_le_of_abs_le hb, sq_le_of_abs_le hc]
    · rw [hHsq]
      linarith only [sq_nonneg f]
  have h12c : |(2 * p.W - 15 / 4 * p.z) * t + -(15 / 4 * p.w) * v + (0 : ℝ) * 0| ≤ 12 * H := by
    apply abs_linear_bound _ _ (by norm_num) hH
    · linarith only [sq_le_of_abs_le hc, sq_le_of_abs_le hd]
    · rw [hHsq]
      linarith only [sq_nonneg r, sq_nonneg f]
  have hWnonneg : 0 ≤ 2 * p.W := by linarith only [hW'.1]
  have hAnonneg : 0 ≤ 2 * p.A := by linarith only [hA.1]
  obtain ⟨h12eq, h13eq⟩ := pencil_odd_entries U hU a b W ρ
  have hu : |u| ≤ τ / 2 + 7 * H := by
    have heq : 2 * p.W * u = (-(2 * p.A) * t + -(2 * p.B + 15 / 4 * p.y) * v +
        (2 * p.W - 15 / 4 * p.z) * r) - F 0 2 := by
      change F 0 2 = -2 * p.W * u + _ at h13eq
      linarith only [h13eq]
    have hmul : (2 * p.W) * |u| ≤ 14 * H + τ := by
      rw [← abs_of_nonneg hWnonneg, ← abs_mul, heq]
      exact (abs_sub _ _).trans (add_le_add h13c h13)
    nlinarith only [hmul, mul_nonneg (abs_nonneg u) (show 0 ≤ p.W - 1 by linarith only [hW'.1])]
  have he : |e| ≤ τ + 13 * H := by
    have heq : 2 * p.A * (u - e) = F 0 1 -
        ((2 * p.W - 15 / 4 * p.z) * t + -(15 / 4 * p.w) * v + (0 : ℝ) * 0) := by
      change F 0 1 = 2 * p.A * (u - e) + _ at h12eq
      linarith only [h12eq]
    have hmul : (2 * p.A) * |u - e| ≤ τ + 12 * H := by
      rw [← abs_of_nonneg hAnonneg, ← abs_mul, heq]
      exact (abs_sub _ _).trans (add_le_add h12 h12c)
    have hdiff : |u - e| ≤ τ / 2 + 6 * H := by
      nlinarith only [hmul, mul_nonneg (abs_nonneg (u - e))
        (show 0 ≤ p.A - 1 by linarith only [hA.1])]
    have htri : |e| ≤ |u| + |u - e| := by simpa only [sub_sub_cancel] using abs_sub u (u - e)
    linarith only [htri, hu, hdiff]
  have hu2 : u ^ 2 ≤ τ ^ 2 / 2 + 98 * H ^ 2 := by
    nlinarith only [sq_le_of_abs_le hu, sq_nonneg (τ / 2 - 7 * H)]
  have he2 : e ^ 2 ≤ 2 * τ ^ 2 + 338 * H ^ 2 := by
    nlinarith only [sq_le_of_abs_le he, sq_nonneg (τ - 13 * H)]
  have hsmall : τ ^ 2 ≤ τbar := by nlinarith only [hτbar, mul_nonneg hτ (sub_nonneg.mpr hτ1)]
  have hτbar0 : 0 ≤ τbar := hτ.trans hτbar
  change entrySq E ≤ 120 * τbar
  linarith only [hE, hu2, he2, hsmall, hτeq, hτ, hτbar0]

/-- A change in the second diagonal entry leaves the projection and its zero
pencil fixed, yet any nonzero change makes the full pencil infeasible. -/
theorem invisible_lift (r : RankOneKypCollisionBase.Root) {ε : ℝ} (hε : ε ≠ 0) :
    let U := storage r.point + diagonal ![0, ε, 0, 0]
    let a := r.A / r.W
    let b := r.B / r.W
    let p := ofStorage U a b r.W 1
    p = r.point ∧ forgotten U * lowerProjector = 0 ∧
      (pencil (storage p) a b r.W (4 / 3)).PosSemidef ∧
      ¬(pencil U a b r.W (4 / 3)).PosSemidef := by
  let D : Mat4 := diagonal ![0, ε, 0, 0]
  let U := storage r.point + D
  let a := r.A / r.W
  let b := r.B / r.W
  let p := ofStorage U a b r.W 1
  change p = r.point ∧ forgotten U * lowerProjector = 0 ∧
    (pencil (storage p) a b r.W (4 / 3)).PosSemidef ∧ ¬(pencil U a b r.W (4 / 3)).PosSemidef
  have hp : p = r.point := by
    have ha : r.W * a = r.A := by dsimp [a]; field_simp [r.W_pos.ne']
    have hb : r.W * b = r.B := by dsimp [b]; field_simp [r.W_pos.ne']
    norm_num [p, ofStorage, U, D, storage, RankOneKypCollisionBase.Root.point,
      Matrix.add_apply, diagonal_apply, Fin.ext_iff, cons_val_two, cons_val_three, ha, hb]
  have hE : forgotten U = D := by
    change U - storage p = D
    rw [hp, show U = storage r.point + D from rfl]
    abel
  have hgram : forgotten U * lowerProjector = 0 := by
    rw [hE]
    change diagonal ![0, ε, 0, 0] * lowerProjector = 0
    rw [lowerProjector, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonal_apply, cons_val_two, cons_val_three, Fin.ext_iff]
  have hbar : pencil (storage p) a b r.W (4 / 3) = 0 := hp ▸ r.pencil_zero
  refine ⟨hp, hgram, hbar.symm ▸ PosSemidef.zero, ?_⟩
  have hS : (storage r.point).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hU : U.IsSymm := hS.add (isSymm_diagonal _)
  have htr := trace_decomp hU a b r.W 1
  change (pencil (storage p) a b r.W (4 / 3)).trace = _ at htr
  rw [hbar, hgram] at htr
  simp [entrySq] at htr
  have hf := (pencil_odd_entries U hU a b r.W 1).1
  change pencil U a b r.W (4 / 3) 0 1 = 2 * p.A * (forgotten U 0 0 - forgotten U 1 1) + _ at hf
  rw [hE, hp] at hf
  norm_num [D, diagonal_apply, Fin.ext_iff, cons_val_two, cons_val_three] at hf
  intro hF
  have h := abs_entry_le_trace hF (i := 0) (j := 1) (by decide)
  rw [hf, ← htr] at h
  have hzero := abs_nonpos_iff.mp h
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) r.A_pos.ne') hε)) hzero

end

end Mhd.RankOneKypStorageRigidity
