import Mhd.Kyp.Hall.Locality.Poincare
import Mhd.Kyp.Hall.Locality.Poisson
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Paired real bases for the periodic Hall generator

Diagonalize the negative square of the centered difference. Rephase the
velocity basis by the normalized difference on positive frequencies and
keep the original basis on the kernel. The resulting transforms are
orthogonal on the entire ambient field, including the two parity means.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Matrix

variable {m : ℕ} [NeZero (2*m)]

structure Waves (m : ℕ) [NeZero (2*m)] where
  s : Field m
  f : Fin (2*m) → Field m
  g : Fin (2*m) → Field m
  nonneg : ∀ i, 0 ≤ s i
  magnetic : ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0
  velocity : ∀ i j, g i ⬝ᵥ g j = if i = j then 1 else 0
  forward : ∀ i, C (f i) = (-s i) • g i
  backward : ∀ i, C (g i) = s i • f i

theorem C_scale (a : ℝ) (v : Field m) : C (a • v) = a • C v := by
  ext i
  simp [C]
  ring

def centeredMap (m : ℕ) [NeZero (2*m)] : Field m →ₗ[ℝ] Field m where
  toFun := C
  map_add' u v := by ext i; simp [C]; ring
  map_smul' := C_scale

theorem waves_nonempty (m : ℕ) [NeZero (2*m)] : Nonempty (Waves m) := by
  let D := LinearMap.toMatrix' (centeredMap m)
  have act (v : Field m) : D *ᵥ v = C v := by
    rw [← Matrix.toLin'_apply]
    simp only [D, Matrix.toLin'_toMatrix']
    rfl
  have adj (v : Field m) : Dᵀ *ᵥ v = -C v := by
    funext i
    have h := C_skew v (Pi.single i 1)
    rw [← act (Pi.single i 1), dotProduct_mulVec, dotProduct_single, dotProduct_single,
      mul_one, mul_one] at h
    rw [mulVec_transpose]
    exact h
  have ha : (Dᵀ * D).IsHermitian := isHermitian_iff_isSymm.mpr (by
    rw [Matrix.IsSymm, transpose_mul, transpose_transpose])
  let f := fun i => (ha.eigenvectorBasis i).ofLp
  let s := fun i => Real.sqrt (ha.eigenvalues i)
  have orth (i j) : f i ⬝ᵥ f j = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm (f j) (f i),
      f, eq_comm (a := j) (b := i)] using ha.eigenvectorBasis.inner_eq_ite j i
  have ev (i) : -C (C (f i)) = ha.eigenvalues i • f i := by
    rw [← adj, ← act (f i), mulVec_mulVec]
    exact ha.mulVec_eigenvectorBasis i
  have en (i) : C (f i) ⬝ᵥ C (f i) = ha.eigenvalues i := by
    have e := congrArg (fun v => f i ⬝ᵥ v) (ev i)
    simpa [C_skew (f i), dotProduct_smul, orth] using e
  have sqs (i) : s i ^ 2 = ha.eigenvalues i := by
    apply Real.sq_sqrt
    rw [← en]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ker (i) (h : s i = 0) : C (f i) = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [en, ← sqs, h, zero_pow (by decide : 2 ≠ 0)]
  let g := fun i => if s i = 0 then f i else (-s i)⁻¹ • C (f i)
  have fg (i) : C (f i) = (-s i) • g i := by
    by_cases h : s i = 0
    · simp [ker i h, h]
    simp only [g, if_neg h, smul_inv_smul₀ (neg_ne_zero.mpr h)]
  have gf (i) : C (g i) = s i • f i := by
    by_cases h : s i = 0
    · simp [g,h,ker i h]
    rw [show g i = _ from if_neg h, C_scale, neg_eq_iff_eq_neg.mp (ev i), ← sqs,
      ← neg_smul, smul_smul]
    congr 1
    field_simp
  have ortho (i j) (h : s i ≠ 0) :
      g i ⬝ᵥ g j = if i = j then 1 else 0 := by
    have e := C_skew (f i) (g j)
    rw [fg,gf,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,orth] at e
    apply mul_left_cancel₀ h
    by_cases he : i = j
    · subst j; linarith
    rw [if_neg he] at e ⊢
    linarith
  refine ⟨s,f,g,fun _ => Real.sqrt_nonneg _,orth,?_,fg,gf⟩
  intro i j
  by_cases hi : s i = 0
  · by_cases hj : s j = 0
    · simp only [g, if_pos hi, if_pos hj, orth]
    rw [dotProduct_comm,ortho j i hj]
    simp only [eq_comm (a := j) (b := i)]
  exact ortho i j hi

namespace Waves

theorem magnetic_C (w : Waves m) (i) (v : Field m) :
    w.f i ⬝ᵥ C v = w.s i * (w.g i ⬝ᵥ v) := by
  rw [C_skew,w.forward,smul_dotProduct,smul_eq_mul,neg_mul,neg_neg]

theorem velocity_C (w : Waves m) (i) (v : Field m) :
    w.g i ⬝ᵥ C v = -w.s i * (w.f i ⬝ᵥ v) := by
  rw [C_skew,w.backward,smul_dotProduct,smul_eq_mul,neg_mul]

theorem eigen (w : Waves m) (i) : C (C (w.f i)) = (-(w.s i)^2) • w.f i := by
  rw [w.forward,C_scale,w.backward,smul_smul,neg_mul,sq]

theorem range (w : Waves m) (hm : 3 ≤ m) (i) (hi : w.s i ≠ 0) :
    sin (π/m) ≤ w.s i ∧ w.s i ≤ 1 := by
  have e : C (w.g i) ⬝ᵥ C (w.g i) = w.s i ^ 2 := by
    simp [w.backward, smul_dotProduct,dotProduct_smul,w.magnetic,sq]
  have eg : w.g i ⬝ᵥ w.g i = 1 := by simp [w.velocity]
  have hp := poincare hm (balanced_centered_difference (w.f i))
  rw [w.forward,C_scale,smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
    eg,e] at hp
  have hu := centered_difference_contraction (w.g i)
  rw [e,eg] at hu
  constructor
  · apply le_of_sq_le_sq _ (w.nonneg i)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hi)
    simp only [smul_eq_mul] at hp
    linarith only [hp]
  · nlinarith only [hu]

end Waves
end
end Mhd.Kyp.Hall.Model.Cycle
