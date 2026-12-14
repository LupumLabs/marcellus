import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regional heat at an inductive restart

For an unforced finite current system `ε L i' + R i = 0`, write `L A = R`.
A regional resistance `Q` has Lyapunov equation `Aᵀ S + S A = Q`. Its
quadratic stock is `ε xᵀ S x`, while its instantaneous power is `xᵀ Q x`.
The magnetic stock matrix is `L / 2`. Every matrix and state below is real.

For positive definite `L, R`, the regional equation is bijective and its solution
is positive semidefinite when `Q` is. The backward Euler balance identifies its
physical and numerical contributions. Positive modes yield classical relaxing
solutions and identify their limiting integrated heat. Two explicit systems test
the information retained by scalar restart records.
-/

namespace Mhd.InductiveRestart

open Matrix
open scoped Kronecker

noncomputable section

variable {n : Type*} [Fintype n]

/-- Quadratic value on the specified current coordinates. -/
def form (M : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

/-- Magnetic energy per unit inductive scale. -/
def magnetic (L : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • L

/-- The regional loss matrix supplied by a quadratic stock. -/
def lyapunov (A S : Matrix n n ℝ) : Matrix n n ℝ := Aᵀ * S + S * A

private theorem symm_pair {S : Matrix n n ℝ} (hS : S.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  simpa only [hS.eq] using dotProduct_transpose_mulVec S x y

private theorem polar {S : Matrix n n ℝ} (hS : S.IsSymm) (x y : n → ℝ) :
    form S (x + y) = form S x + form S y + 2 * (x ⬝ᵥ (S *ᵥ y)) := by
  simp only [form, mulVec_add, add_dotProduct, dotProduct_add]
  rw [symm_pair hS y x]
  ring

private theorem form_smul_state (S : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    form S (c • x) = c ^ 2 * form S x := by
  simp only [form, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Scaling the initial current by `1 / √ε` retains a finite quadratic stock
independent of the inductive scale. -/
theorem scaled_stock {ε : ℝ} (hε : 0 < ε) (S : Matrix n n ℝ) (x : n → ℝ) :
    ε * form S ((Real.sqrt ε)⁻¹ • x) = form S x := by
  rw [form_smul_state, inv_pow, Real.sq_sqrt hε.le, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

private theorem form_smul_matrix (S : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    form (c • S) x = c * form S x := by
  simp only [form, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem lyapunov_form (A : Matrix n n ℝ) {S : Matrix n n ℝ}
    (hS : S.IsSymm) (y : n → ℝ) :
    form (lyapunov A S) y = 2 * (y ⬝ᵥ (S *ᵥ (A *ᵥ y))) := by
  simp only [form, lyapunov, add_mulVec, ← mulVec_mulVec, dotProduct_add]
  rw [dotProduct_mulVec y Aᵀ, vecMul_transpose, symm_pair hS (A *ᵥ y) y]
  ring

private theorem lyapunov_smul (A S : Matrix n n ℝ) (c : ℝ) :
    lyapunov A (c • S) = c • lyapunov A S := by
  simp only [lyapunov, mul_smul_comm, smul_mul_assoc, smul_add]

private theorem adjoint_mass {L R A : Matrix n n ℝ} (hL : L.IsSymm) (hR : R.IsSymm)
    (hA : L * A = R) : Aᵀ * L = R := by
  simpa only [transpose_mul, hL.eq, hR.eq] using congrArg Matrix.transpose hA

/-- The total regional loss equation is solved by the magnetic stock matrix. -/
theorem lyapunov_magnetic {L R A : Matrix n n ℝ} (hL : L.IsSymm) (hR : R.IsSymm)
    (hA : L * A = R) : lyapunov A (magnetic L) = R := by
  rw [magnetic, lyapunov_smul, lyapunov, adjoint_mass hL hR hA, hA]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

section PositiveSystem

variable [DecidableEq n] {L R A : Matrix n n ℝ}

/-- Checking `L A = R` identifies the normalized generator uniquely. -/
theorem generator_eq (hL : L.PosDef) (hA : L * A = R) : A = L⁻¹ * R := by
  rw [← hA, ← Matrix.mul_assoc, nonsing_inv_mul L (L.isUnit_iff_isUnit_det.mp hL.isUnit),
    one_mul]

/-- For positive inductance and resistance, every regional source has a unique stock
matrix. With `S = L B L`, the operator on `vec B` is `L ⊗ R + R ⊗ L`. -/
theorem lyapunov_bijective (hL : L.PosDef) (hR : R.PosDef) (hA : L * A = R) :
    Function.Bijective (lyapunov A) := by
  have sL := isHermitian_iff_isSymm.mp hL.isHermitian
  have sR := isHermitian_iff_isSymm.mp hR.isHermitian
  let K := L ⊗ₖ R + R ⊗ₖ L
  have hK : K.PosDef := (hL.kronecker hR).add (hR.kronecker hL)
  have transform (B : Matrix n n ℝ) :
      K *ᵥ B.vec = (lyapunov A (L * B * L)).vec := by
    have e : lyapunov A (L * B * L) = R * B * L + L * B * R := by
      unfold lyapunov
      rw [← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, adjoint_mass sL sR hA,
        Matrix.mul_assoc (L * B), hA]
    rw [e]
    simp only [K, add_mulVec, kronecker_mulVec_vec, sL.eq, sR.eq, vec_add]
  have mass : Function.Bijective (fun B : Matrix n n ℝ => L * B * L) :=
    (IsUnit.isUnit_iff_mulRight_bijective.mp hL.isUnit).comp
      (IsUnit.isUnit_iff_mulLeft_bijective.mp hL.isUnit)
  constructor
  · intro S T eq
    obtain ⟨B, rfl⟩ := mass.surjective S
    obtain ⟨C, rfl⟩ := mass.surjective T
    have v := (mulVec_injective_iff_isUnit.mpr hK.isUnit)
      ((transform B).trans ((congrArg Matrix.vec eq).trans (transform C).symm))
    rw [vec_inj.mp v]
  · intro Q
    obtain ⟨v, hv⟩ := (mulVec_surjective_iff_isUnit.mpr hK.isUnit) Q.vec
    obtain ⟨B, rfl⟩ := Matrix.vec_bijective.surjective v
    exact ⟨L * B * L, vec_inj.mp ((transform B).symm.trans hv)⟩

/-- Symmetric regional sources have symmetric stocks. -/
theorem stock_isSymm (hL : L.PosDef) (hR : R.PosDef) (hA : L * A = R)
    {S Q : Matrix n n ℝ} (hQ : Q.IsSymm) (sol : lyapunov A S = Q) : S.IsSymm := by
  apply (lyapunov_bijective hL hR hA).injective
  calc
    lyapunov A Sᵀ = (lyapunov A S)ᵀ := by
      simp only [lyapunov, transpose_add, transpose_mul, transpose_transpose, add_comm]
    _ = lyapunov A S := by rw [sol, hQ.eq]

private theorem stock_posSemidef_unit_mass {B T : Matrix n n ℝ} (hB : B.PosDef)
    (hT : T.IsSymm) (source : (lyapunov B T).PosSemidef) : T.PosSemidef := by
  let herm := isHermitian_iff_isSymm.mpr hT
  apply herm.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : n → ℝ := herm.eigenvectorBasis i
  have nv : v ≠ 0 := by
    intro hv
    apply herm.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun hv j
  have ev : T *ᵥ v = herm.eigenvalues i • v := herm.mulVec_eigenvectorBasis i
  have pos : 0 < v ⬝ᵥ (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos nv
  have nn : 0 ≤ form (lyapunov B T) v := by
    simpa only [form, star_trivial] using source.dotProduct_mulVec_nonneg v
  rw [lyapunov_form B hT, symm_pair hT v (B *ᵥ v), ev, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (B *ᵥ v) v] at nn
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right nn zero_lt_two) pos

open scoped MatrixOrder in
private theorem mass_coordinates (hL : L.PosDef) (hR : R.PosDef) :
    ∃ F : Matrix n n ℝ, IsUnit F ∧ L⁻¹ = Fᵀ * F ∧ (F * R * Fᵀ).PosDef := by
  obtain ⟨F, unit, factor⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hL.inv.isStrictlyPositive
  refine ⟨F, unit, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using factor
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (IsUnit.posDef_star_right_conjugate_iff unit).mpr hR

/-- A positive semidefinite regional resistance always induces a positive semidefinite
stock. In mass coordinates, testing a stock eigenvector makes its eigenvalue multiply
a strictly positive resistance work. -/
theorem stock_posSemidef (hL : L.PosDef) (hR : R.PosDef) (hA : L * A = R)
    {S Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (sol : lyapunov A S = Q) : S.PosSemidef := by
  obtain ⟨F, unit, hF, pos⟩ := mass_coordinates hL hR
  have sR := isHermitian_iff_isSymm.mp hR.isHermitian
  have sS := stock_isSymm hL hR hA (isHermitian_iff_isSymm.mp hQ.isHermitian) sol
  have sym : (F * S * Fᵀ).IsSymm := by
    simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, sS.eq, Matrix.mul_assoc]
  have eq : lyapunov (F * R * Fᵀ) (F * S * Fᵀ) = F * Q * Fᵀ := by
    rw [← sol, generator_eq hL hA, hF]
    simp only [lyapunov, transpose_mul, transpose_transpose, sR.eq, Matrix.mul_assoc, mul_add,
      add_mul]
  apply (IsUnit.posSemidef_star_right_conjugate_iff unit).mp
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  apply stock_posSemidef_unit_mass pos sym
  rw [eq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.mul_mul_conjTranspose_same F

/-- A regional material has fixed proportion `c` of total resistance exactly when
its stock matrix has that proportion of magnetic energy. -/
theorem stock_proportion_iff (hL : L.PosDef) (hR : R.PosDef) (hA : L * A = R)
    {S Q : Matrix n n ℝ} (sol : lyapunov A S = Q) (c : ℝ) :
    S = c • magnetic L ↔ Q = c • R := by
  have total := lyapunov_magnetic (isHermitian_iff_isSymm.mp hL.isHermitian)
    (isHermitian_iff_isSymm.mp hR.isHermitian) hA
  have prop : lyapunov A (c • magnetic L) = c • R := by rw [lyapunov_smul, total]
  exact ⟨fun h => sol.symm.trans ((congrArg (lyapunov A) h).trans prop),
    fun h => (lyapunov_bijective hL hR hA).injective (sol.trans (h.trans prop.symm))⟩

/-- A resistance partition induces a partition of the entire magnetic stock. -/
theorem sum_stocks {ι : Type*} [Fintype ι] (hL : L.PosDef) (hR : R.PosDef)
    (hA : L * A = R) (S Q : ι → Matrix n n ℝ) (sol : ∀ r, lyapunov A (S r) = Q r)
    (partition : ∑ r, Q r = R) : ∑ r, S r = magnetic L := by
  apply (lyapunov_bijective hL hR hA).injective
  rw [lyapunov_magnetic (isHermitian_iff_isSymm.mp hL.isHermitian)
    (isHermitian_iff_isSymm.mp hR.isHermitian) hA, ← partition]
  simp only [lyapunov, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← sol, lyapunov]

end PositiveSystem

/-- A quotient-free unforced backward Euler equation for the normalized current. -/
def BackwardEuler (ε h : ℝ) (A : Matrix n n ℝ) (x y : n → ℝ) : Prop :=
  ε • (x - y) = h • (A *ᵥ y)

/-- The normalized step checks exactly the original finite inductance equation. -/
theorem backwardEuler_iff_mass_equation [DecidableEq n] {ε h : ℝ} {L R A : Matrix n n ℝ}
    (hL : L.PosDef) (hA : L * A = R) (x y : n → ℝ) :
    BackwardEuler ε h A x y ↔ ε • (L *ᵥ (x - y)) = h • (R *ᵥ y) := by
  rw [← hA, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_smul]
  exact ⟨congrArg (L *ᵥ ·), fun eq => (mulVec_injective_iff_isUnit.mpr hL.isUnit) eq⟩

/-- The regional stock consumed by one step is endpoint Joule heat plus a separately
weighted backward Euler numerical loss. For positive semidefinite forms,
nonnegative inductive scale and step size give nonnegative terms. -/
theorem backwardEuler_balance {ε h : ℝ} {A S Q : Matrix n n ℝ} {x y : n → ℝ}
    (hS : S.IsSymm) (sol : lyapunov A S = Q) (step : BackwardEuler ε h A x y) :
    ε * (form S x - form S y) = h * form Q y + ε * form S (x - y) := by
  have pol := polar hS y (x - y)
  rw [add_sub_cancel] at pol
  have cross := congrArg (fun v => y ⬝ᵥ (S *ᵥ v)) step
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul] at cross
  rw [← sol, lyapunov_form A hS, pol]
  linarith only [cross]

/-- Telescoping all regional steps leaves exactly the terminal stock. -/
theorem backwardEuler_trajectory {ε : ℝ} {A S Q : Matrix n n ℝ} (hS : S.IsSymm)
    (sol : lyapunov A S = Q) (x : ℕ → n → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (steps : ∀ j < k, BackwardEuler ε (h j) A (x j) (x (j + 1))) :
    ε * form S (x 0) = ε * form S (x k) +
      ∑ j ∈ Finset.range k, (h j * form Q (x (j + 1)) + ε * form S (x j - x (j + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have head := ih fun j hj => steps j (Nat.lt_succ_of_lt hj)
    have last := backwardEuler_balance hS sol (steps k (Nat.lt_succ_self k))
    rw [Finset.sum_range_succ]
    linarith only [head, last]

section ContinuousPath

open Filter MeasureTheory Set
open scoped Topology

private theorem form_continuous (S : Matrix n n ℝ) : Continuous (form S) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private theorem mulVec_hasDerivAt (P : Matrix n n ℝ) {u : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ}
    (du : HasDerivAt u v t) : HasDerivAt (fun s => P *ᵥ u s) (P *ᵥ v) t :=
  hasDerivAt_pi.mpr fun i => HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp du j).const_mul (P i j)

private theorem form_hasDerivAt (S : Matrix n n ℝ) {u : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ}
    (du : HasDerivAt u v t) : HasDerivAt (fun s => form S (u s))
      (v ⬝ᵥ (S *ᵥ u t) + u t ⬝ᵥ (S *ᵥ v)) t := by
  have coord := hasDerivAt_pi.mp du
  have act := hasDerivAt_pi.mp (mulVec_hasDerivAt S du)
  simpa only [form, dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using!
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (coord i).mul (act i))

private theorem negative_stock_hasDerivAt {ε : ℝ} (hε : ε ≠ 0) {A S Q : Matrix n n ℝ}
    (hS : S.IsSymm) (sol : lyapunov A S = Q) {u : ℝ → n → ℝ} {t : ℝ}
    (du : HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t) :
    HasDerivAt (fun s => -ε * form S (u s)) (form Q (u t)) t := by
  have d := (form_hasDerivAt S du).const_mul (-ε)
  rw [← sol, lyapunov_form A hS]
  convert! d using 1
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, symm_pair hS (A *ᵥ u t)]
  field_simp
  ring

/-- On any supplied classical unforced current path, the stock decrease is exactly
the continuous-time integrated material heat on the interval. -/
theorem continuous_balance {ε : ℝ} (hε : ε ≠ 0) {A S Q : Matrix n n ℝ}
    (hS : S.IsSymm) (sol : lyapunov A S = Q) {u : ℝ → n → ℝ}
    (dynamics : ∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t) (a b : ℝ) :
    (∫ t in a..b, form Q (u t)) = ε * (form S (u a) - form S (u b)) := by
  have cont : Continuous u := continuous_iff_continuousAt.mpr fun t => (dynamics t).continuousAt
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => negative_stock_hasDerivAt hε hS sol (dynamics t))
    (((form_continuous Q).comp cont).intervalIntegrable a b)
  rw [integral]
  ring

/-- For a supplied path that decays to zero, the limit of its accumulated regional
heat from the restart time is exactly its regional stock. -/
theorem continuous_tail_heat {ε : ℝ} (hε : ε ≠ 0) {A S Q : Matrix n n ℝ}
    (hS : S.IsSymm) (sol : lyapunov A S = Q) {u : ℝ → n → ℝ}
    (dynamics : ∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t)
    (decay : Tendsto u atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun b => ∫ t in a..b, form Q (u t)) atTop (𝓝 (ε * form S (u a))) := by
  have tail : Tendsto (fun b => form S (u b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, form, mulVec_zero, dotProduct_zero] using
      ((form_continuous S).continuousAt (x := 0)).tendsto.comp decay
  simp_rw [continuous_balance hε hS sol dynamics]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := ε)).mul ((tendsto_const_nhds (x := form S (u a))).sub tail)

private theorem positive_modes [DecidableEq n] {L R A : Matrix n n ℝ} (hL : L.PosDef)
    (hR : R.PosDef) (hA : L * A = R) :
    ∃ (P : Matrix n n ℝ) (d : n → ℝ), IsUnit P ∧ (∀ i, 0 < d i) ∧
      A * P = P * diagonal d := by
  obtain ⟨F, unit, hF, hB⟩ := mass_coordinates hL hR
  let B := F * R * Fᵀ
  change B.PosDef at hB
  let U := hB.isHermitian.eigenvectorUnitary
  let d := hB.isHermitian.eigenvalues
  have sd : B = (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hB.isHermitian.spectral_theorem
  have modes : B * (U : Matrix n n ℝ) = U * diagonal d := by
    calc
      _ = (↑U * diagonal d * star (U : Matrix n n ℝ)) * ↑U := congrArg (· * ↑U) sd
      _ = U * diagonal d := by rw [Matrix.mul_assoc _ (star (U : Matrix n n ℝ)),
        Unitary.coe_star_mul_self, mul_one]
  refine ⟨Fᵀ * U, d, ((isUnit_transpose F).mpr unit).mul Unitary.isUnit_coe, hB.eigenvalues_pos, ?_⟩
  calc
    A * (Fᵀ * ↑U) = Fᵀ * (B * ↑U) := by rw [generator_eq hL hA, hF]; simp only [B, Matrix.mul_assoc]
    _ = (Fᵀ * U) * diagonal d := by rw [modes, Matrix.mul_assoc]

/-- Every initial current has a decaying classical solution for positive finite
inductance, resistance and inductive scale. The construction uses the positive
eigenmodes of the mass-normalized resistance. -/
theorem exists_decaying_relaxation [DecidableEq n] {L R A : Matrix n n ℝ} (hL : L.PosDef)
    (hR : R.PosDef) (hA : L * A = R) {ε : ℝ} (hε : 0 < ε) (x : n → ℝ) :
    ∃ u : ℝ → n → ℝ, u 0 = x ∧ (∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t) ∧
      Tendsto u atTop (𝓝 0) := by
  obtain ⟨P, d, hp, hd, modes⟩ := positive_modes hL hR hA
  obtain ⟨z, hz⟩ := (mulVec_surjective_iff_isUnit.mpr hp) x
  let w (t : ℝ) (i : n) := z i * Real.exp (-(d i / ε) * t)
  have w0 : w 0 = z := by ext i; simp [w]
  have dw (t : ℝ) : HasDerivAt w ((-ε⁻¹) • (diagonal d *ᵥ w t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    convert! (((hasDerivAt_id t).const_mul (-(d i / ε))).exp.const_mul (z i)) using 1
    simp only [w, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, id_eq, mul_one, div_eq_mul_inv]
    ring
  have decay : Tendsto w atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr (div_pos (hd i) hε))).mpr
        (tendsto_id (x := (atTop : Filter ℝ))))
    simpa only [Function.comp_def, w, id_eq, mul_zero, Pi.zero_apply] using
      (tendsto_const_nhds (x := z i)).mul e
  refine ⟨fun t => P *ᵥ w t, (congrArg (P *ᵥ ·) w0).trans hz, fun t => ?_, ?_⟩
  · simpa only [mulVec_smul, mulVec_mulVec, modes] using mulVec_hasDerivAt P (dw t)
  · have c : Continuous (fun v : n → ℝ => P *ᵥ v) := continuous_const.matrix_mulVec continuous_id
    simpa only [Function.comp_def, mulVec_zero] using (c.continuousAt (x := 0)).tendsto.comp decay

/-- Positive mass and dissipation give forward uniqueness by applying the energy
balance to the difference of two solutions with the same initial current. -/
theorem relaxation_unique_forward {L R A : Matrix n n ℝ} (hL : L.PosDef) (hR : R.PosDef)
    (hA : L * A = R) {ε : ℝ} (hε : 0 < ε) {u v : ℝ → n → ℝ}
    (du : ∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t)
    (dv : ∀ t, HasDerivAt v ((-ε⁻¹) • (A *ᵥ v t)) t) (init : u 0 = v 0) :
    EqOn u v (Ici 0) := by
  let w := fun t => u t - v t
  have dw (t : ℝ) : HasDerivAt w ((-ε⁻¹) • (A *ᵥ w t)) t := by
    dsimp only [w]
    rw [mulVec_sub, smul_sub]
    exact (du t).sub (dv t)
  have pos : (magnetic L).PosDef := hL.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have total := lyapunov_magnetic (isHermitian_iff_isSymm.mp hL.isHermitian)
    (isHermitian_iff_isSymm.mp hR.isHermitian) hA
  intro t ht
  have cons := continuous_balance hε.ne' (isHermitian_iff_isSymm.mp pos.isHermitian) total dw 0 t
  have power : 0 ≤ ∫ s in (0 : ℝ)..t, form R (w s) := by
    apply intervalIntegral.integral_nonneg_of_forall ht
    intro s
    simpa only [form, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (w s)
  have w0 : w 0 = 0 := by simp [w, init]
  rw [w0, show form (magnetic L) 0 = 0 by simp [form], zero_sub, mul_neg] at cons
  by_contra ne
  have nw : w t ≠ 0 := sub_ne_zero.mpr ne
  have strict : 0 < form (magnetic L) (w t) := by
    simpa only [form, star_trivial] using pos.dotProduct_mulVec_pos nw
  exact (not_lt_of_ge power) (cons.trans_lt (neg_lt_zero.mpr (mul_pos hε strict)))

/-- Positive modes and forward uniqueness identify the eventual regional heat
on every classical trajectory of the finite positive system. -/
theorem restart_heat_limit [DecidableEq n] {L R A S Q : Matrix n n ℝ} (hL : L.PosDef)
    (hR : R.PosDef) (hA : L * A = R) (hQ : Q.IsSymm) (sol : lyapunov A S = Q)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ → n → ℝ}
    (du : ∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t) (a : ℝ) :
    Tendsto (fun b => ∫ t in a..b, form Q (u t)) atTop (𝓝 (ε * form S (u a))) := by
  obtain ⟨v, init, dv, decay⟩ := exists_decaying_relaxation hL hR hA hε (u 0)
  have equal := relaxation_unique_forward hL hR hA hε dv du init
  have eq : v =ᶠ[atTop] u := (eventually_ge_atTop (0 : ℝ)).mono fun _t ht => equal ht
  exact continuous_tail_heat hε.ne' (stock_isSymm hL hR hA hQ sol) sol du (decay.congr' eq) a

end ContinuousPath

/-- Equality of the one retained scalar forces equality of a proposed regional output. -/
def TotalDetermines (G S : Matrix n n ℝ) : Prop :=
  ∀ x y : n → ℝ, form G x = form G y → form S x = form S y

private theorem symm_eq_of_form_eq {S T : Matrix n n ℝ} (hS : S.IsSymm)
    (hT : T.IsSymm) (eq : ∀ x, form S x = form T x) : S = T := by
  classical
  have bilinear (x y : n → ℝ) : x ⬝ᵥ (S *ᵥ y) = x ⬝ᵥ (T *ᵥ y) := by
    linarith only [polar hS x y, polar hT x y, eq (x + y), eq x, eq y]
  ext i j
  simpa only [mulVec_single_one, single_one_dotProduct, Matrix.col, transpose_apply] using
    bilinear (Pi.single i 1) (Pi.single j 1)

/-- Uniform identification by total energy is equivalent to proportionality of the
symmetric output form. Scaling and polarization include the zero-dimensional case. -/
theorem totalDetermines_iff {G S : Matrix n n ℝ} (hG : G.PosDef) (hS : S.IsSymm) :
    TotalDetermines G S ↔ ∃ c : ℝ, S = c • G := by
  constructor
  · intro det
    suffices diag : ∃ c : ℝ, ∀ x, form S x = c * form G x by
      obtain ⟨c, hc⟩ := diag
      exact ⟨c, symm_eq_of_form_eq hS ((isHermitian_iff_isSymm.mp hG.isHermitian).smul c)
        (fun x => (hc x).trans (form_smul_matrix G c x).symm)⟩
    by_cases nonzero : ∃ u : n → ℝ, u ≠ 0
    · obtain ⟨u, hu⟩ := nonzero
      have gu : 0 < form G u := by simpa only [form, star_trivial] using hG.dotProduct_mulVec_pos hu
      refine ⟨form S u / form G u, fun x => ?_⟩
      have gx : 0 ≤ form G x := by
        simpa only [form, star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg x
      let t := Real.sqrt (form G x / form G u)
      have t2 : t ^ 2 = form G x / form G u := Real.sq_sqrt (div_nonneg gx gu.le)
      have shell : form G x = form G (t • u) := by
        rw [form_smul_state, t2, div_mul_cancel₀ _ gu.ne']
      rw [det x (t • u) shell, form_smul_state, t2]
      ring
    · refine ⟨0, fun x => ?_⟩
      have hx : x = 0 := by by_contra hn; exact nonzero ⟨x, hn⟩
      simp [hx, form]
  · rintro ⟨c, rfl⟩ x y eq
    rw [form_smul_matrix, form_smul_matrix, eq]

/-- For a whole family of symmetric regional resistances, total magnetic energy
determines all restart stocks exactly when each resistance is a scalar share of
the total resistance. The inductance and resistance may be noncommuting. -/
theorem totalDetermines_regions_iff {ι : Type*} [DecidableEq n] {L R A : Matrix n n ℝ}
    (hL : L.PosDef) (hR : R.PosDef) (hA : L * A = R) (S Q : ι → Matrix n n ℝ)
    (hQ : ∀ r, (Q r).IsSymm) (sol : ∀ r, lyapunov A (S r) = Q r) :
    (∀ r, TotalDetermines (magnetic L) (S r)) ↔ ∃ c : ι → ℝ, ∀ r, Q r = c r • R := by
  have pos : (magnetic L).PosDef := hL.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have eqv (r : ι) : TotalDetermines (magnetic L) (S r) ↔ ∃ c : ℝ, Q r = c • R := by
    rw [totalDetermines_iff pos (stock_isSymm hL hR hA (hQ r) (sol r))]
    exact exists_congr (stock_proportion_iff hL hR hA (sol r))
  constructor
  · intro det
    exact Classical.axiomOfChoice fun r => (eqv r).mp (det r)
  · rintro ⟨c, hc⟩ r
    exact (eqv r).mpr ⟨c r, hc r⟩

namespace CoupledPair

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

def L : Mat := !![2, 1; 1, 2]
def A : Mat := !![2 / 3, -(1 / 3); -(1 / 3), 2 / 3]
def Q₁ : Mat := diagonal ![1, 0]
def Q₂ : Mat := diagonal ![0, 1]
def S₁ : Mat := !![7 / 8, 1 / 4; 1 / 4, 1 / 8]
def S₂ : Mat := magnetic L - S₁

/-- Physical and regional matrix certificates for a commuting pair `L, R = I`. -/
theorem coefficients :
    L.PosDef ∧ (1 : Mat).PosDef ∧ Commute L 1 ∧ L * A = 1 ∧
    Q₁.PosSemidef ∧ Q₂.PosSemidef ∧ Q₁ + Q₂ = 1 ∧
    lyapunov A S₁ = Q₁ ∧ lyapunov A S₂ = Q₂ ∧ S₁ + S₂ = magnetic L := by
  have pos : L.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl))
    intro x hx
    have hp := (PosDef.one : (1 : Mat).PosDef).dotProduct_mulVec_pos hx
    simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two] at hp
    simp [L, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith only [hp, sq_nonneg (x 0 + x 1)]
  refine ⟨pos, PosDef.one, Commute.one_right _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, A, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
  · apply posSemidef_diagonal_iff.mpr
    intro i; fin_cases i <;> norm_num
  · apply posSemidef_diagonal_iff.mpr
    intro i; fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q₁, Q₂, diagonal_apply, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lyapunov, A, S₁, Q₁, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lyapunov, A, S₂, S₁, Q₂, magnetic, L, Matrix.mul_apply, diagonal_apply,
        Fin.sum_univ_two]
  · rw [S₂, add_sub_cancel]

/-- Both unit-coordinate states have unit magnetic energy at `ε = 1`. The instantaneous
fractions are one and zero, while the first regional stocks are `7/8` and `1/8`. -/
theorem unit_energy_split :
    let u : Vec := ![1, 0]
    let v : Vec := ![0, 1]
    form (magnetic L) u = 1 ∧ form (magnetic L) v = 1 ∧
    form (1 : Mat) u = 1 ∧ form (1 : Mat) v = 1 ∧ form Q₁ u = 1 ∧ form Q₁ v = 0 ∧
    form S₁ u = 7 / 8 ∧ form S₁ v = 1 / 8 ∧ form S₂ u = 1 / 8 ∧ form S₂ v = 7 / 8 := by
  norm_num [form, magnetic, L, Q₁, S₁, S₂, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_two]

open Filter MeasureTheory
open scoped Topology

/-- At every positive inductive scale there are actual relaxing currents with
unit initial magnetic energy and different limiting regional heat. Multiplication
of the initial powers by `ε` makes the instantaneous fractions directly visible. -/
theorem scaled_relaxations {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ → Vec,
      (∀ t, HasDerivAt u ((-ε⁻¹) • (A *ᵥ u t)) t) ∧
      (∀ t, HasDerivAt v ((-ε⁻¹) • (A *ᵥ v t)) t) ∧
      ε * form (magnetic L) (u 0) = 1 ∧ ε * form (magnetic L) (v 0) = 1 ∧
      ε * form (1 : Mat) (u 0) = 1 ∧ ε * form (1 : Mat) (v 0) = 1 ∧
      ε * form Q₁ (u 0) = 1 ∧ ε * form Q₁ (v 0) = 0 ∧
      Tendsto (fun b => ∫ t in (0 : ℝ)..b, form Q₁ (u t)) atTop (𝓝 (7 / 8)) ∧
      Tendsto (fun b => ∫ t in (0 : ℝ)..b, form Q₁ (v t)) atTop (𝓝 (1 / 8)) := by
  obtain ⟨hL, hR, _, hA, hQ, _, _, sol, _, _⟩ := coefficients
  obtain ⟨u, u0, du, _⟩ := exists_decaying_relaxation hL hR hA hε ((Real.sqrt ε)⁻¹ • ![1, 0])
  obtain ⟨v, v0, dv, _⟩ := exists_decaying_relaxation hL hR hA hε ((Real.sqrt ε)⁻¹ • ![0, 1])
  have limU := restart_heat_limit hL hR hA (isHermitian_iff_isSymm.mp hQ.isHermitian) sol hε du 0
  have limV := restart_heat_limit hL hR hA (isHermitian_iff_isSymm.mp hQ.isHermitian) sol hε dv 0
  obtain ⟨eu, ev, ru, rv, qu, qv, su, sv, _, _⟩ := unit_energy_split
  rw [u0, scaled_stock hε, su] at limU
  rw [v0, scaled_stock hε, sv] at limV
  refine ⟨u, v, du, dv, ?_⟩
  simp only [u0, v0, scaled_stock hε]
  exact ⟨eu, ev, ru, rv, qu, qv, limU, limV⟩

end CoupledPair

namespace ThreeCurrents

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ

def L : Mat := diagonal ![1, 1, 3]
def A : Mat := diagonal ![1, 1, 1 / 3]

/-- The two materials have signs `1` and `-1`. Their regional powers sum to `xᵀ x`. -/
def Q (s : ℝ) : Mat := !![1 / 2, s / 4, s / 4; s / 4, 1 / 2, 0; s / 4, 0, 1 / 2]

def S (s : ℝ) : Mat := !![1 / 4, s / 8, 3 * s / 16; s / 8, 1 / 4, 0; 3 * s / 16, 0, 3 / 4]

theorem stock_equation (s : ℝ) : lyapunov A (S s) = Q s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lyapunov, A, S, Q, Matrix.mul_apply, vecMul_diagonal, diagonal_apply, Fin.sum_univ_three,
      cons_val_two] <;> ring

/-- The global inductance and resistance are positive definite. Both regional materials
are positive semidefinite and sum to that same resistance. -/
theorem coefficients :
    L.PosDef ∧ (1 : Mat).PosDef ∧ L * A = 1 ∧
    (Q 1).PosSemidef ∧ (Q (-1)).PosSemidef ∧ Q 1 + Q (-1) = 1 := by
  have positive (s : ℝ) (sign : s = 1 ∨ s = -1) : (Q s).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl))
    intro x
    rcases sign with rfl | rfl
    · simp [Q, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]
      nlinarith only [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1),
        sq_nonneg (x 2)]
    · simp [Q, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]
      nlinarith only [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1),
        sq_nonneg (x 2)]
  refine ⟨?_, PosDef.one, ?_, positive 1 (Or.inl rfl), positive (-1) (Or.inr rfl), ?_⟩
  · apply posDef_diagonal_iff.mpr
    intro i; fin_cases i <;> norm_num [cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, A, diagonal_apply, one_apply, cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, one_apply, cons_val_two]

def start (s : ℝ) : Vec := ![s, 1, -1]
def finish (s : ℝ) : Vec := ![s / 2, 1 / 2, -(3 / 4)]

theorem backwardEuler_step (s : ℝ) : BackwardEuler 1 1 A (start s) (finish s) := by
  ext i
  fin_cases i <;> norm_num [start, finish, A, mulVec_diagonal, cons_val_two]
  ring

/-- Initial magnetic energy, both initial regional powers, terminal magnetic energy,
total endpoint Joule heat and total backward Euler numerical loss, with `ε = h = 1`. -/
def readings (x y : Vec) : Fin 6 → ℝ :=
  ![form (magnetic L) x, form (Q 1) x, form (Q (-1)) x, form (magnetic L) y,
    form (1 : Mat) y, form (magnetic L) (x - y)]

/-- Even these six scalar readings coincide on the two completed backward Euler steps. -/
theorem equal_readings (s : ℝ) (hs : s ^ 2 = 1) :
    readings (start s) (finish s) = ![5 / 2, 3 / 2, 3 / 2, 35 / 32, 17 / 16, 11 / 32] := by
  ext i
  fin_cases i <;>
    norm_num [readings, form, magnetic, L, Q, start, finish, mulVec, dotProduct,
      Fin.sum_univ_three, diagonal_apply, one_apply, cons_val_two, cons_val] <;> nlinarith only [hs]

/-- The first region differs in its initial stock, remaining stock, resolved endpoint
heat and numerical loss despite the common readout. -/
theorem regional_balances :
    let account (s : ℝ) : Fin 4 → ℝ :=
      ![form (S 1) (start s), form (S 1) (finish s), form (Q 1) (finish s),
        form (S 1) (start s - finish s)]
    account 1 = ![9 / 8, 15 / 32, 15 / 32, 3 / 16] ∧
    account (-1) = ![11 / 8, 5 / 8, 19 / 32, 5 / 32] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [form, S, Q, start, finish, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two, cons_val]

/-- No function of the six readouts recovers the first regional stock on every valid
unit backward Euler step for this fixed physical system. -/
theorem no_readings_decoder :
    ¬ ∃ f : (Fin 6 → ℝ) → ℝ, ∀ x y, BackwardEuler 1 1 A x y →
      f (readings x y) = form (S 1) x := by
  rintro ⟨f, recovers⟩
  have p := recovers _ _ (backwardEuler_step 1)
  have m := recovers _ _ (backwardEuler_step (-1))
  rw [equal_readings 1 (by norm_num)] at p
  rw [equal_readings (-1) (by norm_num)] at m
  have pr := congrFun regional_balances.1 (0 : Fin 4)
  have mr := congrFun regional_balances.2 (0 : Fin 4)
  change form (S 1) (start 1) = 9 / 8 at pr
  change form (S 1) (start (-1)) = 11 / 8 at mr
  linarith only [p, m, pr, mr]

end ThreeCurrents

/-! Axiom checks for the main structural, continuous, discrete and counterexample results. -/

/-- info: 'Mhd.InductiveRestart.lyapunov_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lyapunov_bijective

/-- info: 'Mhd.InductiveRestart.stock_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stock_posSemidef

/-- info: 'Mhd.InductiveRestart.sum_stocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_stocks

/-- info: 'Mhd.InductiveRestart.backwardEuler_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms backwardEuler_trajectory

/-- info: 'Mhd.InductiveRestart.totalDetermines_regions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalDetermines_regions_iff

/-- info: 'Mhd.InductiveRestart.exists_decaying_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_decaying_relaxation

/-- info: 'Mhd.InductiveRestart.restart_heat_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restart_heat_limit

/-- info: 'Mhd.InductiveRestart.CoupledPair.scaled_relaxations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CoupledPair.scaled_relaxations

/-- info: 'Mhd.InductiveRestart.ThreeCurrents.regional_balances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThreeCurrents.regional_balances

/-- info: 'Mhd.InductiveRestart.ThreeCurrents.no_readings_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThreeCurrents.no_readings_decoder

end
end Mhd.InductiveRestart
