import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.Blocks

/-! The closed-band scalar filter, same-input action errors, and finite spectral extraction. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior

noncomputable section

/-- The smaller of the two endpoint values of the squared filter factor. -/
def filterConstant (r : ℕ) (β γ : ℝ) : ℝ :=
  min (β ^ 2 * (1 - β) ^ (2 * r)) (γ ^ 2 * (1 - γ) ^ (2 * r))

theorem filterConstant_pos (r : ℕ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ < 1) :
    0 < filterConstant r β γ :=
  lt_min (mul_pos (pow_pos hβ _) (pow_pos (sub_pos.mpr (hβγ.trans_lt hγ)) _))
    (mul_pos (pow_pos (hβ.trans_le hβγ) _) (pow_pos (sub_pos.mpr hγ) _))

/-- Log concavity puts the minimum of the squared factor at an endpoint for every
nonnegative number of contractions. Both endpoints are in the certificate window. -/
theorem filterConstant_le (r : ℕ) {β γ x : ℝ} (hβ : 0 < β) (hγ : γ < 1)
    (hx : x ∈ Set.Icc β γ) : filterConstant r β γ ≤ x ^ 2 * (1 - x) ^ (2 * r) := by
  let f (t : ℝ) := t ^ 2 * (1 - t) ^ (2 * r)
  have hpos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < f t :=
    mul_pos (pow_pos ht.1 _) (pow_pos (sub_pos.mpr ht.2) _)
  have hβ' : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ, (hx.1.trans hx.2).trans_lt hγ⟩
  have hγ' : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.trans_le (hx.1.trans hx.2), hγ⟩
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.trans_le hx.1, hx.2.trans_lt hγ⟩
  have hlog (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      Real.log (f t) = 2 * Real.log t + ((2 * r : ℕ) : ℝ) * Real.log (1 - t) := by
    rw [show f t = t ^ 2 * (1 - t) ^ (2 * r) from rfl,
      Real.log_mul (pow_ne_zero _ ht.1.ne') (pow_ne_zero _ (sub_pos.mpr ht.2).ne'),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  let reflect : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ
  have hlogConcave := strictConcaveOn_log_Ioi.concaveOn
  have hlogx : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) Real.log :=
    hlogConcave.subset (fun _ ht => ht.1) (convex_Ioo (0 : ℝ) 1)
  have hlog1x : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t => Real.log (1 - t)) :=
    (hlogConcave.comp_affineMap reflect).subset
      (fun _ ht => sub_pos.mpr ht.2) (convex_Ioo (0 : ℝ) 1)
  have hconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1)
      (fun t => 2 * Real.log t + ((2 * r : ℕ) : ℝ) * Real.log (1 - t)) :=
    (hlogx.smul (by norm_num : (0 : ℝ) ≤ 2)).add (hlog1x.smul (Nat.cast_nonneg _))
  change min (f β) (f γ) ≤ f x
  have hc : 0 < min (f β) (f γ) := lt_min (hpos hβ') (hpos hγ')
  apply (Real.log_le_log_iff hc (hpos hx')).mp
  calc
    Real.log (min (f β) (f γ)) ≤ min (Real.log (f β)) (Real.log (f γ)) :=
      le_min ((Real.log_le_log_iff hc (hpos hβ')).mpr (min_le_left _ _))
        ((Real.log_le_log_iff hc (hpos hγ')).mpr (min_le_right _ _))
    _ ≤ Real.log (f x) := by
      simpa only [hlog β hβ', hlog γ hγ', hlog x hx'] using
        hconc.min_le_of_mem_Icc hβ' hγ' hx

/-- The exterior polynomial evaluated in its factored form. -/
def filterPolynomial (r : ℕ) (β γ x : ℝ) : ℝ :=
  x * (1 - x) ^ (2 * r + 1) / filterConstant r β γ

@[simp]
theorem filterPolynomial_zero (r : ℕ) (β γ : ℝ) : filterPolynomial r β γ 0 = 0 := by
  simp [filterPolynomial]

@[simp]
theorem filterPolynomial_one (r : ℕ) (β γ : ℝ) : filterPolynomial r β γ 1 = 0 := by
  simp [filterPolynomial, pow_succ]

theorem filterPolynomial_nonneg (r : ℕ) {β γ x : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ)
    (hγ : γ < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ filterPolynomial r β γ x :=
  div_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (filterConstant_pos r hβ hβγ hγ).le

/-- The filter charges at least the exterior inverse weight everywhere on the closed band. -/
theorem exterior_weight_le_filterPolynomial (r : ℕ) {β γ x : ℝ} (hβ : 0 < β)
    (hγ : γ < 1) (hx : x ∈ Set.Icc β γ) :
    (1 - x) / x ≤ filterPolynomial r β γ x := by
  have hx₀ : 0 < x := hβ.trans_le hx.1
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.mpr (hx.2.trans hγ.le)
  apply (le_div_iff₀ (filterConstant_pos r hβ (hx.1.trans hx.2) hγ)).mpr
  calc
    (1 - x) / x * filterConstant r β γ ≤ (1 - x) / x * (x ^ 2 * (1 - x) ^ (2 * r)) :=
      mul_le_mul_of_nonneg_left (filterConstant_le r hβ hγ hx) (div_nonneg hx₁ hx₀.le)
    _ = x * (1 - x) ^ (2 * r + 1) := by
      rw [pow_succ]
      field_simp
      ring

theorem filterConstant_seven :
    filterConstant 7 (1 / 20) (2299 / 10000) = 799006685782884121 / 655360000000000000000 := by
  norm_num [filterConstant, min_def]

theorem sqrt_filterConstant_seven :
    Real.sqrt (filterConstant 7 (1 / 20) (2299 / 10000)) = 893871739 / 25600000000 := by
  rw [filterConstant_seven, show (799006685782884121 / 655360000000000000000 : ℝ) =
    (893871739 / 25600000000) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

section Actions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem action_defect (A : E →L[ℝ] F) {v w : E} {a : F} {ε : ℝ}
    (h : ‖a - A v‖ ≤ ε) : ‖a - A w‖ ≤ ε + ‖A‖ * ‖v - w‖ := by
  rw [show a - A w = (a - A v) + A (v - w) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add h (A.le_opNorm _))

/-- A stored path of `r` contractions compares each successor to the true operator
applied to that step's stored predecessor. -/
theorem contraction_chain_defect (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1)
    (r : ℕ) (load : E) (recorded : Fin (r + 1) → E) (ε₀ : ℝ) (ε : Fin r → ℝ)
    (h₀ : ‖recorded 0 - load‖ ≤ ε₀)
    (hstep : ∀ j : Fin r, ‖recorded j.succ - C (recorded j.castSucc)‖ ≤ ε j) :
    ‖recorded (Fin.last r) - (C ^ r) load‖ ≤ ε₀ + ∑ j, ε j := by
  induction r with
  | zero => simpa using h₀
  | succ r ih =>
    have hprefix := ih (recorded ∘ Fin.castSucc) (ε ∘ Fin.castSucc)
      (by simpa [Function.comp_def] using h₀)
      (fun j => by simpa only [Function.comp_apply, Fin.castSucc_succ] using hstep j.castSucc)
    have hlast := action_defect C (w := (C ^ r) load) (hstep (Fin.last r))
    have hscale :
        ‖C‖ * ‖recorded (Fin.last r).castSucc - (C ^ r) load‖ ≤
          ‖recorded (Fin.last r).castSucc - (C ^ r) load‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC
        (norm_nonneg (recorded (Fin.last r).castSucc - (C ^ r) load))
    rw [pow_succ', mul_apply_eq_comp, Fin.sum_univ_castSucc, ← add_assoc]
    exact (hlast.trans (add_le_add (le_refl _) (hscale.trans hprefix))).trans_eq (add_comm _ _)

/-- In the exterior route all contraction defects are attenuated by the final half-norm
map, while its own local defect is added in full. -/
theorem exterior_filter_defect (C : E →L[ℝ] E) (A : E →L[ℝ] F)
    (hC : ‖C‖ ≤ 1) (hA : ‖A‖ ≤ 1 / 2)
    (r : ℕ) (load : E) (recorded : Fin (r + 1) → E) (output : F)
    (ε₀ : ℝ) (ε : Fin r → ℝ) (εA : ℝ)
    (h₀ : ‖recorded 0 - load‖ ≤ ε₀)
    (hstep : ∀ j : Fin r, ‖recorded j.succ - C (recorded j.castSucc)‖ ≤ ε j)
    (hfinal : ‖output - A (recorded (Fin.last r))‖ ≤ εA) :
    ‖output - A ((C ^ r) load)‖ ≤ (ε₀ + ∑ j, ε j) / 2 + εA := by
  have hchain := contraction_chain_defect C hC r load recorded ε₀ ε h₀ hstep
  have hscale := (mul_le_mul_of_nonneg_right hA (norm_nonneg
    (recorded (Fin.last r) - (C ^ r) load))).trans
      (mul_le_mul_of_nonneg_left hchain (by norm_num))
  have houtput := (action_defect A hfinal).trans (add_le_add (le_refl εA) hscale)
  linarith only [houtput]

/-- In the finite quotient route the half-norm map acts first, so only the initial
load defect is attenuated. -/
theorem quotient_filter_defect (S : F →L[ℝ] F) (A : E →L[ℝ] F)
    (hS : ‖S‖ ≤ 1) (hA : ‖A‖ ≤ 1 / 2)
    (r : ℕ) (load candidate : E) (recorded : Fin (r + 1) → F)
    (ε₀ εA : ℝ) (ε : Fin r → ℝ) (h₀ : ‖candidate - load‖ ≤ ε₀)
    (hfirst : ‖recorded 0 - A candidate‖ ≤ εA)
    (hstep : ∀ j : Fin r, ‖recorded j.succ - S (recorded j.castSucc)‖ ≤ ε j) :
    ‖recorded (Fin.last r) - (S ^ r) (A load)‖ ≤ ε₀ / 2 + εA + ∑ j, ε j := by
  have hscale := (mul_le_mul_of_nonneg_right hA (norm_nonneg (candidate - load))).trans
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have hinitial := (action_defect A hfirst).trans (add_le_add (le_refl εA) hscale)
  exact contraction_chain_defect S hS r (A load) recorded _ ε
    (by linarith only [hinitial]) hstep

/-- The intertwining equation identifies the true outputs of the two evaluation routes. -/
theorem filter_actions_eq (C : E →L[ℝ] E) (S : F →L[ℝ] F) (A : E →L[ℝ] F)
    (h : ∀ x, A (C x) = S (A x)) (r : ℕ) (load : E) :
    A ((C ^ r) load) = (S ^ r) (A load) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

end Actions

section ProjectionFilter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- The exterior and quotient evaluations have the same true output. -/
theorem Fstar_filter_eq_quotient (r : ℕ) (e : Vᗮ) :
    Fstar V W ((C V W ^ r) e) = ((1 - T V W) ^ r) (Fstar V W e) :=
  filter_actions_eq _ _ _ (fun x => by
    rw [sub_apply, one_apply_eq_self, ← Fstar_D V W x, D_apply, map_sub, sub_sub_cancel]) r e

/-- The exterior polynomial factors through repeated contractions and one off-diagonal action. -/
theorem exterior_filter_factor (r : ℕ) (e : Vᗮ) :
    ‖Fstar V W ((C V W ^ r) e)‖ ^ 2 =
      inner ℝ ((D V W * C V W ^ (2 * r + 1)) e) e := by
  let X := C V W
  let Y := D V W
  have hCD : X = 1 - Y := by
    change X = 1 - (1 - X)
    rw [sub_sub_cancel]
  have hblock (x : Vᗮ) : F V W (Fstar V W x) = (Y * X) x := by
    rw [F_Fstar, mul_apply_eq_comp, hCD, sub_apply, one_apply_eq_self, map_sub]
  have hsym : (X ^ r).toLinearMap.IsSymmetric := by
    rw [ContinuousLinearMap.coe_pow]
    exact (C_isSymmetric V W).pow r
  have hcomm : Commute X Y := by
    change Commute X (1 - X)
    exact (Commute.one_right X).sub_right (Commute.refl X)
  have hprod : X ^ r * ((Y * X) * X ^ r) = Y * X ^ (2 * r + 1) := by
    calc
      _ = (X ^ r * Y) * (X * X ^ r) := by simp only [mul_assoc]
      _ = Y * (X ^ r * (X * X ^ r)) := by rw [(hcomm.pow_left r).eq, mul_assoc]
      _ = _ := by
        rw [← pow_succ', ← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
  calc
    ‖Fstar V W ((X ^ r) e)‖ ^ 2 =
        inner ℝ (F V W (Fstar V W ((X ^ r) e))) ((X ^ r) e) := by
      rw [inner_F_Fstar, real_inner_self_eq_norm_sq]
    _ = inner ℝ ((Y * X) ((X ^ r) e)) ((X ^ r) e) := by rw [hblock]
    _ = inner ℝ ((X ^ r * ((Y * X) * X ^ r)) e) e := by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
        (hsym ((Y * X) ((X ^ r) e)) e).symm
    _ = _ := by rw [hprod]

end ProjectionFilter

section Spectral

open Module

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The full eigenspaces at both endpoints and at all eigenvalues between them. -/
abbrev closedBand (T : U →L[ℝ] U) (β γ : ℝ) : Submodule ℝ U :=
  eigenBand T (Set.Icc β γ)

private theorem norm_sq_eq_sum_repr_sq {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ U) (x : U) : ‖x‖ ^ 2 = ∑ i, (basis.repr x i) ^ 2 := by
  rw [← basis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]

variable [FiniteDimensional ℝ U]

private theorem closedBand_repr (T : U →L[ℝ] U) (hT : T.toLinearMap.IsSymmetric)
    (β γ : ℝ) (v : U) (i : Fin (finrank ℝ U)) :
    let basis := hT.eigenvectorBasis (n := finrank ℝ U) rfl
    basis.repr ((closedBand T β γ).starProjection v) i =
      if hT.eigenvalues rfl i ∈ Set.Icc β γ then basis.repr v i else 0 := by
  classical
  let B := closedBand T β γ
  let basis := hT.eigenvectorBasis (n := finrank ℝ U) rfl
  let eig := hT.eigenvalues rfl i
  have heig := (hT.hasEigenvector_eigenvectorBasis rfl i).1
  change basis.repr (B.starProjection v) i =
    if eig ∈ Set.Icc β γ then basis.repr v i else 0
  rw [basis.repr_apply_apply, ← B.inner_starProjection_left_eq_right]
  by_cases hi : eig ∈ Set.Icc β γ
  · have hmem : basis i ∈ B :=
      (le_iSup (fun μ : Set.Icc β γ => End.eigenspace T.toLinearMap (μ : ℝ)) ⟨eig, hi⟩) heig
    rw [if_pos hi, B.starProjection_eq_self_iff.mpr hmem, basis.repr_apply_apply]
  · have horth : basis i ∈ Bᗮ := by
      change basis i ∈ (closedBand T β γ)ᗮ
      rw [closedBand, eigenBand, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
      have hne : (μ : ℝ) ≠ eig := fun h => hi (h ▸ μ.property)
      exact hT.orthogonalFamily_eigenspaces hne ⟨w, hw⟩ ⟨basis i, heig⟩
    have hzero : B.starProjection (basis i) = 0 := by
      change basis i ∈ B.starProjection.ker
      rw [Submodule.ker_starProjection]
      exact horth
    rw [if_neg hi, hzero, inner_zero_left]

/-- On the closed band the compression form has the lower endpoint as a coercivity bound. -/
theorem closedBand_coercive (T : U →L[ℝ] U) (hT : T.toLinearMap.IsSymmetric)
    {β γ : ℝ} {v : U} (hv : v ∈ closedBand T β γ) : β * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
  let basis := hT.eigenvectorBasis (n := finrank ℝ U) rfl
  let eig := hT.eigenvalues (n := finrank ℝ U) rfl
  have hform : inner ℝ (T v) v = ∑ i, eig i * (basis.repr v i) ^ 2 := by
    rw [← basis.repr.inner_map_map]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show basis.repr (T v) i = eig i * basis.repr v i from
      hT.eigenvectorBasis_apply_self_apply rfl v i]
    ring
  rw [hform, norm_sq_eq_sum_repr_sq basis v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : eig i ∈ Set.Icc β γ
  · exact mul_le_mul_of_nonneg_right hi.1 (sq_nonneg _)
  · have hcoord := closedBand_repr T hT β γ v i
    change basis.repr ((closedBand T β γ).starProjection v) i =
      if eig i ∈ Set.Icc β γ then basis.repr v i else 0 at hcoord
    rw [(closedBand T β γ).starProjection_eq_self_iff.mpr hv, if_neg hi] at hcoord
    simp [hcoord]

/-- Inverting only the selected band is possible whenever its lower endpoint is positive. -/
theorem exists_closedBand_correction (T : U →L[ℝ] U) (hT : T.toLinearMap.IsSymmetric)
    {β γ : ℝ} (hβ : 0 < β) (u : U) :
    ∃ correction ∈ closedBand T β γ, T correction = (closedBand T β γ).starProjection u := by
  let B := closedBand T β γ
  let basis := hT.eigenvectorBasis (n := finrank ℝ U) rfl
  let eig := hT.eigenvalues (n := finrank ℝ U) rfl
  let a : EuclideanSpace ℝ (Fin (finrank ℝ U)) := WithLp.toLp 2
    fun i => if eig i ∈ Set.Icc β γ then basis.repr u i / eig i else 0
  let correction := basis.repr.symm a
  have hcoord (i : Fin (finrank ℝ U)) : basis.repr correction i =
      if eig i ∈ Set.Icc β γ then basis.repr u i / eig i else 0 := by
    simp [correction, a]
  refine ⟨correction, B.starProjection_eq_self_iff.mp ?_, ?_⟩
  · apply basis.repr.injective
    ext i
    change basis.repr (B.starProjection correction) i = basis.repr correction i
    rw [closedBand_repr, hcoord]
    by_cases hi : eig i ∈ Set.Icc β γ <;> simp [hi, eig]
  · apply basis.repr.injective
    ext i
    change basis.repr (T correction) i = basis.repr (B.starProjection u) i
    rw [show basis.repr (T correction) i = eig i * basis.repr correction i from
      hT.eigenvectorBasis_apply_self_apply rfl correction i, hcoord, closedBand_repr]
    by_cases hi : eig i ∈ Set.Icc β γ
    · have hne : eig i ≠ 0 := (hβ.trans_le hi.1).ne'
      rw [if_pos hi, if_pos hi, ← mul_div_assoc, mul_div_cancel_left₀ _ hne]
    · rw [if_neg hi, if_neg hi, mul_zero]

/-- A projected operator equation controls the amplitude in the full closed band.
The filter acts on the supplied load throughout the full space. -/
theorem norm_closedBandProjection_le_filter_of_eq
    (T : U →L[ℝ] U) (hT : T.toLinearMap.IsSymmetric)
    (r : ℕ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ < 1)
    (v z : U)
    (heq : (closedBand T β γ).starProjection (T v) = (closedBand T β γ).starProjection z) :
    ‖(closedBand T β γ).starProjection v‖ ≤ ‖((1 - T) ^ r) z‖ /
      Real.sqrt (filterConstant r β γ) := by
  let B := closedBand T β γ
  let basis := hT.eigenvectorBasis (n := finrank ℝ U) rfl
  let eig := hT.eigenvalues (n := finrank ℝ U) rfl
  have hdiag (x : U) (i : Fin (finrank ℝ U)) :
      basis.repr (T x) i = eig i * basis.repr x i :=
    hT.eigenvectorBasis_apply_self_apply rfl x i
  have hpow (n : ℕ) (i : Fin (finrank ℝ U)) :
      basis.repr (((1 - T) ^ n) z) i = (1 - eig i) ^ n * basis.repr z i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simp only [sub_apply, one_apply_eq_self,
        map_sub, PiLp.sub_apply, hdiag, ih, pow_succ']
      ring
  have hsq : filterConstant r β γ * ‖B.starProjection v‖ ^ 2 ≤ ‖((1 - T) ^ r) z‖ ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq basis (B.starProjection v),
      norm_sq_eq_sum_repr_sq basis (((1 - T) ^ r) z), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hpow, closedBand_repr T hT β γ v i]
    by_cases hi : eig i ∈ Set.Icc β γ
    · have hcoord := congrArg (fun x => basis.repr x i) heq
      change basis.repr (B.starProjection (T v)) i = basis.repr (B.starProjection z) i at hcoord
      rw [closedBand_repr T hT β γ (T v) i, closedBand_repr T hT β γ z i,
        if_pos hi, if_pos hi, hdiag] at hcoord
      rw [if_pos hi, ← hcoord]
      calc
        _ ≤ (eig i ^ 2 * (1 - eig i) ^ (2 * r)) * (basis.repr v i) ^ 2 :=
          mul_le_mul_of_nonneg_right (filterConstant_le r hβ hγ hi) (sq_nonneg _)
        _ = _ := by
          rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm r 2]
          ring
    · rw [if_neg hi]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        sq_nonneg ((1 - eig i) ^ r * basis.repr z i)
  have hc := filterConstant_pos r hβ hβγ hγ
  have hscale : (‖B.starProjection v‖ * Real.sqrt (filterConstant r β γ)) ^ 2 ≤
      ‖((1 - T) ^ r) z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm]
    exact hsq
  exact (le_div_iff₀ (Real.sqrt_pos.2 hc)).mpr (le_of_sq_le_sq hscale (norm_nonneg _))

/-- The load equation gives a physical-band upper bound with a separate allowance
for the inverse correction on the band. -/
theorem norm_closedBandProjection_le_filter
    (T : U →L[ℝ] U) (hT : T.toLinearMap.IsSymmetric)
    (r : ℕ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ < 1)
    (b z u correction : U) {δ : ℝ} (hload : T b = -(z + u))
    (hcorrection : T correction = (closedBand T β γ).starProjection u)
    (hδ : ‖correction‖ ≤ δ) :
    ‖(closedBand T β γ).starProjection b‖ ≤ ‖((1 - T) ^ r) z‖ /
      Real.sqrt (filterConstant r β γ) + δ := by
  let B := closedBand T β γ
  have hproj : B.starProjection (B.starProjection u) = B.starProjection u :=
    B.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem u)
  have hsum : B.starProjection (T (b + correction)) = B.starProjection (-z) := by
    rw [map_add, hload, hcorrection, map_add, map_neg, map_add, hproj, map_neg]
    abel
  have hf := norm_closedBandProjection_le_filter_of_eq T hT r hβ hβγ hγ _ _ hsum
  rw [map_neg, norm_neg] at hf
  calc
    ‖B.starProjection b‖ = ‖B.starProjection (b + correction) - B.starProjection correction‖ := by
      rw [map_add, add_sub_cancel_right]
    _ ≤ ‖B.starProjection (b + correction)‖ + ‖B.starProjection correction‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hf ((B.norm_starProjection_apply_le correction).trans hδ)

end Spectral

theorem seven_exterior_budget :
    (((1 / 10000 : ℝ) + ∑ _ : Fin 7, (1 / 10000 : ℝ)) / 2 + 1 / 10000) = 1 / 2000 := by
  norm_num [Fin.sum_univ_succ]

theorem seven_quotient_budget :
    ((1 / 10000 : ℝ) / 2 + 1 / 10000 + ∑ _ : Fin 7, (1 / 10000 : ℝ)) = 17 / 20000 := by
  norm_num [Fin.sum_univ_succ]

/-- The proposed exterior-route acceptance target bounds the true filtered norm. -/
theorem order320_exterior_accepted {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : E →L[ℝ] E) (A : E →L[ℝ] F)
    (hC : ‖C‖ ≤ 1) (hA : ‖A‖ ≤ 1 / 2)
    (load : E) (recorded : Fin 8 → E) (output : F)
    (h₀ : ‖recorded 0 - load‖ ≤ 1 / 10000)
    (hstep : ∀ j : Fin 7, ‖recorded j.succ - C (recorded j.castSucc)‖ ≤ 1 / 10000)
    (hfinal : ‖output - A (recorded (Fin.last 7))‖ ≤ 1 / 10000)
    (haccept : ‖output‖ ≤ 599 / 2000) :
    ‖A ((C ^ 7) load)‖ ≤ 3 / 10 := by
  have hdefect := exterior_filter_defect C A hC hA 7 load recorded output
    (1 / 10000) (fun _ => 1 / 10000) (1 / 10000) h₀ hstep hfinal
  rw [seven_exterior_budget] at hdefect
  have hnorm := norm_sub_norm_le (A ((C ^ 7) load)) output
  rw [norm_sub_rev] at hnorm
  linarith only [hnorm, hdefect, haccept]

theorem order320_acceptance_value :
    ((3 / 10 : ℝ) / Real.sqrt (filterConstant 7 (1 / 20) (2299 / 10000)) + 1 / 4) ^ 2 =
      999436886329942884121 / 12784106972526145936 := by
  rw [sqrt_filterConstant_seven]
  norm_num

/-- A true filtered norm at most three tenths and the quarter-unit correction
give the strict proposed order-320 cap. -/
theorem order320_acceptance_cap {amplitude filteredNorm : ℝ} (hamp : 0 ≤ amplitude)
    (hfilter : filteredNorm ≤ 3 / 10)
    (hband : amplitude ≤ filteredNorm / Real.sqrt (filterConstant 7 (1 / 20) (2299 / 10000)) +
      1 / 4) : amplitude ^ 2 < 78178076 / 1000000 := by
  have hsqrt : 0 < Real.sqrt (filterConstant 7 (1 / 20) (2299 / 10000)) := by
    rw [sqrt_filterConstant_seven]
    norm_num
  have hbound := hband.trans
    (add_le_add (div_le_div_of_nonneg_right hfilter hsqrt.le) (le_refl (1 / 4 : ℝ)))
  calc
    amplitude ^ 2 ≤ _ := (sq_le_sq₀ hamp (hamp.trans hbound)).mpr hbound
    _ = _ := order320_acceptance_value
    _ < _ := by norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior
