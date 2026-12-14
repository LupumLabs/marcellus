import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Even-sector certificate implications. The analytic trace and operator identifications, the
rectangle coefficient enclosures, and the bottom of the full complementary block are external
inputs. The first-twenty obstruction concerns a sufficient scalar test. A directional Schur
certificate instead checks a correction into the entire complement and its full solve defect. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EvenSectorCertificate

noncomputable section

/-- The denominator must be positive, as it is for a nonconstant trace class. -/
theorem trace_floor_iff {inside outside : ℝ} (h : 0 < inside + outside) :
    (23 / 100 : ℝ) ≤ outside / (inside + outside) ↔
      inside ≤ (77 / 23 : ℝ) * outside := by
  rw [le_div_iff₀ h]
  constructor <;> intro hu <;> linarith

/-- A sufficient comparison from an interior upper bound and an exterior lower bound. -/
theorem trace_floor_of_energy_bounds {inside outside insideUpper outsideLower : ℝ}
    (hpos : 0 < inside + outside) (hi : inside ≤ insideUpper) (he : outsideLower ≤ outside)
    (hcomp : insideUpper ≤ (77 / 23 : ℝ) * outsideLower) :
    (23 / 100 : ℝ) ≤ outside / (inside + outside) :=
  (trace_floor_iff hpos).2 <|
    hi.trans (hcomp.trans (mul_le_mul_of_nonneg_left he (by norm_num)))

/-- A strict quotient trial uses an interior lower bound and an exterior upper bound. -/
theorem trace_trial_of_energy_bounds {inside outside insideLower outsideUpper : ℝ}
    (hpos : 0 < inside + outside) (hi : insideLower ≤ inside) (he : outside ≤ outsideUpper)
    (htrial : (77 / 23 : ℝ) * outsideUpper < insideLower) :
    outside / (inside + outside) < (23 / 100 : ℝ) := by
  apply lt_of_not_ge
  intro h
  exact htrial.not_ge <| hi.trans <|
    ((trace_floor_iff hpos).1 h).trans (mul_le_mul_of_nonneg_left he (by norm_num))

/-- Unit normalization takes the lower edge of the real Grunsky realization. -/
theorem unit_floor_iff (b : ℝ) :
    (23 / 100 : ℝ) ≤ (1 + b) / 2 ↔ -(27 / 50 : ℝ) ≤ b := by
  constructor <;> intro h <;> linarith

/-- With the negative-log single layer the half-unit threshold is an upper ceiling. -/
theorem half_unit_floor_iff (k : ℝ) :
    (23 / 100 : ℝ) ≤ 1 / 2 - k ↔ k ≤ (27 / 100 : ℝ) := by
  constructor <;> intro h <;> linarith

/-- This conversion also applies to unnormalized quadratic forms with a physical mass. -/
theorem unit_shift_eq_twice_half_shift {b k : ℝ} (mass : ℝ) (h : b = -2 * k) :
    b + (27 / 50 : ℝ) * mass = 2 * ((27 / 100 : ℝ) * mass - k) := by
  rw [h]
  ring

/-- The three thresholds agree whenever the complete-space Rayleigh identities have been
established. The identities are hypotheses so a finite-coordinate calculation cannot supply them. -/
theorem normalized_thresholds {inside outside b k : ℝ}
    (hpos : 0 < inside + outside) (hunit : outside / (inside + outside) = (1 + b) / 2)
    (hhalf : b = -2 * k) :
    (inside ≤ (77 / 23 : ℝ) * outside ↔ -(27 / 50 : ℝ) ≤ b) ∧
    (-(27 / 50 : ℝ) ≤ b ↔ k ≤ (27 / 100 : ℝ)) := by
  constructor
  · rw [← trace_floor_iff hpos, hunit, unit_floor_iff]
  · rw [hhalf]
    constructor <;> intro h <;> linarith

/-- Positive tail floor and the scalar Schur comparison in division-free form.
`couplingSq` denotes the squared operator norm of the entire mixed block. -/
def ScalarSchurAccepts (a couplingSq d : ℝ) : Prop :=
  0 < d ∧ couplingSq ≤ a * d

theorem scalarSchur_half_units (a couplingSq d : ℝ) :
    ScalarSchurAccepts a couplingSq d ↔ ScalarSchurAccepts (a / 2) (couplingSq / 4) (d / 2) := by
  unfold ScalarSchurAccepts
  constructor <;> rintro ⟨hpos, hbound⟩ <;> constructor
  · linarith
  · nlinarith
  · linarith
  · nlinarith

/-- The first-twenty scalar penalty has this deficit when its exact tail floor is positive.
The first two bounds come from the coefficient replay and the third from the essential edge. -/
theorem first_twenty_scalar_gap {a couplingSq d : ℝ}
    (ha : a < 132 / 1000) (hc : 63 / 10000 < couplingSq) (hd : d ≤ 1 / 25) (hdpos : 0 < d) :
    (63 / 400 : ℝ) < couplingSq / d ∧
      (51 / 2000 : ℝ) < couplingSq / d - a := by
  have hp : (63 / 400 : ℝ) < couplingSq / d := (lt_div_iff₀ hdpos).2 <| calc
    (63 / 400 : ℝ) * d ≤ (63 / 400 : ℝ) * (1 / 25) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = 63 / 10000 := by norm_num
    _ < couplingSq := hc
  exact ⟨hp, by linarith⟩

/-- Rejection concerns only the scalar sufficient test, including when the tail floor is
nonpositive. It gives no sign conclusion about the shifted operator. -/
theorem first_twenty_scalar_rejected {a couplingSq d : ℝ}
    (ha : a < 132 / 1000) (hc : 63 / 10000 < couplingSq) (hd : d ≤ 1 / 25) :
    ¬ ScalarSchurAccepts a couplingSq d := by
  rintro ⟨hdpos, hpass⟩
  have hpen := (div_le_iff₀ hdpos).2 hpass
  linarith [(first_twenty_scalar_gap ha hc hd hdpos).2]

/-- A lower estimate for either diagonal block and an upper estimate for the load cannot
rescue this scalar test. -/
theorem first_twenty_looser_estimates_rejected {a couplingSq d aLower loadUpper dLower : ℝ}
    (ha : a < 132 / 1000) (hc : 63 / 10000 < couplingSq) (hd : d ≤ 1 / 25)
    (hA : aLower ≤ a) (hC : couplingSq ≤ loadUpper) (hD : dLower ≤ d) :
    ¬ ScalarSchurAccepts aLower loadUpper dLower :=
  first_twenty_scalar_rejected (hA.trans_lt ha) (hc.trans_le hC) (hD.trans hd)

/-- The normalized Rayleigh value of the resolved trial at coordinates 1 and 3.
`c` is the first Laurent coefficient. The Faber recurrence gives
`C₃₃ = 3 A₅ + 3 c A₃ + c³` from `A₂ = A₄ = 0`. -/
def resolvedWitnessValue (c : ℝ) : ℝ :=
  let a3 := (c ^ 2 - 1) / 6
  let a5 := (c ^ 3 - c) / 10
  let c33 := 3 * a5 + 3 * c * a3 + c ^ 3
  27 / 50 + (c + 2 * a3 + c33 / 3) / (4 / 3)

/-- The geometry bracket is an input. Bounds on the quadratic and cubic terms already give
the strict resolved upper estimate, independent of computing a finite eigenvalue. -/
theorem resolvedWitnessValue_lt {c : ℝ}
    (hlo : -(307043643999 : ℝ) / 10 ^ 12 ≤ c)
    (hhi : c ≤ -(307043643998 : ℝ) / 10 ^ 12) :
    resolvedWitnessValue c < 132 / 1000 := by
  have h1 : (307 / 1000 : ℝ) ≤ -c := by linarith
  have h2 : -c ≤ (308 / 1000 : ℝ) := by linarith
  have hs : c ^ 2 ≤ (308 / 1000 : ℝ) ^ 2 := by
    simpa only [neg_sq] using pow_le_pow_left₀ (show 0 ≤ -c by linarith) h2 2
  have hc : (307 / 1000 : ℝ) ^ 3 ≤ (-c) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [show (-c) ^ 3 = -(c ^ 3) by ring] at hc
  unfold resolvedWitnessValue
  linarith

section HilbertBlocks

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- An energy isometry onto the full model space transports the shifted quadratic forms.
The intertwining identity supplies both the sign and the factor of two. -/
theorem unit_shift_nonneg_iff_half_shift (U : X ≃ₗᵢ[ℝ] Y) (B : Y →L[ℝ] Y) (K : X →L[ℝ] X)
    (hU : ∀ x, B (U x) = (-2 : ℝ) • U (K x)) :
    (∀ y, 0 ≤ inner ℝ (B y) y + (27 / 50 : ℝ) * ‖y‖ ^ 2) ↔
      ∀ x, 0 ≤ (27 / 100 : ℝ) * ‖x‖ ^ 2 - inner ℝ (K x) x := by
  have hform (x : X) : inner ℝ (B (U x)) (U x) + (27 / 50 : ℝ) * ‖U x‖ ^ 2 =
      2 * ((27 / 100 : ℝ) * ‖x‖ ^ 2 - inner ℝ (K x) x) := by
    rw [U.norm_map]
    apply unit_shift_eq_twice_half_shift
    rw [hU, real_inner_smul_left, U.inner_map_map]
  constructor
  · intro h x
    have hx := h (U x)
    rw [hform] at hx
    linarith
  · intro h y
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [hform]
    linarith [h x]

/-- Bessel's inequality gives the safe direction for a sample of an actual mixed-block image. -/
theorem sampled_coupling_sq_le {ι : Type*} [Fintype ι] {e : ι → Y}
    (he : Orthonormal ℝ e) (C : X →L[ℝ] Y) (x : X) (hx : ‖x‖ = 1) :
    ∑ j, inner ℝ (e j) (C x) ^ 2 ≤ ‖C‖ ^ 2 := by
  have hnorm := C.le_opNorm x
  rw [hx, mul_one] at hnorm
  calc
    _ ≤ ‖C x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        he.sum_inner_products_le (s := Finset.univ) (C x)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Combine the resolved trial and the part of the nineteenth column in rows 21 through 40.
The identification of the actual matrix entries, the outward lower bound on their sample sum,
and the essential-spectrum bound on the complement remain hypotheses. -/
theorem first_twenty_from_sampled_coefficients {a d c : ℝ}
    (hlo : -(307043643999 : ℝ) / 10 ^ 12 ≤ c)
    (hhi : c ≤ -(307043643998 : ℝ) / 10 ^ 12)
    (ha : a ≤ resolvedWitnessValue c) (hd : d ≤ 1 / 25)
    (C : X →L[ℝ] Y) (x : X) (hx : ‖x‖ = 1) {rows : Fin 20 → Y}
    (hrows : Orthonormal ℝ rows) (coefficient : Fin 20 → ℝ)
    (hentry : ∀ j, inner ℝ (rows j) (C x) ^ 2 =
      ((j.val + 21 : ℝ) / 19) * coefficient j ^ 2)
    (hpartial : (63 / 10000 : ℝ) <
      ∑ j, ((j.val + 21 : ℝ) / 19) * coefficient j ^ 2) :
    ¬ ScalarSchurAccepts a (‖C‖ ^ 2) d := by
  have hbound := sampled_coupling_sq_le hrows C x hx
  simp_rw [hentry] at hbound
  exact first_twenty_scalar_rejected (ha.trans_lt (resolvedWitnessValue_lt hlo hhi))
    (hpartial.trans_le hbound) hd

/-- Block quadratic form in the stated Hilbert metric. The reverse coupling is the adjoint. -/
def blockForm (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (C : X →L[ℝ] Y) (x : X) (y : Y) : ℝ :=
  inner ℝ (A x) x + 2 * inner ℝ (C x) y + inner ℝ (D y) y

/-- Resolved quadratic form after a candidate complementary solve (z). -/
def correctedResolvedEnergy (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (C : X →L[ℝ] Y)
    (x : X) (z : Y) : ℝ :=
  inner ℝ (A x) x - 2 * inner ℝ (C x) z + inner ℝ (D z) z

theorem blockForm_complete_square (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (C : X →L[ℝ] Y)
    (hsym : D.toLinearMap.IsSymmetric) (x : X) (y z : Y) :
    blockForm A D C x y = correctedResolvedEnergy A D C x z +
      2 * inner ℝ (C x - D z) (y + z) + inner ℝ (D (y + z)) (y + z) := by
  have hcross : inner ℝ (D y) z = inner ℝ (D z) y :=
    (hsym y z).trans (real_inner_comm (D z) y)
  simp only [blockForm, correctedResolvedEnergy, map_add, inner_sub_left,
    inner_add_left, inner_add_right, hcross]
  ring

/-- A candidate complementary solve can be checked without an exact inverse. Charge the
squared norm of its full solve defect against its own corrected resolved energy, in each
resolved direction. Coercivity is required for every vector in the actual complement. -/
theorem blockForm_nonneg_of_verified_corrector (A : X →L[ℝ] X) (D : Y →L[ℝ] Y)
    (C : X →L[ℝ] Y) (Z : X → Y) (hsym : D.toLinearMap.IsSymmetric) {d : ℝ} (hd : 0 < d)
    (htail : ∀ y, d * ‖y‖ ^ 2 ≤ inner ℝ (D y) y)
    (hsolve : ∀ x, ‖C x - D (Z x)‖ ^ 2 ≤ d * correctedResolvedEnergy A D C x (Z x))
    (x : X) (y : Y) :
    0 ≤ blockForm A D C x y := by
  let w := y + Z x
  let r := C x - D (Z x)
  let q := correctedResolvedEnergy A D C x (Z x)
  have he : ‖r‖ ^ 2 ≤ d * q := hsolve x
  have hq : 0 ≤ q :=
    nonneg_of_mul_nonneg_right ((sq_nonneg ‖r‖).trans he) hd
  have hpair : inner ℝ r w ^ 2 ≤ q * (d * ‖w‖ ^ 2) := calc
    _ ≤ ‖r‖ ^ 2 * ‖w‖ ^ 2 := inner_sq_le_norm_sq_mul r w
    _ ≤ (d * q) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring
  have hcross := two_mul_abs_le_of_sq_le_mul hq (mul_nonneg hd.le (sq_nonneg ‖w‖)) hpair
  have hD := htail w
  rw [blockForm_complete_square A D C hsym x y (Z x)]
  change 0 ≤ q + 2 * inner ℝ r w + inner ℝ (D w) w
  linarith [neg_abs_le (inner ℝ r w)]

/-- An exact complementary solve recovers the directional Schur equivalence. Tail
nonnegativity suffices when the solve has zero defect. -/
theorem blockForm_nonneg_iff_of_exact_solve (A : X →L[ℝ] X) (D : Y →L[ℝ] Y)
    (C : X →L[ℝ] Y) (Z : X → Y) (hsym : D.toLinearMap.IsSymmetric)
    (htail : ∀ y, 0 ≤ inner ℝ (D y) y) (hsolve : ∀ x, D (Z x) = C x) :
    (∀ x y, 0 ≤ blockForm A D C x y) ↔
      ∀ x, inner ℝ (C x) (Z x) ≤ inner ℝ (A x) x := by
  constructor
  · intro h x
    have hq := h x (-(Z x))
    rw [blockForm_complete_square A D C hsym, correctedResolvedEnergy, hsolve,
      neg_add_cancel, map_zero, inner_zero_right, inner_zero_right, mul_zero, add_zero,
      add_zero] at hq
    linarith
  · intro h x y
    rw [blockForm_complete_square A D C hsym, correctedResolvedEnergy, hsolve,
      sub_self, inner_zero_left, mul_zero, add_zero]
    linarith [h x, htail (y + Z x)]

end HilbertBlocks

section OperatorBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient operator is shifted before taking its compression blocks. -/
def compressedBlock (T : E →L[ℝ] E) (M N : Submodule ℝ E) [N.HasOrthogonalProjection] :
    M →L[ℝ] N :=
  N.orthogonalProjectionOnto.comp (T.comp M.subtypeL)

theorem inner_compressedBlock (T : E →L[ℝ] E) (M N : Submodule ℝ E)
    [N.HasOrthogonalProjection] (x : M) (y : N) :
    inner ℝ (compressedBlock T M N x) y = inner ℝ (T (x : E)) (y : E) := by
  change inner ℝ (N.starProjection (T (x : E))) (y : E) = _
  rw [N.inner_starProjection_left_eq_right, N.starProjection_eq_self_iff.mpr y.property]

/-- If the designated spaces cover the ambient space, the certified form is nonnegative
everywhere. Keeping the conclusion on the covered sum avoids inferring any floor on omitted
directions. -/
theorem operator_nonneg_on_sum_of_verified_corrector (T : E →L[ℝ] E) (M N : Submodule ℝ E)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (hsym : T.toLinearMap.IsSymmetric)
    (Z : M → N) {d : ℝ} (hd : 0 < d) :
    let A := compressedBlock T M M
    let D := compressedBlock T N N
    let C := compressedBlock T M N
    (∀ y, d * ‖y‖ ^ 2 ≤ inner ℝ (D y) y) →
    (∀ x, ‖C x - D (Z x)‖ ^ 2 ≤ d * correctedResolvedEnergy A D C x (Z x)) →
    ∀ v ∈ M ⊔ N, 0 ≤ inner ℝ (T v) v := by
  dsimp only
  intro htail hsolve v hv
  have hD : (compressedBlock T N N).toLinearMap.IsSymmetric := by
    intro y z
    change inner ℝ (compressedBlock T N N y) z = inner ℝ y (compressedBlock T N N z)
    rw [← real_inner_comm y (compressedBlock T N N z), inner_compressedBlock,
      inner_compressedBlock]
    exact (hsym.apply_clm (y : E) (z : E)).trans (real_inner_comm (T (z : E)) (y : E))
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  have hq := blockForm_nonneg_of_verified_corrector _ _ _ Z hD hd htail hsolve
    (⟨x, hx⟩ : M) (⟨y, hy⟩ : N)
  simp only [blockForm, inner_compressedBlock] at hq
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym.apply_clm y x,
    real_inner_comm (T x) y]
  linarith

end OperatorBlocks

section Controls

open Matrix

/-- A positive matrix with resolved coordinates 0 and 1 and complementary coordinate 2.
The least resolved diagonal value and largest coupling occur in different directions. -/
def scalarLossMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/10, 0, 0; 0, 1, 1/10; 0, 1/10, 1/25]

theorem scalarLossMatrix_quadratic (v : Fin 3 → ℝ) :
    v ⬝ᵥ (scalarLossMatrix *ᵥ v) =
      (v 0) ^ 2 / 10 + (3 / 4 : ℝ) * (v 1) ^ 2 + (v 2 + (5 / 2 : ℝ) * v 1) ^ 2 / 25 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change v 0 * ((1/10 : ℝ) * v 0 + (0 * v 1 + 0 * v 2)) +
    (v 1 * (0 * v 0 + (1 * v 1 + (1/10 : ℝ) * v 2)) +
      v 2 * (0 * v 0 + ((1/10 : ℝ) * v 1 + (1/25 : ℝ) * v 2))) = _
  ring

/-- The entries meet the reported scalar obstruction's inequalities while the full matrix
has strictly positive energy on every nonzero vector. -/
theorem scalarLossMatrix_control :
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (scalarLossMatrix *ᵥ v)) ∧
    (∀ s t : ℝ, (1 / 10 : ℝ) * (s ^ 2 + t ^ 2) ≤
      (![s, t, 0] : Fin 3 → ℝ) ⬝ᵥ (scalarLossMatrix *ᵥ ![s, t, 0])) ∧
    ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (scalarLossMatrix *ᵥ ![1, 0, 0]) = 1 / 10) ∧
    ¬ ScalarSchurAccepts (1 / 10) ((scalarLossMatrix 2 0) ^ 2 + (scalarLossMatrix 2 1) ^ 2)
      (scalarLossMatrix 2 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [scalarLossMatrix_quadratic]
    by_contra! hn
    have h0 : v 0 = 0 := by
      by_contra h0
      nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2 + (5/2 : ℝ) * v 1)]
    have h1 : v 1 = 0 := by
      by_contra h1
      nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1, sq_nonneg (v 2 + (5/2 : ℝ) * v 1)]
    have h2 : v 2 = 0 := by
      by_contra h2
      rw [h0, h1] at hn
      nlinarith [sq_pos_of_ne_zero h2]
    exact hv (funext fun i => by fin_cases i <;> assumption)
  · intro s t
    rw [scalarLossMatrix_quadratic]
    change (1/10 : ℝ) * (s ^ 2 + t ^ 2) ≤ s ^ 2 / 10 + (3/4 : ℝ) * t ^ 2 +
      (0 + (5/2 : ℝ) * t) ^ 2 / 25
    nlinarith [sq_nonneg t]
  · rw [scalarLossMatrix_quadratic]
    change (1 : ℝ) ^ 2 / 10 + (3 / 4 : ℝ) * 0 ^ 2 + (0 + (5 / 2 : ℝ) * 0) ^ 2 / 25 = 1/10
    norm_num
  · apply first_twenty_scalar_rejected
    · norm_num
    · change (63 / 10000 : ℝ) < (0 : ℝ) ^ 2 + (1/10 : ℝ) ^ 2
      norm_num
    · change (1/25 : ℝ) ≤ 1/25
      exact le_rfl

/-- Finite analogue with a hidden tail direction and an omitted path returning to a
resolved row. The finite front section keeps the displayed positive endpoint (1/2). -/
def omittedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 2/5; 0, 1/2, 0; 2/5, 0, -3/5]

def frontSection : Matrix (Fin 2) (Fin 2) ℝ :=
  omittedMatrix.submatrix Fin.castSucc Fin.castSucc

private theorem frontSection_diagonal : frontSection = diagonal ![0, 1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frontSection, omittedMatrix, diagonal]

/-- A positive finite shifted block coexists with a negative direction supported in the
unverified complementary row. -/
theorem omittedMatrix_floor_control :
    (∀ s t : ℝ, (27 / 50 : ℝ) * (s ^ 2 + t ^ 2) ≤
      (![s, t] : Fin 2 → ℝ) ⬝ᵥ
        ((frontSection + (27 / 50 : ℝ) • 1) *ᵥ ![s, t])) ∧
    (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
        ((omittedMatrix + (27 / 50 : ℝ) • 1) *ᵥ ![0, 0, 1]) = -(3/50 : ℝ) := by
  constructor
  · intro s t
    rw [frontSection_diagonal]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagonal, Matrix.one_apply]
    nlinarith [sq_nonneg t]
  · norm_num [omittedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private theorem omittedMatrix_sq : omittedMatrix ^ 2 =
    !![4/25, 0, -6/25; 0, 1/4, 0; -6/25, 0, 13/25] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [omittedMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem omittedMatrix_four : omittedMatrix ^ 4 =
    !![52/625, 0, -102/625; 0, 1/16, 0; -102/625, 0, 41/125] := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, omittedMatrix_sq, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The finite eighth power passes the bound on its diagonal rows, yet the actual power fails
in a row that was already represented. Intermediate indices that leave the front section
are required even to certify that row of the full power. -/
theorem omittedMatrix_power_control :
    frontSection ^ 8 = diagonal ![0, 1/256] ∧ (1/256 : ℝ) < (27/50 : ℝ) ^ 8 ∧
    (27/50 : ℝ) ^ 8 < (omittedMatrix ^ 8) 0 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [frontSection_diagonal, diagonal_pow]
    congr 1
    funext i
    fin_cases i <;> norm_num
  · rw [show omittedMatrix ^ 8 = (omittedMatrix ^ 4) ^ 2 by rw [← pow_mul],
      omittedMatrix_four, pow_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

end Controls

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EvenSectorCertificate
