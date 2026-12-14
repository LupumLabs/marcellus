import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Degree Size-3 Single-Minor LMI Separation (`-1 ∈ M_A ∩ T_min(A) \ M_min(A)`) and Sharp Threshold `n_0 = 3`

Completely `Complex`-free, topology-free, Laurent-free, `sorry`-free Lean 4
formalization over EVERY linearly ordered field `K`:

1. **5-Variable Pencil `A(a,b,c,d,e)` and 2-Variable Non-Block Specialization `A_small(s, t)`:**
   - `u^T A u = -1` and `u^T A_small u = -1` for `u = (1, 1, 1)^T` (degree-0
     constant-vector refutation in the matrix module `M_A`, certifying strong
     infeasibility over every ordered field `K`).
   - Exact degree-4 integer preordering identity `(LMI-T)`:
     `-1 = Δ r^2 + (Δ + h)^2 + β D_B + (β Δ - 1) ∈ T_min(A)` (and `T_min(A_small)`).
   - Non-block-diagonalizability of `A_small(s, t)` under any invertible
     congruence over `K`: vectors with first coordinate `x = 0` are ruled out
     via the cross-product identity `((E v) × (O v))_2 = -2 (y^2 + 2 (y - z)^2) ≠ 0`,
     while vectors with `x ≠ 0` are handled by a separate case analysis.
2. **Unconditional Infinite-Degree Separation `-1 ∉ M_min` at ALL Sizes `n ≥ 3`:**
   - `size3_small_not_in_mmin`: proves `-1 ∉ M_min(A_small)` over EVERY linearly
     ordered field `K` using exact parity directions `E` (even minors `> 0` on
     `s = 1, 0 < t < 1/10`) and `O` (1×1 leading minors `2 s + 2 > 0` and
     `det(s E + t O) = 8 t^2 (t - 3 s) > 0` on `t = 1, 0 < s < 1/4`) together
     with univariate infinite-root vanishing.
   - `size3_full_not_in_mmin`: by exact ring-homomorphism pullback from `A` to
     `A_small`, immediately deduces `-1 ∉ M_min(A)` over every ordered field `K`.
   - `padded_size_ge3_not_in_mmin`: explicitly constructs the `(3 + k) × (3 + k)`
     block-diagonal padded pencil `diag(A_small, I_k)`, reduces every subset
     principal minor `det(P|_S)` to the corresponding principal minor of `A_small`
     on `S ∩ Fin 3`, groups fibers of subsets with the same `Fin 3` projection,
     and proves `-1 ∉ M_min(diag(A_small, I_k))` for EVERY `k : ℕ` (every size `n ≥ 3`).
3. **Constant-Separator Size-2 Identity & `InMmin2` Membership (`(LMI-2)`, Constant-Separator Threshold `n_0 = 3`):**
   - `size2_strong_separator_ring_identity`: over every commutative ring `R`,
     whenever `u x + 2 v y + w z = -1`,
     `-1 = (u x - w z)^2 + 4 u w (x z - y^2) + 4 (u w - v^2) y^2 + 2 u x + 2 w z`.
   - `size2_strong_separator_in_mmin`: machine-checked membership `-1 ∈ InMmin2 C`
     for ANY 2×2 symmetric polynomial pencil `C` admitting a constant separator
     `(u, v, w)` whose nonnegative coefficients `2 u`, `2 w`, and `4 (u w - v^2)`
     are sums of squares in `K` (automatic for every constant PSD separator over
     real closed fields such as `ℝ`, or over `ℚ` by Lagrange's four-square theorem;
     for affine pencils this yields a degree-`≤ 2` certificate). Together with
     `pencilAsmall_matrix_module_refutation` (which uses a constant rank-1 PSD
     separator `u u^T`) and `size3_small_not_in_mmin`, this establishes the sharp
     size threshold `n_0 = 3` within the class of pencils refuted by constant
     SOS-entry PSD separators (non-constant matrix-module refutations such as
     `[[X, 1], [1, 0]]`, and non-Euclidean ordered fields such as `ℚ(√2)`, are
     outside the theorem's hypotheses). -/

namespace Max.Hypotheses.Lmi.SizeThreeMminSeparation

open MvPolynomial

/-! ## Section 1: Sum-of-Squares and Single-Minor Module Definitions -/

/-- Sum of squares of a finite list of multivariate polynomials. -/
noncomputable def mvSos {σ K : Type*} [CommRing K] (fs : List (MvPolynomial σ K)) :
    MvPolynomial σ K :=
  (fs.map fun f => f ^ 2).sum

lemma eval_mvSos {σ K : Type*} [CommRing K] (v : σ → K) (fs : List (MvPolynomial σ K)) :
    eval v (mvSos fs) = (fs.map fun f => (eval v f) ^ 2).sum := by
  induction fs with
  | nil => simp [mvSos]
  | cons f rest ih =>
      simp only [mvSos, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      rw [ih]

lemma eval_mvSos_nonneg {σ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : σ → K) (fs : List (MvPolynomial σ K)) :
    0 ≤ eval v (mvSos fs) := by
  rw [eval_mvSos]
  induction fs with
  | nil => simp
  | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (sq_nonneg _) ih

lemma map_mvSos {σ τ K : Type*} [CommRing K]
    (φ : MvPolynomial σ K →+* MvPolynomial τ K) (fs : List (MvPolynomial σ K)) :
    φ (mvSos fs) = mvSos (fs.map φ) := by
  induction fs with
  | nil => simp [mvSos]
  | cons f rest ih =>
      simp only [mvSos, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      rw [ih]

/-- Seven nonempty principal minors of a 3x3 symmetric matrix `M` over a `CommRing R`:
indices `0, 1, 2` are diagonal entries `M_{00}, M_{11}, M_{22}`,
indices `3, 4, 5` are 2x2 principal minors `Δ_{01}, Δ_{02}, Δ_{12}`,
index `6` is `det M`. -/
def principalMinor3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : Fin 7 → R
  | ⟨0, _⟩ => M 0 0
  | ⟨1, _⟩ => M 1 1
  | ⟨2, _⟩ => M 2 2
  | ⟨3, _⟩ => M 0 0 * M 1 1 - M 0 1 * M 1 0
  | ⟨4, _⟩ => M 0 0 * M 2 2 - M 0 2 * M 2 0
  | ⟨5, _⟩ => M 1 1 * M 2 2 - M 1 2 * M 2 1
  | ⟨6, _⟩ => M.det

/-- Single-principal-minor quadratic module `M_min(M)` of a 3x3 polynomial matrix `M`:
`σ_0 + ∑_{k : Fin 7} σ_k * principalMinor3 M k` with each `σ_j` a finite sum of squares. -/
def InMmin3 {σ K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ K))
    (target : MvPolynomial σ K) : Prop :=
  ∃ (s0 : List (MvPolynomial σ K)) (s : Fin 7 → List (MvPolynomial σ K)),
    target = mvSos s0 + ∑ k : Fin 7, mvSos (s k) * principalMinor3 M k

/-! ## Section 2: The 5-Variable Pencil `A` and 2-Variable Specialization `A_small` -/

/-- Parity direction `E = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]`. -/
def dirE {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  ![![2, -1, -1],
    ![-1, 2, -1],
    ![-1, -1, 2]]

/-- Parity direction `O = [[2, 3, -3], [3, 2, -3], [-3, -3, 2]]`. -/
def dirO {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  ![![2, 3, -3],
    ![3, 2, -3],
    ![-3, -3, 2]]

/-- 5-variable affine symmetric pencil `A(a, b, c, d, e)` in `MvPolynomial (Fin 5) R`. -/
noncomputable def pencilA5 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 5) R) :=
  let a : MvPolynomial (Fin 5) R := X 0
  let b : MvPolynomial (Fin 5) R := X 1
  let c : MvPolynomial (Fin 5) R := X 2
  let d : MvPolynomial (Fin 5) R := X 3
  let e : MvPolynomial (Fin 5) R := X 4
  ![![a, b, c],
    ![b, d, e],
    ![c, e, -1 - a - d - 2 * b - 2 * c - 2 * e]]

/-- 2-variable compressed affine pencil `A_small(s, t) = s E + t O - e_1 e_1^T`
in `MvPolynomial (Fin 2) R`. -/
noncomputable def pencilAsmall (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) R) :=
  let s : MvPolynomial (Fin 2) R := X 0
  let t : MvPolynomial (Fin 2) R := X 1
  ![![2 * s + 2 * t - 1, -s + 3 * t, -s - 3 * t],
    ![-s + 3 * t, 2 * s + 2 * t, -s - 3 * t],
    ![-s - 3 * t, -s - 3 * t, 2 * s + 2 * t]]

/-- Specialization ring homomorphism `K[a,b,c,d,e] →+* K[s,t]` pulling `pencilA5` back
literally to `pencilAsmall`. -/
noncomputable def pullback5to2 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 5) R →+* MvPolynomial (Fin 2) R :=
  let s : MvPolynomial (Fin 2) R := X 0
  let t : MvPolynomial (Fin 2) R := X 1
  (aeval (R := R) ![2 * s + 2 * t - 1, -s + 3 * t, -s - 3 * t, 2 * s + 2 * t, -s - 3 * t]).toRingHom

theorem pullback5to2_pencilA5 (R : Type*) [CommRing R] (i j : Fin 3) :
    pullback5to2 R (pencilA5 R i j) = pencilAsmall R i j := by
  fin_cases i <;> fin_cases j <;>
    (simp [pullback5to2, pencilA5, pencilAsmall]; try ring)

/-- **Matrix-Module Certificate (`-1 ∈ M_A` at vector degree 0):**
For `u = (1, 1, 1)^T`, `u^T A(a, b, c, d, e) u = -1` identically over every `CommRing R`. -/
theorem pencilA5_matrix_module_refutation (R : Type*) [CommRing R] :
    ∑ i : Fin 3, ∑ j : Fin 3, pencilA5 R i j = -1 := by
  simp [pencilA5, Fin.sum_univ_three]
  ring

/-- Constant-vector matrix-module refutation `u^T A_small(s, t) u = -1`. -/
theorem pencilAsmall_matrix_module_refutation (R : Type*) [CommRing R] :
    ∑ i : Fin 3, ∑ j : Fin 3, pencilAsmall R i j = -1 := by
  simp [pencilAsmall, Fin.sum_univ_three]
  ring

/-- **Exact Degree-4 Integer Preordering Identity `(LMI-T)` (`-1 ∈ T_min(A)`):**
For ANY symmetric 3x3 matrix `A` over a `CommRing R` with `∑_{i,j} A_{ij} = -1`,
setting `B = 4 A + I_3`, `β = B_{00}`, `Δ = det B_{01}`, `h = B_{00} B_{12} - B_{01} B_{02}`,
`r = B_{00} + B_{01} + B_{02}`, `D_B = det B`, we have the exact integer identity:
1. `Δ * r^2 + (Δ + h)^2 + β * D_B + (β * Δ - 1) = -1`,
2. `β = 4 A_{00} + 1`,
3. `Δ = 16 Δ_{01}(A) + 4 A_{00} + 4 A_{11} + 1`,
4. `D_B = 64 det(A) + 16 (Δ_{01}(A) + Δ_{02}(A) + Δ_{12}(A)) + 4 (A_{00} + A_{11} + A_{22}) + 1`,
5. `β * Δ - 1 = 64 A_{00} Δ_{01}(A) + 16 Δ_{01}(A) + 16 A_{00}^2 + 16 A_{00} A_{11} + 8 A_{00} + 4 A_{11}`.
Every term is manifestly in the all-principal-minor preordering `T_min(A)`. -/
theorem degree4_preordering_identity {R : Type*} [CommRing R]
    (a b c d e : R) :
    let f : R := -1 - a - d - 2 * b - 2 * c - 2 * e
    let A : Matrix (Fin 3) (Fin 3) R := ![![a, b, c], ![b, d, e], ![c, e, f]]
    let B : Matrix (Fin 3) (Fin 3) R :=
      ![![4 * a + 1, 4 * b, 4 * c],
        ![4 * b, 4 * d + 1, 4 * e],
        ![4 * c, 4 * e, 4 * f + 1]]
    let beta : R := B 0 0
    let Delta : R := B 0 0 * B 1 1 - B 0 1 * B 1 0
    let h : R := B 0 0 * B 1 2 - B 0 1 * B 0 2
    let r : R := B 0 0 + B 0 1 + B 0 2
    let DB : R := B.det
    let m01 : R := principalMinor3 A ⟨3, by omega⟩
    let m02 : R := principalMinor3 A ⟨4, by omega⟩
    let m12 : R := principalMinor3 A ⟨5, by omega⟩
    Delta * r ^ 2 + (Delta + h) ^ 2 + beta * DB + (beta * Delta - 1) = -1 ∧
    Delta = 16 * m01 + 4 * a + 4 * d + 1 ∧
    DB = 64 * A.det + 16 * (m01 + m02 + m12) + 4 * (a + d + f) + 1 ∧
    beta * Delta - 1 = 64 * a * m01 + 16 * m01 + 16 * a ^ 2 + 16 * a * d + 8 * a + 4 * d := by
  intro f A B beta Delta h r DB m01 m02 m12
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [beta, Delta, h, r, DB, m01, m02, m12, principalMinor3, Matrix.det_fin_three,
      B, A, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- **Non-Block-Diagonalizability of `A_small(s, t)` Over Every Linearly Ordered Field `K`:**
No nonzero vector `v ∈ K^3` spans a 1D simultaneous orthogonal block for `E, O, -e_1 e_1^T`
(i.e. there is no 1D subspace `span(v)` and complementary plane `W` orthogonal to `v`
under all three symmetric bilinear forms `E`, `O`, `-e_1 e_1^T`). -/
theorem pencilAsmall_non_block {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ v : Fin 3 → K, (v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) →
      (v 0 ≠ 0 → ¬ (∃ c₁ c₂ : K,
        (∀ i : Fin 3, (∑ j : Fin 3, dirE i j * v j) = if i = 0 then c₁ else 0) ∧
        (∀ i : Fin 3, (∑ j : Fin 3, dirO i j * v j) = if i = 0 then c₂ else 0))) ∧
      (v 0 = 0 →
        let Ev := fun i : Fin 3 => ∑ j : Fin 3, dirE i j * v j
        let Ov := fun i : Fin 3 => ∑ j : Fin 3, dirO i j * v j
        Ev 2 * Ov 0 - Ev 0 * Ov 2 ≠ 0) := by
  intro v hv
  constructor
  · intro hv0 ⟨c₁, c₂, hE, hO⟩
    have hE1 := hE 1
    have hE2 := hE 2
    have hO1 := hO 1
    have hO2 := hO 2
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp [dirE, dirO, Fin.sum_univ_three, h10, h20] at hE1 hE2 hO1 hO2
    exact hv0 (by linarith)
  · intro hv0
    dsimp only
    have hcross :
        (∑ j : Fin 3, dirE 2 j * v j) * (∑ j : Fin 3, dirO 0 j * v j) -
        (∑ j : Fin 3, dirE 0 j * v j) * (∑ j : Fin 3, dirO 2 j * v j) =
          -2 * (v 1 ^ 2 + 2 * (v 1 - v 2) ^ 2) := by
      simp [dirE, dirO, Fin.sum_univ_three, hv0]
      ring
    rw [hcross]
    have hnz : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      rcases hv with h0 | h1 | h2
      · exact absurd hv0 h0
      · exact Or.inl h1
      · exact Or.inr h2
    have hpos : 0 < v 1 ^ 2 + 2 * (v 1 - v 2) ^ 2 := by
      by_cases h1 : v 1 = 0
      · have h2 : v 2 ≠ 0 := hnz.resolve_left (not_not.mpr h1)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h2]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 1 - v 2)]
    linarith

/-! ## Section 3: Leading Homogeneous Degree Machinery over Arbitrary Ordered Fields -/

private lemma isHomogeneous_homogeneousComponent_self {σ K : Type*} [CommRing K]
    {d : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    homogeneousComponent d F = F := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hdeg
  · rfl
  · by_contra hne
    have hnz : coeff m F ≠ 0 := fun h0 => hne h0.symm
    have hw : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF hnz
    exact hdeg hw

private lemma isHomogeneous_homogeneousComponent_eq_zero {σ K : Type*} [CommRing K]
    {d e : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (hne : d ≠ e) :
    homogeneousComponent e F = 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero]
  split_ifs with hdeg
  · by_contra hnz
    have hw : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF hnz
    exact hne (hw.symm.trans hdeg)
  · rfl

/-- A homogeneous polynomial `F` in `K[s, t]` that vanishes at `(1, q)` for all rational
`q = 1 / (k + 11)` (`k : ℕ`) is identically zero (zero `ℝ`, zero topology!). -/
private lemma homogeneous_zero_of_vanish_on_ray_s1
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous d)
    (hvan : ∀ k : ℕ, eval ![1, (1 : K) / ((k : K) + 11)] F = 0) :
    F = 0 := by
  let φ : MvPolynomial (Fin 2) K →+* Polynomial K :=
    (aeval (R := K) ![(1 : Polynomial K), Polynomial.X]).toRingHom
  let p : Polynomial K := φ F
  have hp_eval : ∀ t : K, p.eval t = eval ![1, t] F := by
    intro t
    have hcomp : (Polynomial.evalRingHom t).comp φ = eval ![1, t] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact RingHom.congr_fun hcomp F
  have hp0 : p = 0 := by
    by_contra hp_ne
    let S : Finset K := (Finset.range (p.natDegree + 1)).image (fun k : ℕ => (1 : K) / ((k : K) + 11))
    have hinj : Set.InjOn (fun k : ℕ => (1 : K) / ((k : K) + 11)) (Finset.range (p.natDegree + 1) : Set ℕ) := by
      intro a _ b _ hab
      have ha_pos : (0 : K) < (a : K) + 11 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) (by norm_num)
      have hb_pos : (0 : K) < (b : K) + 11 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg b) (by norm_num)
      have heq : (a : K) + 11 = (b : K) + 11 := by
        have h1 := congrArg (fun x => x * ((a : K) + 11) * ((b : K) + 11)) hab
        have ha_ne : (a : K) + 11 ≠ 0 := ha_pos.ne'
        have hb_ne : (b : K) + 11 ≠ 0 := hb_pos.ne'
        field_simp [ha_ne, hb_ne] at h1
        linarith
      exact Nat.cast_injective (by linarith : (a : K) = (b : K))
    have hcard : S.card = p.natDegree + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : S ⊆ p.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hp_eval]
      exact hvan k
    have hle := Finset.card_le_card hsub
    have hroot_le : p.roots.toFinset.card ≤ p.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
    omega
  ext m
  rw [coeff_zero]
  by_cases hsum : m 0 + m 1 = d
  · have hpm : p.coeff (m 1) = coeff m F := by
      have hφF : p = ∑ s ∈ F.support, Polynomial.C (coeff s F) * Polynomial.X ^ (s 1) := by
        dsimp only [p, φ]
        conv_lhs => rw [MvPolynomial.as_sum F]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        simp_rw [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        have hprod : ∏ i ∈ s.support, (aeval (R := K) ![(1 : Polynomial K), Polynomial.X]) (X i) ^ s i =
            Polynomial.X ^ (s 1) := by
          have hsub : s.support ⊆ ({0, 1} : Finset (Fin 2)) := fun i _ => by fin_cases i <;> simp
          rw [Finset.prod_subset hsub]
          · simp
          · intro i _ hi
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hprod]
        rfl
      rw [hφF, Polynomial.finsetSum_coeff]
      have hsingle : ∀ s ∈ F.support,
          (Polynomial.C (coeff s F) * Polynomial.X ^ (s 1)).coeff (m 1) =
            if s = m then coeff m F else 0 := by
        intro s hs
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hs_deg : s 0 + s 1 = d := by
          have hdeg_s : Finsupp.degree s = d := by
            rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg_s
        split_ifs with h1 h2 h3
        · rw [h2, mul_one]
        · exfalso
          apply h2
          ext i
          fin_cases i
          · simp only [Fin.zero_eta]; omega
          · exact h1.symm
        · subst h3; exact absurd rfl h1
        · simp
      rw [Finset.sum_congr rfl hsingle]
      by_cases hm : m ∈ F.support
      · simp [hm]
      · rw [Finset.sum_eq_zero (fun s hs => if_neg (fun (heq : s = m) => hm (heq ▸ hs)))]
        exact (MvPolynomial.notMem_support_iff.mp hm).symm
    rw [← hpm, hp0, Polynomial.coeff_zero]
  · by_contra hne
    have hdeg_m : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF hne
    have : m 0 + m 1 = d := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg_m
    exact hsum this

/-- Symmetric version on the ray `t = 1, s = 1 / (k + 11)`: a homogeneous `F ∈ K[s, t]`
vanishing at `(1 / (k + 11), 1)` for all `k : ℕ` is identically zero. -/
private lemma homogeneous_zero_of_vanish_on_ray_t1
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous d)
    (hvan : ∀ k : ℕ, eval ![(1 : K) / ((k : K) + 11), 1] F = 0) :
    F = 0 := by
  let swap : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
    (aeval (R := K) ![X 1, X 0]).toRingHom
  have hswap_hom : (swap F).IsHomogeneous d := by
    have hrename : swap F = rename (Equiv.swap (0 : Fin 2) 1) F := by
      have hcomp : swap = (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [swap]
        · intro i; fin_cases i <;> simp [swap]
      exact RingHom.congr_fun hcomp F
    rw [hrename]
    intro m hm
    have hcoeff : coeff m (rename (Equiv.swap (0 : Fin 2) 1) F) =
        coeff (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m) F := by
      have hinv := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
        (Equiv.swap (0 : Fin 2) 1).injective F (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m)
      have hback : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m) = m := by
        ext i
        simp [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply]
      simpa [hback] using hinv
    have hm' : coeff (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m) F ≠ 0 := by
      rwa [← hcoeff]
    have hdeg' : (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m).degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF hm'
    have hsum_eq : m.degree = (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 2) 1) m).degree := by
      simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two, Finsupp.equivMapDomain_apply]
      have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
      have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
      simp [h0, h1, add_comm]
    change Finsupp.weight (fun _ => 1) m = d
    rw [← Finsupp.degree_eq_weight_one, hsum_eq]
    exact hdeg'
  have hswap_van : ∀ k : ℕ, eval ![1, (1 : K) / ((k : K) + 11)] (swap F) = 0 := by
    intro k
    have hcomp : (eval ![1, (1 : K) / ((k : K) + 11)]).comp swap =
        eval ![(1 : K) / ((k : K) + 11), 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [swap]
      · intro i; fin_cases i <;> simp [swap]
    rw [← RingHom.comp_apply, hcomp]
    exact hvan k
  have h0 : swap F = 0 := homogeneous_zero_of_vanish_on_ray_s1 hswap_hom hswap_van
  have hinv : swap (swap F) = F := by
    have hcomp : swap.comp swap = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [swap]
      · intro i; fin_cases i <;> simp [swap]
    exact RingHom.congr_fun hcomp F
  rw [← hinv, h0, map_zero]

/-- If `p.totalDegree ≤ dp` and `q.totalDegree ≤ dq`, then the top `(dp + dq)` homogeneous
component of `p * q` equals `homogeneousComponent dp p * homogeneousComponent dq q`. -/
private lemma homogeneousComponent_mul_top {σ K : Type*} [DecidableEq σ] [CommRing K]
    (p q : MvPolynomial σ K) (dp dq : ℕ)
    (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    homogeneousComponent (dp + dq) (p * q) =
      homogeneousComponent dp p * homogeneousComponent dq q := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hdeg
  · refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have huv_eq : u + v = m := Finset.mem_antidiagonal.mp huv
    have hsum_deg : u.degree + v.degree = dp + dq := by
      rw [← map_add, huv_eq, hdeg]
    by_cases hu : u.degree = dp
    · have hv : v.degree = dq := by omega
      rw [if_pos hu, if_pos hv]
    · by_cases hu_lt : u.degree < dp
      · have hv_gt : dq < v.degree := by omega
        have hqv0 : coeff v q = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          have hvdeg : v.degree = v.sum (fun _ e => e) := rfl
          omega
        rw [if_neg hu, zero_mul, hqv0, mul_zero]
      · have hu_gt : dp < u.degree := by omega
        have hpu0 : coeff u p = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          have hudeg : u.degree = u.sum (fun _ e => e) := rfl
          omega
        rw [if_neg hu, zero_mul, hpu0, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hu hv
    · exfalso
      apply hdeg
      have huv_eq : u + v = m := Finset.mem_antidiagonal.mp huv
      rw [← huv_eq, map_add, hu, hv]
    · simp
    · simp
    · simp

/-- Over an ordered field `K`, a finite sum of squares `mvSos fs` has even top degree `2 * d`,
and its top homogeneous component is `mvSos (fs.map (homogeneousComponent d))`. -/
private lemma mvSos_top_homogeneous {σ K : Type*} [DecidableEq σ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial σ K)) :
    ∀ D : ℕ, (∀ f ∈ fs, f.totalDegree ≤ D) →
      (mvSos fs).totalDegree ≤ 2 * D ∧
      homogeneousComponent (2 * D) (mvSos fs) =
        mvSos (fs.map (homogeneousComponent D)) := by
  induction fs with
  | nil =>
      intro D _
      simp [mvSos]
  | cons f rest ih =>
      intro D hD
      have hf : f.totalDegree ≤ D := hD f (by simp)
      obtain ⟨hrest_deg, hrest_hom⟩ := ih D (fun g hg => hD g (List.mem_cons_of_mem f hg))
      have hf2_deg : (f ^ 2).totalDegree ≤ 2 * D := by
        rw [sq]
        exact le_trans (MvPolynomial.totalDegree_mul f f) (by omega)
      have hf2_hom : homogeneousComponent (2 * D) (f ^ 2) = (homogeneousComponent D f) ^ 2 := by
        rw [sq, sq, two_mul]
        exact homogeneousComponent_mul_top f f D D hf hf
      simp only [mvSos, List.map_cons, List.sum_cons, map_add] at hrest_deg hrest_hom ⊢
      refine ⟨le_trans (MvPolynomial.totalDegree_add _ _) (max_le hf2_deg hrest_deg), ?_⟩
      rw [hf2_hom, hrest_hom]

private lemma eval_mvSos_eq_zero_mem {σ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : σ → K) : ∀ {gs : List (MvPolynomial σ K)}, eval v (mvSos gs) = 0 → ∀ g ∈ gs, eval v g = 0
  | [], _, _, h => absurd h (List.not_mem_nil)
  | g :: rest, h0, q, hq => by
      have hstep : (eval v g) ^ 2 + eval v (mvSos rest) = 0 := by
        simpa only [mvSos, List.map_cons, List.sum_cons, map_add, map_pow] using h0
      have hrest_nn : 0 ≤ eval v (mvSos rest) := eval_mvSos_nonneg v rest
      have hg_sq : (eval v g) ^ 2 = 0 := by nlinarith [sq_nonneg (eval v g)]
      have hrest0 : eval v (mvSos rest) = 0 := by linarith
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact sq_eq_zero_iff.mp hg_sq
      · exact eval_mvSos_eq_zero_mem v hrest0 q hmem

private lemma mvSos_top_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {fs : List (MvPolynomial (Fin 2) K)} (hfs : mvSos fs ≠ 0) :
    ∃ d : ℕ, (mvSos fs).totalDegree = 2 * d ∧
      homogeneousComponent (2 * d) (mvSos fs) = mvSos (fs.map (homogeneousComponent d)) ∧
      homogeneousComponent (2 * d) (mvSos fs) ≠ 0 := by
  let d : ℕ := fs.foldr (fun f acc => max f.totalDegree acc) 0
  have hle : ∀ f ∈ fs, f.totalDegree ≤ d := by
    intro f hf
    dsimp only [d]
    clear hfs
    induction fs with
    | nil => simp at hf
    | cons g rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hf with rfl | hr
        · exact le_max_left _ _
        · exact le_trans (ih hr) (le_max_right _ _)
  obtain ⟨htot_le, hhom⟩ := mvSos_top_homogeneous fs d hle
  have hex : ∃ f ∈ fs, f ≠ 0 ∧ f.totalDegree = d := by
    have hne_all : ∃ f ∈ fs, f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfs
      clear hle htot_le hhom d hfs
      induction fs with
      | nil => simp [mvSos]
      | cons g rest ih =>
          have hg0 : g = 0 := hall g (by simp)
          have hrest0 : mvSos rest = 0 := ih (fun x hx => hall x (List.mem_cons_of_mem g hx))
          change g ^ 2 + mvSos rest = 0
          rw [hg0, hrest0]; ring
    clear hle htot_le hhom hfs
    dsimp only [d]
    induction fs with
    | nil => rcases hne_all with ⟨_, h, _⟩; simp at h
    | cons g rest ih =>
        simp only [List.foldr_cons]
        by_cases hrest : ∃ f ∈ rest, f ≠ 0
        · obtain ⟨f₀, hf₀, hf₀_ne, hf₀_deg⟩ := ih hrest
          by_cases hg_gt : rest.foldr (fun f acc => max f.totalDegree acc) 0 ≤ g.totalDegree
          · by_cases hg0 : g = 0
            · refine ⟨f₀, List.mem_cons_of_mem g hf₀, hf₀_ne, ?_⟩
              rw [hg0, totalDegree_zero] at hg_gt ⊢
              rw [max_eq_right (Nat.zero_le _), hf₀_deg]
            · refine ⟨g, by simp, hg0, (max_eq_left hg_gt).symm⟩
          · refine ⟨f₀, List.mem_cons_of_mem g hf₀, hf₀_ne, ?_⟩
            rw [max_eq_right (le_of_not_ge hg_gt), hf₀_deg]
        · push Not at hrest
          have hg_ne : g ≠ 0 := by
            rcases hne_all with ⟨f, hf, hf_ne⟩
            rcases List.mem_cons.mp hf with rfl | hr
            · exact hf_ne
            · exact absurd (hrest f hr) hf_ne
          have hfold0 : rest.foldr (fun f acc => max f.totalDegree acc) 0 = 0 := by
            clear hg_ne hne_all ih d g
            induction rest with
            | nil => rfl
            | cons x xs ihx =>
                have hx0 : x = 0 := hrest x (by simp)
                have hxs0 := ihx (fun y hy => hrest y (List.mem_cons_of_mem x hy))
                simp only [List.foldr_cons, hx0, totalDegree_zero, hxs0, max_self]
          refine ⟨g, by simp, hg_ne, ?_⟩
          rw [hfold0, max_eq_left (Nat.zero_le _)]
  obtain ⟨f₀, hf₀_mem, hf₀_ne, hf₀_deg⟩ := hex
  have hcomp_f₀_ne : homogeneousComponent d f₀ ≠ 0 := by
    intro h0
    have hsupp_ne : f₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₀_ne
    obtain ⟨m, hm_supp, hm_deg⟩ := Finset.exists_mem_eq_sup' hsupp_ne (fun s => s.sum fun _ e => e)
    have hmd : m.degree = d := by
      have h1 : m.sum (fun _ e => e) = d := by
        rw [← hf₀_deg, MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hsupp_ne]
        exact hm_deg.symm
      exact h1
    have hcoeff : coeff m (homogeneousComponent d f₀) = coeff m f₀ := by
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd]
    rw [h0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm_supp) hcoeff.symm
  -- If `mvSos (fs.map (homogeneousComponent d)) = 0`, then `homogeneousComponent d f₀` vanishes
  -- along `(1, 1/(k + 11))` for every `k : ℕ`, contradicting `hcomp_f₀_ne`!
  have htop_ne : homogeneousComponent (2 * d) (mvSos fs) ≠ 0 := by
    rw [hhom]
    intro hzero
    apply hcomp_f₀_ne
    refine homogeneous_zero_of_vanish_on_ray_s1 (MvPolynomial.homogeneousComponent_isHomogeneous d f₀) ?_
    intro k
    have hev0 : eval ![1, (1 : K) / ((k : K) + 11)] (mvSos (fs.map (homogeneousComponent d))) = 0 := by
      rw [hzero, map_zero]
    exact eval_mvSos_eq_zero_mem _ hev0 _ (List.mem_map.mpr ⟨f₀, hf₀_mem, rfl⟩)
  have htot_eq : (mvSos fs).totalDegree = 2 * d := by
    apply le_antisymm htot_le
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr htop_ne
    have hcoeff := mem_support_iff.mp hm
    rw [MvPolynomial.coeff_homogeneousComponent] at hcoeff
    split_ifs at hcoeff with hdeg
    · have hm_supp : m ∈ (mvSos fs).support := mem_support_iff.mpr hcoeff
      have hle_tot := MvPolynomial.le_totalDegree hm_supp
      have hm_eq : m.sum (fun _ e => e) = 2 * d := hdeg
      omega
    · exact absurd rfl hcoeff
  exact ⟨d, htot_eq, hhom, htop_ne⟩

/-! ## Section 4: Unconditional Infinite-Degree Separation `-1 ∉ M_min` at Size `n ≥ 3` -/

/-- Exact degree and top homogeneous form of each of the 7 principal minors of `pencilAsmall`. -/
private def minorDeg3 : Fin 7 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3

private lemma pencilAsmall_minor_top_form (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let s : MvPolynomial (Fin 2) K := X 0
    let t : MvPolynomial (Fin 2) K := X 1
    let M := pencilAsmall K
    (∀ k : Fin 7, (principalMinor3 M k).totalDegree ≤ minorDeg3 k) ∧
    (homogeneousComponent 1 (principalMinor3 M ⟨0, by omega⟩) = 2 * s + 2 * t) ∧
    (homogeneousComponent 1 (principalMinor3 M ⟨1, by omega⟩) = 2 * s + 2 * t) ∧
    (homogeneousComponent 1 (principalMinor3 M ⟨2, by omega⟩) = 2 * s + 2 * t) ∧
    (homogeneousComponent 2 (principalMinor3 M ⟨3, by omega⟩) = 3 * s ^ 2 + 14 * s * t - 5 * t ^ 2) ∧
    (homogeneousComponent 2 (principalMinor3 M ⟨4, by omega⟩) = 3 * s ^ 2 + 2 * s * t - 5 * t ^ 2) ∧
    (homogeneousComponent 2 (principalMinor3 M ⟨5, by omega⟩) = 3 * s ^ 2 + 2 * s * t - 5 * t ^ 2) ∧
    (homogeneousComponent 3 (principalMinor3 M ⟨6, by omega⟩) = 8 * t ^ 3 - 24 * s * t ^ 2) := by
  intro s t M
  -- Explicit polynomial expansions of all 7 minors:
  have hm0 : principalMinor3 M ⟨0, by omega⟩ = (2 * s + 2 * t) + (-1) := by
    simp [principalMinor3, M, pencilAsmall, s, t]; ring
  have hm1 : principalMinor3 M ⟨1, by omega⟩ = 2 * s + 2 * t := by
    simp [principalMinor3, M, pencilAsmall, s, t]
  have hm2 : principalMinor3 M ⟨2, by omega⟩ = 2 * s + 2 * t := by
    simp [principalMinor3, M, pencilAsmall, s, t]
  have hm3 : principalMinor3 M ⟨3, by omega⟩ = (3 * s ^ 2 + 14 * s * t - 5 * t ^ 2) + (-2 * s - 2 * t) := by
    simp [principalMinor3, M, pencilAsmall, s, t]; ring
  have hm4 : principalMinor3 M ⟨4, by omega⟩ = (3 * s ^ 2 + 2 * s * t - 5 * t ^ 2) + (-2 * s - 2 * t) := by
    simp [principalMinor3, M, pencilAsmall, s, t]; ring
  have hm5 : principalMinor3 M ⟨5, by omega⟩ = 3 * s ^ 2 + 2 * s * t - 5 * t ^ 2 := by
    simp [principalMinor3, M, pencilAsmall, s, t]; ring
  have hm6 : principalMinor3 M ⟨6, by omega⟩ =
      (8 * t ^ 3 - 24 * s * t ^ 2) + (-3 * s ^ 2 - 2 * s * t + 5 * t ^ 2) := by
    simp [principalMinor3, Matrix.det_fin_three, M, pencilAsmall, s, t]; ring
  have hhom_s : s.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 0
  have hhom_t : t.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 1
  have h1_lin : (2 * s + 2 * t).IsHomogeneous 1 := by
    have h2s : (2 * s).IsHomogeneous 1 := by
      have : (2 * s : MvPolynomial (Fin 2) K) = C 2 * s := by rw [map_ofNat]
      rw [this]; simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (2 : K)).mul hhom_s
    have h2t : (2 * t).IsHomogeneous 1 := by
      have : (2 * t : MvPolynomial (Fin 2) K) = C 2 * t := by rw [map_ofNat]
      rw [this]; simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (2 : K)).mul hhom_t
    exact h2s.add h2t
  have h1_neg : (-2 * s - 2 * t).IsHomogeneous 1 := by
    have : -2 * s - 2 * t = -(2 * s + 2 * t) := by ring
    rw [this]; exact h1_lin.neg
  have h0_c : (-1 : MvPolynomial (Fin 2) K).IsHomogeneous 0 := by
    simpa using MvPolynomial.isHomogeneous_C (Fin 2) (-1 : K)
  have h2_q : ∀ (a b c : K), (C a * s ^ 2 + C b * s * t + C c * t ^ 2).IsHomogeneous 2 := by
    intro a b c
    have hs2 : (s ^ 2).IsHomogeneous 2 := by simpa using hhom_s.pow 2
    have hst : (s * t).IsHomogeneous 2 := by simpa using hhom_s.mul hhom_t
    have ht2 : (t ^ 2).IsHomogeneous 2 := by simpa using hhom_t.pow 2
    have h1 : (C a * s ^ 2).IsHomogeneous 2 := by simpa using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul hs2
    have h2 : (C b * s * t).IsHomogeneous 2 := by
      rw [mul_assoc]; simpa using (MvPolynomial.isHomogeneous_C (Fin 2) b).mul hst
    have h3 : (C c * t ^ 2).IsHomogeneous 2 := by simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul ht2
    exact (h1.add h2).add h3
  have h2_3 : (3 * s ^ 2 + 14 * s * t - 5 * t ^ 2).IsHomogeneous 2 := by
    have : 3 * s ^ 2 + 14 * s * t - 5 * t ^ 2 = C 3 * s ^ 2 + C 14 * s * t + C (-5) * t ^ 2 := by
      simp [map_neg, map_ofNat]; ring
    rw [this]; exact h2_q 3 14 (-5)
  have h2_4 : (3 * s ^ 2 + 2 * s * t - 5 * t ^ 2).IsHomogeneous 2 := by
    have : 3 * s ^ 2 + 2 * s * t - 5 * t ^ 2 = C 3 * s ^ 2 + C 2 * s * t + C (-5) * t ^ 2 := by
      simp [map_neg, map_ofNat]; ring
    rw [this]; exact h2_q 3 2 (-5)
  have h2_6low : (-3 * s ^ 2 - 2 * s * t + 5 * t ^ 2).IsHomogeneous 2 := by
    have : -3 * s ^ 2 - 2 * s * t + 5 * t ^ 2 = -(3 * s ^ 2 + 2 * s * t - 5 * t ^ 2) := by ring
    rw [this]; exact h2_4.neg
  have h3_6 : (8 * t ^ 3 - 24 * s * t ^ 2).IsHomogeneous 3 := by
    have ht3 : (t ^ 3).IsHomogeneous 3 := by simpa using hhom_t.pow 3
    have hst2 : (s * t ^ 2).IsHomogeneous 3 := by simpa using hhom_s.mul (hhom_t.pow 2)
    have h1 : (C (8 : K) * t ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (8 : K)).mul ht3
    have h2 : (C (-24 : K) * (s * t ^ 2)).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (-24 : K)).mul hst2
    have heq : 8 * t ^ 3 - 24 * s * t ^ 2 = C (8 : K) * t ^ 3 + C (-24 : K) * (s * t ^ 2) := by
      simp [map_neg, map_ofNat]; ring
    rw [heq]; exact h1.add h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · change (principalMinor3 M ⟨0, by omega⟩).totalDegree ≤ 1
      rw [hm0]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1_lin.totalDegree_le (le_trans h0_c.totalDegree_le (by omega)))
    · change (principalMinor3 M ⟨1, by omega⟩).totalDegree ≤ 1
      rw [hm1]; exact h1_lin.totalDegree_le
    · change (principalMinor3 M ⟨2, by omega⟩).totalDegree ≤ 1
      rw [hm2]; exact h1_lin.totalDegree_le
    · change (principalMinor3 M ⟨3, by omega⟩).totalDegree ≤ 2
      rw [hm3]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h2_3.totalDegree_le (le_trans h1_neg.totalDegree_le (by omega)))
    · change (principalMinor3 M ⟨4, by omega⟩).totalDegree ≤ 2
      rw [hm4]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h2_4.totalDegree_le (le_trans h1_neg.totalDegree_le (by omega)))
    · change (principalMinor3 M ⟨5, by omega⟩).totalDegree ≤ 2
      rw [hm5]; exact h2_4.totalDegree_le
    · change (principalMinor3 M ⟨6, by omega⟩).totalDegree ≤ 3
      rw [hm6]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h3_6.totalDegree_le (le_trans h2_6low.totalDegree_le (by omega)))
  · rw [hm0, map_add, isHomogeneous_homogeneousComponent_self h1_lin, isHomogeneous_homogeneousComponent_eq_zero h0_c (by omega), add_zero]
  · rw [hm1, isHomogeneous_homogeneousComponent_self h1_lin]
  · rw [hm2, isHomogeneous_homogeneousComponent_self h1_lin]
  · rw [hm3, map_add, isHomogeneous_homogeneousComponent_self h2_3, isHomogeneous_homogeneousComponent_eq_zero h1_neg (by omega), add_zero]
  · rw [hm4, map_add, isHomogeneous_homogeneousComponent_self h2_4, isHomogeneous_homogeneousComponent_eq_zero h1_neg (by omega), add_zero]
  · rw [hm5, isHomogeneous_homogeneousComponent_self h2_4]
  · rw [hm6, map_add, isHomogeneous_homogeneousComponent_self h3_6, isHomogeneous_homogeneousComponent_eq_zero h2_6low (by omega), add_zero]

/-- ** H1a Main Theorem (2-Variable Size-3 Infinite-Degree Separation Over Every Ordered Field `K`):**
`-1 ∉ M_min(A_small)` over EVERY linearly ordered field `K`, at ALL degrees simultaneously. -/
theorem size3_small_not_in_mmin
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ InMmin3 (pencilAsmall K) (-1 : MvPolynomial (Fin 2) K) := by
  rintro ⟨s0, s, heq⟩
  obtain ⟨hdeg_m, htop0, htop1, htop2, htop3, htop4, htop5, htop6⟩ := pencilAsmall_minor_top_form K
  -- Collect the exact total degree of each nonzero summand:
  -- summand 0 is `mvSos s0` (even degree), summand `k` is `mvSos (s k) * principalMinor3 M k`
  -- of degree `2 * d_k + minorDeg3 k`.
  let deg0 : ℕ := (mvSos s0).totalDegree
  let degK : Fin 7 → ℕ := fun k => if mvSos (s k) = 0 then 0 else (mvSos (s k)).totalDegree + minorDeg3 k
  let D : ℕ := max deg0 (Finset.univ.sup degK)
  have hD0 : deg0 ≤ D := le_max_left _ _
  have hDK : ∀ k : Fin 7, degK k ≤ D := fun k => le_trans (Finset.le_sup (f := degK) (Finset.mem_univ k)) (le_max_right _ _)
  -- First rule out D = 0: then every `s k` has `mvSos (s k) = 0`, leaving `-1 = mvSos s0`, impossible!
  by_cases hDzero : D = 0
  · have hsk0 : ∀ k : Fin 7, mvSos (s k) = 0 := by
      intro k
      by_contra hne
      have hle := hDK k
      simp only [degK, if_neg hne] at hle
      have hmd : 1 ≤ minorDeg3 k := by fin_cases k <;> simp [minorDeg3]
      omega
    have hsum0 : (∑ k : Fin 7, mvSos (s k) * principalMinor3 (pencilAsmall K) k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hsk0 k, zero_mul]
    rw [hsum0, add_zero] at heq
    have hev := congrArg (eval ![0, 0]) heq
    simp only [map_neg, map_one] at hev
    linarith [eval_mvSos_nonneg (![0, 0] : Fin 2 → K) s0]
  -- Now D ≥ 1, so `homogeneousComponent D (-1) = 0`.
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hDzero
  have hcomp_lhs : homogeneousComponent D (-1 : MvPolynomial (Fin 2) K) = 0 := by
    have h0 : (-1 : MvPolynomial (Fin 2) K).IsHomogeneous 0 := by
      simpa using MvPolynomial.isHomogeneous_C (Fin 2) (-1 : K)
    exact isHomogeneous_homogeneousComponent_eq_zero h0 (by omega)
  have hcomp_rhs : homogeneousComponent D (mvSos s0) +
      ∑ k : Fin 7, homogeneousComponent D (mvSos (s k) * principalMinor3 (pencilAsmall K) k) = 0 := by
    have h := congrArg (homogeneousComponent D) heq
    rw [hcomp_lhs, map_add, map_sum] at h
    exact h.symm
  -- For each term `k`, describe its degree-D homogeneous component.
  have hterm_comp : ∀ k : Fin 7,
      ∃ (gs : List (MvPolynomial (Fin 2) K)),
        homogeneousComponent D (mvSos (s k) * principalMinor3 (pencilAsmall K) k) =
          mvSos gs * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k) ∧
        (mvSos (s k) ≠ 0 → (mvSos (s k)).totalDegree + minorDeg3 k = D → mvSos gs ≠ 0) ∧
        (D % 2 ≠ minorDeg3 k % 2 → mvSos gs = 0) := by
    intro k
    by_cases hsk : mvSos (s k) = 0
    · refine ⟨[], ?_, fun h => absurd hsk h, fun _ => by simp [mvSos]⟩
      rw [hsk, zero_mul, map_zero]
      simp [mvSos]
    · obtain ⟨dk, hdk_deg, hdk_hom, hdk_ne⟩ := mvSos_top_ne_zero hsk
      have hle_k : 2 * dk + minorDeg3 k ≤ D := by
        have := hDK k; simp only [degK, if_neg hsk, hdk_deg] at this; exact this
      by_cases heqD : 2 * dk + minorDeg3 k = D
      · refine ⟨(s k).map (homogeneousComponent dk), ?_, ?_, ?_⟩
        · rw [← heqD, homogeneousComponent_mul_top _ _ (2 * dk) (minorDeg3 k) (le_of_eq hdk_deg) (hdeg_m k), hdk_hom]
        · intro _ _; rwa [← hdk_hom]
        · intro hpar; omega
      · have hlt : (mvSos (s k) * principalMinor3 (pencilAsmall K) k).totalDegree < D := by
          have hmul := MvPolynomial.totalDegree_mul (mvSos (s k)) (principalMinor3 (pencilAsmall K) k)
          have := hdeg_m k
          omega
        refine ⟨[], ?_, fun _ heq' => by omega, fun _ => by simp [mvSos]⟩
        change homogeneousComponent D (mvSos (s k) * principalMinor3 (pencilAsmall K) k) =
          0 * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k)
        rw [zero_mul]
        exact MvPolynomial.homogeneousComponent_eq_zero' D _ (fun m hm => by
          have hle_m := MvPolynomial.le_totalDegree hm
          have hdeg_eq : m.degree = m.sum (fun _ e => e) := rfl
          omega)
  -- Similarly for `mvSos s0`:
  have hterm0 : ∃ (gs0 : List (MvPolynomial (Fin 2) K)),
      homogeneousComponent D (mvSos s0) = mvSos gs0 ∧
      (mvSos s0 ≠ 0 → (mvSos s0).totalDegree = D → mvSos gs0 ≠ 0) ∧
      (D % 2 ≠ 0 → mvSos gs0 = 0) := by
    by_cases hs0 : mvSos s0 = 0
    · refine ⟨[], ?_, fun h => absurd hs0 h, fun _ => by simp [mvSos]⟩
      rw [hs0, map_zero]; simp [mvSos]
    · obtain ⟨d0, hd0_deg, hd0_hom, hd0_ne⟩ := mvSos_top_ne_zero hs0
      by_cases heqD : 2 * d0 = D
      · refine ⟨s0.map (homogeneousComponent d0), ?_, ?_, fun hpar => by omega⟩
        · rw [← heqD, hd0_hom]
        · intro _ _; rwa [← hd0_hom]
      · refine ⟨[], ?_, fun _ heq' => by omega, fun _ => by simp [mvSos]⟩
        change homogeneousComponent D (mvSos s0) = 0
        exact MvPolynomial.homogeneousComponent_eq_zero' D _ (fun m hm => by
          have hle_m := MvPolynomial.le_totalDegree hm
          have hdeg_eq : m.degree = m.sum (fun _ e => e) := rfl
          have hlt0 : (mvSos s0).totalDegree < D := by
            have : deg0 ≤ D := hD0
            dsimp only [deg0] at this
            omega
          omega)
  obtain ⟨gs0, hgs0_eq, hgs0_ne, hgs0_par⟩ := hterm0
  choose gs hgs_eq hgs_ne hgs_par using hterm_comp
  -- At least one term achieves degree D!
  have hex_active : mvSos gs0 ≠ 0 ∨ ∃ k : Fin 7, mvSos (gs k) ≠ 0 := by
    by_cases h0 : deg0 = D
    · left
      have hs0_ne : mvSos s0 ≠ 0 := by
        intro hz; simp [deg0, hz] at h0; omega
      exact hgs0_ne hs0_ne h0
    · right
      have hsup : Finset.univ.sup degK = D := by
        have h1 : D = max deg0 (Finset.univ.sup degK) := rfl
        omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 7)))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ degK
      rw [hsup] at hk
      have hsk_ne : mvSos (s k) ≠ 0 := by
        intro hz; simp [degK, hz] at hk; omega
      have hdeg_eq : (mvSos (s k)).totalDegree + minorDeg3 k = D := by
        simp [degK, hsk_ne] at hk; exact hk.symm
      exact ⟨k, hgs_ne k hsk_ne hdeg_eq⟩
  -- Rewrite `hcomp_rhs` in terms of `gs0` and `gs k`.
  have hsum_zero : mvSos gs0 +
      ∑ k : Fin 7, mvSos (gs k) * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k) = 0 := by
    rw [← hgs0_eq]
    rw [Finset.sum_congr rfl (fun k _ => (hgs_eq k).symm)]
    exact hcomp_rhs
  -- Split by parity of D!
  by_cases hDeven : D % 2 = 0
  · -- Even D: evaluate along `(1, 1 / (n + 11))` where all 2x2 leading forms are strictly positive!
    have hodd_zero : ∀ k : Fin 7, minorDeg3 k % 2 = 1 → mvSos (gs k) = 0 :=
      fun k hk => hgs_par k (by omega)
    have hvan : ∀ n : ℕ,
        eval ![1, (1 : K) / ((n : K) + 11)] (mvSos gs0) = 0 ∧
        (∀ k : Fin 7, minorDeg3 k % 2 = 0 → eval ![1, (1 : K) / ((n : K) + 11)] (mvSos (gs k)) = 0) := by
      intro n
      set q : K := (1 : K) / ((n : K) + 11)
      have hq_pos : 0 < q := div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num))
      have hq_lt : q < (1 : K) / 10 := by
        dsimp only [q]
        have hden : (0 : K) < (n : K) + 11 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num)
        rw [div_lt_div_iff₀ hden (by norm_num : (0 : K) < 10)]
        have hn : (0 : K) ≤ (n : K) := Nat.cast_nonneg n
        linarith
      have hev := congrArg (eval ![1, q]) hsum_zero
      rw [map_zero, map_add, map_sum] at hev
      have h3_pos : 0 < eval ![1, q] (homogeneousComponent (minorDeg3 3) (principalMinor3 (pencilAsmall K) 3)) := by
        change 0 < eval ![1, q] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨3, by omega⟩))
        rw [htop3]; simp; nlinarith
      have h4_pos : 0 < eval ![1, q] (homogeneousComponent (minorDeg3 4) (principalMinor3 (pencilAsmall K) 4)) := by
        change 0 < eval ![1, q] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨4, by omega⟩))
        rw [htop4]; simp; nlinarith
      have h5_pos : 0 < eval ![1, q] (homogeneousComponent (minorDeg3 5) (principalMinor3 (pencilAsmall K) 5)) := by
        change 0 < eval ![1, q] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨5, by omega⟩))
        rw [htop5]; simp; nlinarith
      have h0z : mvSos (gs 0) = 0 := hodd_zero 0 (by decide)
      have h1z : mvSos (gs 1) = 0 := hodd_zero 1 (by decide)
      have h2z : mvSos (gs 2) = 0 := hodd_zero 2 (by decide)
      have h6z : mvSos (gs 6) = 0 := hodd_zero 6 (by decide)
      rw [Fin.sum_univ_seven] at hev
      simp only [map_mul, h0z, h1z, h2z, h6z, map_zero, zero_mul, zero_add, add_zero] at hev
      have hnn0 := eval_mvSos_nonneg (![1, q] : Fin 2 → K) gs0
      have hnn3 := eval_mvSos_nonneg (![1, q] : Fin 2 → K) (gs 3)
      have hnn4 := eval_mvSos_nonneg (![1, q] : Fin 2 → K) (gs 4)
      have hnn5 := eval_mvSos_nonneg (![1, q] : Fin 2 → K) (gs 5)
      have h3_nn : 0 ≤ eval ![1, q] (mvSos (gs 3)) * eval ![1, q] (homogeneousComponent (minorDeg3 3) (principalMinor3 (pencilAsmall K) 3)) :=
        mul_nonneg hnn3 h3_pos.le
      have h4_nn : 0 ≤ eval ![1, q] (mvSos (gs 4)) * eval ![1, q] (homogeneousComponent (minorDeg3 4) (principalMinor3 (pencilAsmall K) 4)) :=
        mul_nonneg hnn4 h4_pos.le
      have h5_nn : 0 ≤ eval ![1, q] (mvSos (gs 5)) * eval ![1, q] (homogeneousComponent (minorDeg3 5) (principalMinor3 (pencilAsmall K) 5)) :=
        mul_nonneg hnn5 h5_pos.le
      have hv0 : eval ![1, q] (mvSos gs0) = 0 := by linarith
      have hv3 : eval ![1, q] (mvSos (gs 3)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![1, q] (mvSos (gs 3)) *
          eval ![1, q] (homogeneousComponent (minorDeg3 3) (principalMinor3 (pencilAsmall K) 3)) = 0)).resolve_right h3_pos.ne'
      have hv4 : eval ![1, q] (mvSos (gs 4)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![1, q] (mvSos (gs 4)) *
          eval ![1, q] (homogeneousComponent (minorDeg3 4) (principalMinor3 (pencilAsmall K) 4)) = 0)).resolve_right h4_pos.ne'
      have hv5 : eval ![1, q] (mvSos (gs 5)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![1, q] (mvSos (gs 5)) *
          eval ![1, q] (homogeneousComponent (minorDeg3 5) (principalMinor3 (pencilAsmall K) 5)) = 0)).resolve_right h5_pos.ne'
      refine ⟨hv0, fun k hk => ?_⟩
      fin_cases k
      · simp [minorDeg3] at hk
      · simp [minorDeg3] at hk
      · simp [minorDeg3] at hk
      · exact hv3
      · exact hv4
      · exact hv5
      · simp [minorDeg3] at hk
    -- Every active even term is homogeneous and vanishes on the ray `s = 1`, hence is 0!
    rcases hex_active with h0_ne | ⟨k, hk_ne⟩
    · have h0_hom : (mvSos gs0).IsHomogeneous D := by
        rw [← hgs0_eq]; exact MvPolynomial.homogeneousComponent_isHomogeneous D _
      exact h0_ne (homogeneous_zero_of_vanish_on_ray_s1 h0_hom (fun n => (hvan n).1))
    · have hk_even : minorDeg3 k % 2 = 0 := by
        by_contra hne
        exact hk_ne (hgs_par k (by omega))
      -- `mvSos (gs k)` is homogeneous of degree `D - minorDeg3 k` (wait: check via `hgs_eq`!).
      have hprod_hom : (mvSos (gs k) * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k)).IsHomogeneous D := by
        rw [← hgs_eq k]; exact MvPolynomial.homogeneousComponent_isHomogeneous D _
      have hprod_van : ∀ n : ℕ,
          eval ![1, (1 : K) / ((n : K) + 11)]
            (mvSos (gs k) * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k)) = 0 := by
        intro n
        rw [map_mul, (hvan n).2 k hk_even, zero_mul]
      have hprod_zero := homogeneous_zero_of_vanish_on_ray_s1 hprod_hom hprod_van
      have hm_ne : homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k) ≠ 0 := by
        intro hz
        have hev := congrArg (eval ![1, 0]) hz
        rw [map_zero] at hev
        fin_cases k
        · simp [minorDeg3] at hk_even
        · simp [minorDeg3] at hk_even
        · simp [minorDeg3] at hk_even
        · change eval ![1, 0] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨3, by omega⟩)) = 0 at hev
          rw [htop3] at hev; simp at hev
        · change eval ![1, 0] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨4, by omega⟩)) = 0 at hev
          rw [htop4] at hev; simp at hev
        · change eval ![1, 0] (homogeneousComponent 2 (principalMinor3 (pencilAsmall K) ⟨5, by omega⟩)) = 0 at hev
          rw [htop5] at hev; simp at hev
        · simp [minorDeg3] at hk_even
      exact hk_ne ((mul_eq_zero.mp hprod_zero).resolve_right hm_ne)
  · -- Odd D: evaluate along `(1 / (n + 11), 1)` where all 1x1 and 3x3 leading forms are strictly positive!
    have hDodd : D % 2 = 1 := by omega
    have h0z : mvSos gs0 = 0 := hgs0_par (by omega)
    have heven_zero : ∀ k : Fin 7, minorDeg3 k % 2 = 0 → mvSos (gs k) = 0 :=
      fun k hk => hgs_par k (by omega)
    have hvan : ∀ n : ℕ, ∀ k : Fin 7, minorDeg3 k % 2 = 1 →
        eval ![(1 : K) / ((n : K) + 11), 1] (mvSos (gs k)) = 0 := by
      intro n
      set q : K := (1 : K) / ((n : K) + 11)
      have hq_pos : 0 < q := div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num))
      have hq_lt : q < (1 : K) / 10 := by
        dsimp only [q]
        have hden : (0 : K) < (n : K) + 11 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num)
        rw [div_lt_div_iff₀ hden (by norm_num : (0 : K) < 10)]
        have hn : (0 : K) ≤ (n : K) := Nat.cast_nonneg n
        linarith
      have hev := congrArg (eval ![q, 1]) hsum_zero
      rw [map_zero, map_add, map_sum] at hev
      have h0_pos : 0 < eval ![q, 1] (homogeneousComponent (minorDeg3 0) (principalMinor3 (pencilAsmall K) 0)) := by
        change 0 < eval ![q, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨0, by omega⟩))
        rw [htop0]; simp; linarith
      have h1_pos : 0 < eval ![q, 1] (homogeneousComponent (minorDeg3 1) (principalMinor3 (pencilAsmall K) 1)) := by
        change 0 < eval ![q, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨1, by omega⟩))
        rw [htop1]; simp; linarith
      have h2_pos : 0 < eval ![q, 1] (homogeneousComponent (minorDeg3 2) (principalMinor3 (pencilAsmall K) 2)) := by
        change 0 < eval ![q, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨2, by omega⟩))
        rw [htop2]; simp; linarith
      have h6_pos : 0 < eval ![q, 1] (homogeneousComponent (minorDeg3 6) (principalMinor3 (pencilAsmall K) 6)) := by
        change 0 < eval ![q, 1] (homogeneousComponent 3 (principalMinor3 (pencilAsmall K) ⟨6, by omega⟩))
        rw [htop6]; simp; linarith
      have h3z : mvSos (gs 3) = 0 := heven_zero 3 (by decide)
      have h4z : mvSos (gs 4) = 0 := heven_zero 4 (by decide)
      have h5z : mvSos (gs 5) = 0 := heven_zero 5 (by decide)
      rw [Fin.sum_univ_seven] at hev
      simp only [map_mul, h0z, h3z, h4z, h5z, map_zero, zero_mul, zero_add, add_zero] at hev
      have hnn0 := eval_mvSos_nonneg (![q, 1] : Fin 2 → K) (gs 0)
      have hnn1 := eval_mvSos_nonneg (![q, 1] : Fin 2 → K) (gs 1)
      have hnn2 := eval_mvSos_nonneg (![q, 1] : Fin 2 → K) (gs 2)
      have hnn6 := eval_mvSos_nonneg (![q, 1] : Fin 2 → K) (gs 6)
      have h0_nn : 0 ≤ eval ![q, 1] (mvSos (gs 0)) * eval ![q, 1] (homogeneousComponent (minorDeg3 0) (principalMinor3 (pencilAsmall K) 0)) :=
        mul_nonneg hnn0 h0_pos.le
      have h1_nn : 0 ≤ eval ![q, 1] (mvSos (gs 1)) * eval ![q, 1] (homogeneousComponent (minorDeg3 1) (principalMinor3 (pencilAsmall K) 1)) :=
        mul_nonneg hnn1 h1_pos.le
      have h2_nn : 0 ≤ eval ![q, 1] (mvSos (gs 2)) * eval ![q, 1] (homogeneousComponent (minorDeg3 2) (principalMinor3 (pencilAsmall K) 2)) :=
        mul_nonneg hnn2 h2_pos.le
      have h6_nn : 0 ≤ eval ![q, 1] (mvSos (gs 6)) * eval ![q, 1] (homogeneousComponent (minorDeg3 6) (principalMinor3 (pencilAsmall K) 6)) :=
        mul_nonneg hnn6 h6_pos.le
      have hv0 : eval ![q, 1] (mvSos (gs 0)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![q, 1] (mvSos (gs 0)) *
          eval ![q, 1] (homogeneousComponent (minorDeg3 0) (principalMinor3 (pencilAsmall K) 0)) = 0)).resolve_right h0_pos.ne'
      have hv1 : eval ![q, 1] (mvSos (gs 1)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![q, 1] (mvSos (gs 1)) *
          eval ![q, 1] (homogeneousComponent (minorDeg3 1) (principalMinor3 (pencilAsmall K) 1)) = 0)).resolve_right h1_pos.ne'
      have hv2 : eval ![q, 1] (mvSos (gs 2)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![q, 1] (mvSos (gs 2)) *
          eval ![q, 1] (homogeneousComponent (minorDeg3 2) (principalMinor3 (pencilAsmall K) 2)) = 0)).resolve_right h2_pos.ne'
      have hv6 : eval ![q, 1] (mvSos (gs 6)) = 0 :=
        (mul_eq_zero.mp (by linarith : eval ![q, 1] (mvSos (gs 6)) *
          eval ![q, 1] (homogeneousComponent (minorDeg3 6) (principalMinor3 (pencilAsmall K) 6)) = 0)).resolve_right h6_pos.ne'
      intro k hk
      fin_cases k
      · exact hv0
      · exact hv1
      · exact hv2
      · simp [minorDeg3] at hk
      · simp [minorDeg3] at hk
      · simp [minorDeg3] at hk
      · exact hv6
    rcases hex_active with h0_ne | ⟨k, hk_ne⟩
    · exact h0_ne h0z
    · have hk_odd : minorDeg3 k % 2 = 1 := by
        by_contra hne
        exact hk_ne (hgs_par k (by omega))
      have hprod_hom : (mvSos (gs k) * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k)).IsHomogeneous D := by
        rw [← hgs_eq k]; exact MvPolynomial.homogeneousComponent_isHomogeneous D _
      have hprod_van : ∀ n : ℕ,
          eval ![(1 : K) / ((n : K) + 11), 1]
            (mvSos (gs k) * homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k)) = 0 := by
        intro n
        rw [map_mul, hvan n k hk_odd, zero_mul]
      have hprod_zero := homogeneous_zero_of_vanish_on_ray_t1 hprod_hom hprod_van
      have hm_ne : homogeneousComponent (minorDeg3 k) (principalMinor3 (pencilAsmall K) k) ≠ 0 := by
        intro hz
        have hev := congrArg (eval ![0, 1]) hz
        rw [map_zero] at hev
        fin_cases k
        · change eval ![0, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨0, by omega⟩)) = 0 at hev
          rw [htop0] at hev; simp at hev
        · change eval ![0, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨1, by omega⟩)) = 0 at hev
          rw [htop1] at hev; simp at hev
        · change eval ![0, 1] (homogeneousComponent 1 (principalMinor3 (pencilAsmall K) ⟨2, by omega⟩)) = 0 at hev
          rw [htop2] at hev; simp at hev
        · simp [minorDeg3] at hk_odd
        · simp [minorDeg3] at hk_odd
        · simp [minorDeg3] at hk_odd
        · change eval ![0, 1] (homogeneousComponent 3 (principalMinor3 (pencilAsmall K) ⟨6, by omega⟩)) = 0 at hev
          rw [htop6] at hev; simp at hev
      exact hk_ne ((mul_eq_zero.mp hprod_zero).resolve_right hm_ne)

/-- ** H1a Corollary (5-Variable Pencil Separation by Exact Pullback):**
`-1 ∉ M_min(pencilA5 K)` over EVERY linearly ordered field `K`, obtained immediately by
pulling back along the ring homomorphism `pullback5to2 : K[a,b,c,d,e] →+* K[s,t]`. -/
theorem size3_full_not_in_mmin
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ InMmin3 (pencilA5 K) (-1 : MvPolynomial (Fin 5) K) := by
  rintro ⟨s0, s, heq⟩
  apply size3_small_not_in_mmin (K := K)
  refine ⟨s0.map (pullback5to2 K), fun k => (s k).map (pullback5to2 K), ?_⟩
  have h := congrArg (pullback5to2 K) heq
  rw [map_neg, map_one, map_add, map_mvSos, map_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mvSos]
  congr 1
  fin_cases k <;>
    simp only [principalMinor3, Matrix.det_fin_three, map_sub, map_add, map_mul,
      pullback5to2_pencilA5]

/-- The `(3 + k) × (3 + k)` block-diagonal padded pencil `diag(A_small, I_k)` indexed by `Fin 3 ⊕ Fin k`. -/
noncomputable def paddedPencilAsmall (K : Type*) [CommRing K] (k : ℕ) :
    Matrix (Fin 3 ⊕ Fin k) (Fin 3 ⊕ Fin k) (MvPolynomial (Fin 2) K) :=
  Matrix.fromBlocks (pencilAsmall K) 0 0 1

/-- Principal minor `det(M|_{S × S})` indexed by an arbitrary subset `S` of row/column indices. -/
noncomputable def principalMinorOf {ι R : Type*} [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) : R :=
  (M.submatrix ((↑) : S → ι) ((↑) : S → ι)).det

/-- Projection of a subset `S ⊆ Fin 3 ⊕ Fin k` onto its `Fin 3` coordinates. -/
def projFin3 {k : ℕ} (S : Finset (Fin 3 ⊕ Fin k)) : Finset (Fin 3) :=
  Finset.univ.filter (fun i : Fin 3 => Sum.inl i ∈ S)

private lemma paddedPencilAsmall_principalMinor_eq
    {K : Type*} [CommRing K] (k : ℕ) (S : Finset (Fin 3 ⊕ Fin k)) :
    principalMinorOf (paddedPencilAsmall K k) S =
      principalMinorOf (pencilAsmall K) (projFin3 S) := by
  let S3 : Finset (Fin 3) := projFin3 S
  let Sk : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => Sum.inr j ∈ S)
  let e : S3 ⊕ Sk ≃ S :=
    { toFun := fun
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, (Finset.mem_filter.mp hi).2⟩
        | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, (Finset.mem_filter.mp hj).2⟩
      invFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | Sum.inl i, hx => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩⟩
        | Sum.inr j, hx => Sum.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩⟩
      left_inv := fun
        | Sum.inl ⟨_, _⟩ => rfl
        | Sum.inr ⟨_, _⟩ => rfl
      right_inv := fun ⟨x, _⟩ => by cases x <;> rfl }
  unfold principalMinorOf
  rw [← Matrix.det_reindex_self e.symm]
  have hmat :
      Matrix.reindex e.symm e.symm ((paddedPencilAsmall K k).submatrix ((↑) : S → _) ((↑) : S → _)) =
      Matrix.fromBlocks
        ((pencilAsmall K).submatrix ((↑) : S3 → _) ((↑) : S3 → _))
        0 0 (1 : Matrix Sk Sk (MvPolynomial (Fin 2) K)) := by
    refine Matrix.ext fun r c => ?_
    cases r with
    | inl r3 =>
        rcases r3 with ⟨r3, hr3⟩
        cases c with
        | inl c3 =>
            rcases c3 with ⟨c3, hc3⟩
            simp [Matrix.reindex_apply, e, paddedPencilAsmall]
        | inr ck =>
            rcases ck with ⟨ck, hck⟩
            simp [Matrix.reindex_apply, e, paddedPencilAsmall]
    | inr rk =>
        rcases rk with ⟨rk, hrk⟩
        cases c with
        | inl c3 =>
            rcases c3 with ⟨c3, hc3⟩
            simp [Matrix.reindex_apply, e, paddedPencilAsmall]
        | inr ck =>
            rcases ck with ⟨ck, hck⟩
            simp [Matrix.reindex_apply, e, paddedPencilAsmall, Matrix.one_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def fin3MinorSet : Fin 7 → Finset (Fin 3) :=
  ![{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ]

private lemma fin3MinorSet_injective : Function.Injective fin3MinorSet := by
  intro a b hab
  revert a b hab
  decide

private lemma univ_finset_fin3_eq :
    (Finset.univ : Finset (Finset (Fin 3))) =
      insert ∅ (Finset.univ.image fin3MinorSet) := by
  decide

private lemma empty_notMem_image_fin3MinorSet :
    (∅ : Finset (Fin 3)) ∉ Finset.univ.image fin3MinorSet := by
  decide

private lemma principalMinorOf_fin3_eq_minor3 {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (idx : Fin 7) :
    principalMinorOf M (fin3MinorSet idx) = principalMinor3 M idx := by
  have hdet1 : ∀ (a : Fin 3), principalMinorOf M {a} = M a a := by
    intro a
    unfold principalMinorOf
    let e : Fin 1 ≃ ({a} : Finset (Fin 3)) :=
      { toFun := fun _ => ⟨a, Finset.mem_singleton_self a⟩
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_one]
    rfl
  have hdet2 : ∀ (a b : Fin 3), a ≠ b →
      principalMinorOf M {a, b} = M a a * M b b - M a b * M b a := by
    intro a b hab
    unfold principalMinorOf
    let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
      { toFun := fun i =>
          if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
        invFun := fun ⟨x, _⟩ => if x = a then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [hab.symm]
        right_inv := fun ⟨x, hx⟩ => by
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · simp
          · have hxb' := Finset.mem_singleton.mp hxb
            subst hxb'; simp [hab.symm] }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
    simp [Matrix.reindex_apply, e]
  have hdet3 : principalMinorOf M Finset.univ = M.det := by
    unfold principalMinorOf
    let e : Fin 3 ≃ (Finset.univ : Finset (Fin 3)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := fun x => x.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
  fin_cases idx
  · exact hdet1 0
  · exact hdet1 1
  · exact hdet1 2
  · exact hdet2 0 1 (by decide)
  · exact hdet2 0 2 (by decide)
  · exact hdet2 1 2 (by decide)
  · exact hdet3

/-- **Padding to Every Matrix Size `n = 3 + k ≥ 3` (`diag(A_small, I_k)`):**
Over EVERY linearly ordered field `K` and EVERY `k : ℕ`, NO finite sum of
SOS-weighted principal minors of the `(3 + k) × (3 + k)` block-diagonal matrix
`paddedPencilAsmall K k = diag(A_small, I_k)` (ranging over ALL `2^(3 + k)`
principal submatrices `S : Finset (Fin 3 ⊕ Fin k)`) can equal `-1`. -/
theorem padded_size_ge3_not_in_mmin
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) (s : Finset (Fin 3 ⊕ Fin k) → List (MvPolynomial (Fin 2) K)) :
    (-1 : MvPolynomial (Fin 2) K) ≠
      ∑ S : Finset (Fin 3 ⊕ Fin k),
        mvSos (s S) * principalMinorOf (paddedPencilAsmall K k) S := by
  intro heq
  apply size3_small_not_in_mmin (K := K)
  have hfinset_sos : ∀ (T : Finset (Finset (Fin 3 ⊕ Fin k)))
      (f : Finset (Fin 3 ⊕ Fin k) → List (MvPolynomial (Fin 2) K)),
      ∃ L : List (MvPolynomial (Fin 2) K), mvSos L = ∑ a ∈ T, mvSos (f a) := by
    intro T f
    classical
    induction T using Finset.induction with
    | empty => exact ⟨[], by simp [mvSos]⟩
    | insert a T' ha ih =>
        obtain ⟨L, hL⟩ := ih
        refine ⟨f a ++ L, ?_⟩
        rw [Finset.sum_insert ha, ← hL]
        simp [mvSos]
  -- Group all subsets `S : Finset (Fin 3 ⊕ Fin k)` by their `Fin 3` projection `S3 = projFin3 S`.
  have hgroup :
      (∑ S : Finset (Fin 3 ⊕ Fin k),
        mvSos (s S) * principalMinorOf (paddedPencilAsmall K k) S) =
      ∑ S3 : Finset (Fin 3),
        (∑ S ∈ Finset.univ.filter (fun S => projFin3 S = S3), mvSos (s S)) *
          principalMinorOf (pencilAsmall K) S3 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun S : Finset (Fin 3 ⊕ Fin k) => projFin3 S) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S3 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [paddedPencilAsmall_principalMinor_eq, (Finset.mem_filter.mp hS).2]
  rw [hgroup] at heq
  obtain ⟨s0, hs0⟩ := hfinset_sos
    (Finset.univ.filter (fun S : Finset (Fin 3 ⊕ Fin k) => projFin3 S = ∅)) s
  have hfib7 : ∀ idx : Fin 7, ∃ L : List (MvPolynomial (Fin 2) K),
      mvSos L =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3 ⊕ Fin k) => projFin3 S = fin3MinorSet idx),
          mvSos (s S) :=
    fun idx => hfinset_sos _ s
  choose s7 hs7 using hfib7
  have hsplit :
      (∑ S3 : Finset (Fin 3),
        (∑ S ∈ Finset.univ.filter (fun S => projFin3 S = S3), mvSos (s S)) *
          principalMinorOf (pencilAsmall K) S3) =
      mvSos s0 + ∑ idx : Fin 7, mvSos (s7 idx) * principalMinor3 (pencilAsmall K) idx := by
    rw [univ_finset_fin3_eq, Finset.sum_insert empty_notMem_image_fin3MinorSet,
      Finset.sum_image (fun a _ b _ h => fin3MinorSet_injective h)]
    have h0 :
        (∑ S ∈ Finset.univ.filter (fun S => projFin3 S = ∅), mvSos (s S)) *
          principalMinorOf (pencilAsmall K) ∅ = mvSos s0 := by
      have hempty_det : principalMinorOf (pencilAsmall K) ∅ = 1 := Matrix.det_isEmpty
      rw [← hs0, hempty_det, mul_one]
    have h7 :
        (∑ idx : Fin 7,
          (∑ S ∈ Finset.univ.filter (fun S => projFin3 S = fin3MinorSet idx), mvSos (s S)) *
            principalMinorOf (pencilAsmall K) (fin3MinorSet idx)) =
        ∑ idx : Fin 7, mvSos (s7 idx) * principalMinor3 (pencilAsmall K) idx := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← hs7 idx, principalMinorOf_fin3_eq_minor3]
    rw [h0, h7]
  rw [hsplit] at heq
  exact ⟨s0, s7, heq⟩

/-! ## Section 5: Universal Size-2 Strong-Separator Identity `(LMI-2)` (Threshold `n_0 = 3`) -/

/-- ** H1b `(LMI-2)` Universal Size-2 Strong-Separator Ring Identity:**
Over EVERY commutative ring `R`, whenever `u x + 2 v y + w z = -1`, we have:
```
-1 = (u x - w z)^2 + 4 u w (x z - y^2) + 4 (u w - v^2) y^2 + 2 u x + 2 w z.
``` -/
theorem size2_strong_separator_ring_identity {R : Type*} [CommRing R]
    (x y z u v w : R) (hsep : u * x + 2 * v * y + w * z = -1) :
    (u * x - w * z) ^ 2 + 4 * u * w * (x * z - y ^ 2) +
      4 * (u * w - v ^ 2) * y ^ 2 + 2 * u * x + 2 * w * z = -1 := by
  have hid :
      (u * x - w * z) ^ 2 + 4 * u * w * (x * z - y ^ 2) +
        4 * (u * w - v ^ 2) * y ^ 2 + 2 * u * x + 2 * w * z + 1 =
      (u * x + 2 * v * y + w * z + 1) * (2 * u * x + 2 * w * z + 1 - (u * x + 2 * v * y + w * z)) := by
    ring
  rw [hsep] at hid
  have h0 : (-1 : R) + 1 = 0 := by ring
  rw [h0, zero_mul] at hid
  calc (u * x - w * z) ^ 2 + 4 * u * w * (x * z - y ^ 2) +
        4 * (u * w - v ^ 2) * y ^ 2 + 2 * u * x + 2 * w * z
      = ((u * x - w * z) ^ 2 + 4 * u * w * (x * z - y ^ 2) +
          4 * (u * w - v ^ 2) * y ^ 2 + 2 * u * x + 2 * w * z + 1) - 1 := by ring
    _ = 0 - 1 := by rw [hid]
    _ = -1 := by ring

/-- Membership in the all-minor quadratic module `M_min(C)` of a 2×2 polynomial matrix `C`. -/
def InMmin2 {σ K : Type*} [CommRing K]
    (C : Matrix (Fin 2) (Fin 2) (MvPolynomial σ K)) (f : MvPolynomial σ K) : Prop :=
  ∃ (s0 s00 s11 sdet : List (MvPolynomial σ K)),
    f = mvSos s0 + mvSos s00 * C 0 0 + mvSos s11 * C 1 1 + mvSos sdet * C.det

/-- **Machine-Checked Size-2 Constant-Separator `M_min` Membership Theorem (Constant-Separator Threshold `n_0 = 3`):**
For ANY 2×2 symmetric polynomial matrix `C` (`C 0 1 = C 1 0`) over ANY commutative ring `K`
admitting a constant separator `(u, v, w : K)` satisfying
`C u * C 0 0 + 2 * C v * C 0 1 + C w * C 1 1 = -1` whose coefficients `2 u`, `2 w`,
and `4 (u w - v^2)` are finite sums of squares in `K` (automatic for every constant PSD
separator over real closed fields such as `ℝ`, or over `ℚ` via Lagrange's four-square
theorem), we have `-1 ∈ M_min(C)`. For affine pencils `C`, every polynomial square in
the explicit witness has degree `≤ 1`, giving a degree-`≤ 2` certificate. Combined with
`pencilAsmall_matrix_module_refutation` (constant rank-1 separator `u u^T`) and
`size3_small_not_in_mmin`, this establishes the sharp matrix-size threshold `n_0 = 3`
for pencils refuted by constant SOS-entry PSD separators. -/
theorem size2_strong_separator_in_mmin {σ K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial σ K))
    (hsym : M 0 1 = M 1 0)
    (u v w : K)
    (hsep : C u * M 0 0 + 2 * C v * M 0 1 + C w * M 1 1 = -1)
    (au aw ad : List K)
    (hu : (au.map fun a => a ^ 2).sum = 2 * u)
    (hw : (aw.map fun a => a ^ 2).sum = 2 * w)
    (hd : (ad.map fun a => a ^ 2).sum = 4 * (u * w - v ^ 2)) :
    InMmin2 M (-1) := by
  let toP : K →+* MvPolynomial σ K := C
  have hmapC : ∀ (l : List K), mvSos (l.map toP) = toP ((l.map fun a => a ^ 2).sum) := by
    intro l
    induction l with
    | nil => simp [mvSos]
    | cons a rest ih =>
        simp only [mvSos, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
        rw [ih]
  have hmul_const : ∀ (l : List K) (p : MvPolynomial σ K),
      mvSos (l.map fun a => toP a * p) = toP ((l.map fun a => a ^ 2).sum) * p ^ 2 := by
    intro l p
    induction l with
    | nil => simp [mvSos]
    | cons a rest ih =>
        simp only [mvSos, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
        rw [ih]; ring
  have hrow_const : ∀ (a : K) (l2 : List K),
      mvSos (l2.map fun b => toP (a * b)) = toP (a ^ 2) * toP ((l2.map fun b => b ^ 2).sum) := by
    intro a l2
    induction l2 with
    | nil => simp [mvSos]
    | cons b bs ihb =>
        simp only [mvSos, List.map_cons, List.sum_cons, map_add, map_mul, map_pow] at ihb ⊢
        rw [ihb]; ring
  have hmul_list : ∀ (l1 l2 : List K),
      ∃ l3 : List (MvPolynomial σ K),
        mvSos l3 = toP ((l1.map fun a => a ^ 2).sum) * toP ((l2.map fun a => a ^ 2).sum) := by
    intro l1 l2
    induction l1 with
    | nil => exact ⟨[], by simp [mvSos]⟩
    | cons a rest ih =>
        obtain ⟨l3, hl3⟩ := ih
        refine ⟨(l2.map fun b => toP (a * b)) ++ l3, ?_⟩
        have happ : mvSos ((l2.map fun b => toP (a * b)) ++ l3) =
            mvSos (l2.map fun b => toP (a * b)) + mvSos l3 := by
          simp [mvSos]
        rw [happ, hrow_const, hl3]
        simp only [List.map_cons, List.sum_cons, map_add]
        ring
  obtain ⟨sdet, hsdet⟩ := hmul_list au aw
  refine ⟨(toP u * M 0 0 - toP w * M 1 1) :: (ad.map fun a => toP a * M 0 1),
    au.map toP, aw.map toP, sdet, ?_⟩
  have hid := size2_strong_separator_ring_identity (M 0 0) (M 0 1) (M 1 1) (toP u) (toP v) (toP w) hsep
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, ← hsym]; ring
  have hs0 : mvSos ((toP u * M 0 0 - toP w * M 1 1) :: (ad.map fun a => toP a * M 0 1)) =
      (toP u * M 0 0 - toP w * M 1 1) ^ 2 + toP (4 * (u * w - v ^ 2)) * M 0 1 ^ 2 := by
    change (toP u * M 0 0 - toP w * M 1 1) ^ 2 + mvSos (ad.map fun a => toP a * M 0 1) = _
    rw [hmul_const, hd]
  rw [hs0, hmapC au, hmapC aw, hu, hw, hsdet, hu, hw, hdet]
  have h4uw : toP (2 * u) * toP (2 * w) = (4 : MvPolynomial σ K) * toP u * toP w := by
    simp only [map_mul, map_ofNat]; ring
  have h4d : toP (4 * (u * w - v ^ 2)) = (4 : MvPolynomial σ K) * (toP u * toP w - toP v ^ 2) := by
    simp only [map_mul, map_sub, map_pow, map_ofNat]
  have h2u : toP (2 * u) = (2 : MvPolynomial σ K) * toP u := by simp only [map_mul, map_ofNat]
  have h2w : toP (2 * w) = (2 : MvPolynomial σ K) * toP w := by simp only [map_mul, map_ofNat]
  rw [h4uw, h4d, h2u, h2w]
  rw [← hid]; ring

end Max.Hypotheses.Lmi.SizeThreeMminSeparation
