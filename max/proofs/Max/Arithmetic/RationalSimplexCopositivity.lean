import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bordered systems for exact simplex copositivity

A symmetric matrix has a simplex minimizer whose positive support has a nonsingular bordered
stationary system. At a stationary point, symmetry forces the multiplier in a bordered kernel
direction to vanish. Moving in that direction reaches a smaller support at the same value.

For rational matrices the nonsingular system has a rational solution. The least value among
feasible rational solutions is therefore the real simplex minimum. Homogeneous normalization
relates this minimum to copositivity on the nonnegative orthant.
-/

namespace Max.RationalSimplexCopositivity

open Matrix Filter
open scoped BigOperators Topology

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [CommRing K]

/-- The quadratic form associated with a matrix. -/
def quadratic (A : Matrix ι ι K) (x : ι → K) : K := x ⬝ᵥ (A *ᵥ x)

/-- The principal submatrix on the coordinates in `S`. -/
def principal (A : Matrix ι ι K) (S : Finset ι) : Matrix S S K :=
  A.submatrix Subtype.val Subtype.val

/-- A vector of support coordinates extended by zero to the ambient coordinates. -/
def zeroExtend [DecidableEq ι] (S : Finset ι) (x : S → K) (i : ι) : K :=
  if hi : i ∈ S then x ⟨i, hi⟩ else 0

/-- The stationary system with the sum constraint as its last row.
The state coordinates are indexed by `some i` and the added coordinate by `none`. -/
def borderedMatrix (A : Matrix ι ι K) : Matrix (Option ι) (Option ι) K
  | some i, some j => A i j
  | some _, none => -1
  | none, some _ => 1
  | none, none => 0

/-- The vector of state coordinates followed by the multiplier. -/
def borderedVector (x : ι → K) (α : K) : Option ι → K
  | some i => x i
  | none => α

@[simp] theorem borderedMatrix_mulVec (A : Matrix ι ι K) (x : ι → K) (α : K) :
    borderedMatrix A *ᵥ borderedVector x α =
      borderedVector (fun i => (A *ᵥ x) i - α) (∑ i, x i) := by
  funext i
  cases i with
  | none => simp [Matrix.mulVec, dotProduct, Fintype.sum_option, borderedMatrix, borderedVector]
  | some i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, borderedMatrix, borderedVector,
      sub_eq_add_neg, add_comm]

theorem solves_bordered_iff (A : Matrix ι ι K) (x : ι → K) (α : K) :
    borderedMatrix A *ᵥ borderedVector x α = borderedVector 0 1 ↔
      A *ᵥ x = (fun _ => α) ∧ ∑ i, x i = 1 := by
  rw [borderedMatrix_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => sub_eq_zero.mp (congrFun h (some i)), congrFun h none⟩
  · rintro ⟨h, hsum⟩
    simp [h, hsum]
    rfl

private theorem sum_zeroExtend_apply [DecidableEq ι] (S : Finset ι) (x : S → K)
    (f : ι → K → K) (hzero : ∀ i, f i 0 = 0) :
    (∑ i, f i (zeroExtend S x i)) = ∑ i : S, f i (x i) := by
  calc
    _ = ∑ i ∈ S, f i (zeroExtend S x i) :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        simp [zeroExtend, hi, hzero])).symm
    _ = ∑ i : S, f i (zeroExtend S x i) := Finset.sum_subtype S (fun _ => Iff.rfl) _
    _ = _ := by simp [zeroExtend]

theorem sum_zeroExtend [DecidableEq ι] (S : Finset ι) (x : S → K) :
    (∑ i, zeroExtend S x i) = ∑ i, x i :=
  sum_zeroExtend_apply S x (fun _ z => z) (fun _ => rfl)

private theorem mulVec_zeroExtend_restrict [DecidableEq ι] (A : Matrix ι ι K)
    (S : Finset ι) (x : S → K) (i : S) :
    (A *ᵥ zeroExtend S x) i = (principal A S *ᵥ x) i :=
  sum_zeroExtend_apply S x (fun j z => A i j * z) (fun _ => mul_zero _)

theorem quadratic_zeroExtend [DecidableEq ι] (A : Matrix ι ι K) (S : Finset ι) (x : S → K) :
    quadratic A (zeroExtend S x) = quadratic (principal A S) x := by
  unfold quadratic dotProduct
  calc
    _ = ∑ i : S, x i * (A *ᵥ zeroExtend S x) i :=
      sum_zeroExtend_apply S x (fun i z => z * (A *ᵥ zeroExtend S x) i) (fun _ => zero_mul _)
    _ = _ := by simp_rw [mulVec_zeroExtend_restrict]

private theorem dotProduct_const (x : ι → K) (a : K) :
    x ⬝ᵥ (fun _ => a) = (∑ i, x i) * a := by
  simp [dotProduct, Finset.sum_mul]

private theorem dotProduct_mulVec_swap {A : Matrix ι ι K} (hA : A.IsSymm) (x y : ι → K) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- A feasible stationary point has quadratic value equal to its multiplier. -/
theorem quadratic_eq_multiplier {A : Matrix ι ι K} {x : ι → K} {α : K}
    (hsol : borderedMatrix A *ᵥ borderedVector x α = borderedVector 0 1) :
    quadratic A x = α := by
  obtain ⟨h, hsum⟩ := (solves_bordered_iff A x α).mp hsol
  simp [quadratic, h, dotProduct_const, hsum]

private theorem mulVec_injective_iff_det_ne_zero {F : Type*} [Field F] [DecidableEq ι]
    (A : Matrix ι ι F) : Function.Injective A.mulVec ↔ A.det ≠ 0 := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

noncomputable section

private theorem reaches_simplex_boundary {x v : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hv : v ≠ 0) (hsum : ∑ i, v i = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x + t • v) i) ∧ ∃ k, (x + t • v) k = 0 := by
  classical
  have hnegative : ∃ i, v i < 0 := by
    by_contra! h
    apply hv
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hsum i (Finset.mem_univ i)
  let negative := Finset.univ.filter (fun i => v i < 0)
  let ratio (i : ι) := x i / -v i
  have hnonempty : negative.Nonempty := by simpa [negative, Finset.Nonempty] using hnegative
  obtain ⟨k, hk, hleast⟩ := negative.exists_min_image ratio hnonempty
  have hvk : v k < 0 := (Finset.mem_filter.mp hk).2
  have ht : 0 < ratio k := div_pos (hx k) (neg_pos.mpr hvk)
  refine ⟨ratio k, ht, ?_, k, ?_⟩
  · intro i
    change 0 ≤ x i + ratio k * v i
    by_cases hvi : v i < 0
    · have h := hleast i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
      have hbound : ratio k * -v i ≤ x i := (le_div_iff₀ (neg_pos.mpr hvi)).mp h
      linarith
    · exact add_nonneg (hx i).le (mul_nonneg ht.le (le_of_not_gt hvi))
  · change x k + ratio k * v k = 0
    have hdiv : ratio k * -v k = x k := div_mul_cancel₀ _ (neg_pos.mpr hvk).ne'
    linarith

private theorem sum_add_smul (x v : ι → ℝ) (t : ℝ) :
    (∑ i, (x + t • v) i) = (∑ i, x i) + t * ∑ i, v i := by
  simp [Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul]

private theorem quadratic_add_smul {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x v : ι → ℝ) (t : ℝ) :
    quadratic A (x + t • v) =
      quadratic A x + (2 * (v ⬝ᵥ (A *ᵥ x))) * t + quadratic A v * t ^ 2 := by
  simp only [quadratic, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_swap hA x v]
  ring

/-- At a positive stationary point, a singular bordered system gives a point with the
same quadratic value on the boundary of the simplex. -/
theorem singular_bordered_reaches_boundary [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {α : ℝ} (hsol : borderedMatrix A *ᵥ borderedVector x α = borderedVector 0 1)
    (hdet : (borderedMatrix A).det = 0) :
    ∃ y ∈ stdSimplex ℝ ι, quadratic A y = quadratic A x ∧ ∃ k, y k = 0 := by
  obtain ⟨hstat, hsum⟩ := (solves_bordered_iff A x α).mp hsol
  have hnot : ¬ Function.Injective (borderedMatrix A).mulVec :=
    fun h => (mulVec_injective_iff_det_ne_zero _).mp h hdet
  obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hnot
  let kernel := p - q
  let v (i : ι) := kernel (some i)
  let β := kernel none
  have hk : borderedVector v β = kernel := by
    funext i
    cases i <;> rfl
  have hker : borderedMatrix A *ᵥ borderedVector v β = 0 := by
    rw [hk, show kernel = p - q from rfl, mulVec_sub, hpq, sub_self]
  rw [borderedMatrix_mulVec] at hker
  have hsum_v : ∑ i, v i = 0 := congrFun hker none
  have hAv : A *ᵥ v = (fun _ => β) :=
    funext fun i => sub_eq_zero.mp (congrFun hker (some i))
  have hβ : β = 0 := by
    calc
      β = x ⬝ᵥ (A *ᵥ v) := by simp [hAv, dotProduct_const, hsum]
      _ = v ⬝ᵥ (A *ᵥ x) := dotProduct_mulVec_swap hA x v
      _ = 0 := by simp [hstat, dotProduct_const, hsum_v]
  have hv : v ≠ 0 := by
    intro hv
    apply hne
    apply sub_eq_zero.mp
    rw [← show kernel = p - q from rfl, ← hk, hv, hβ]
    funext i
    cases i <;> rfl
  have hnull : A *ᵥ v = 0 := by
    rw [hAv, hβ]
    rfl
  obtain ⟨t, _, hpositive, hboundary⟩ := reaches_simplex_boundary hx hv hsum_v
  refine ⟨x + t • v, ⟨hpositive, ?_⟩, ?_, hboundary⟩
  · change (∑ i, (x + t • v) i) = 1
    rw [sum_add_smul, hsum, hsum_v, mul_zero, add_zero]
  · rw [quadratic_add_smul hA, ← dotProduct_mulVec_swap hA x v,
      show quadratic A v = 0 by simp [quadratic, hnull]]
    simp [hnull]

private theorem hasDerivAt_quadratic_line {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => quadratic A (x + t • v)) (2 * (v ⬝ᵥ (A *ᵥ x))) 0 := by
  have hlinear := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (v ⬝ᵥ (A *ᵥ x))))
  have hsquare : HasDerivAt (fun t : ℝ => quadratic A v * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (quadratic A v)
  simpa [quadratic_add_smul hA] using (hlinear.const_add (quadratic A x)).fun_add hsquare

private theorem stationary_along {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1)
    (hmin : IsMinOn (quadratic A) (stdSimplex ℝ ι) x)
    (v : ι → ℝ) (hsum_v : ∑ i, v i = 0) :
    2 * (v ⬝ᵥ (A *ᵥ x)) = 0 := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (x + t • v) i := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun t : ℝ => x i + t * v i) 0 := by fun_prop
    exact hc.preimage_mem_nhds (lt_mem_nhds (by simpa using hx i))
  have hlocal : IsLocalMin (fun t : ℝ => quadratic A (x + t • v)) 0 := by
    refine hnear.mono fun t ht => ?_
    have hmem : x + t • v ∈ stdSimplex ℝ ι := by
      refine ⟨fun i => (ht i).le, ?_⟩
      change (∑ i, (x + t • v) i) = 1
      rw [sum_add_smul, hsum, hsum_v, mul_zero, add_zero]
    simpa using hmin hmem
  exact hlocal.hasDerivAt_eq_zero (hasDerivAt_quadratic_line hA x v)

/-- An interior simplex minimizer solves the bordered stationary system. -/
theorem solves_bordered_of_positive_minimizer {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1)
    (hmin : IsMinOn (quadratic A) (stdSimplex ℝ ι) x) :
    borderedMatrix A *ᵥ borderedVector x (quadratic A x) = borderedVector 0 1 := by
  classical
  have hrow (i j : ι) : (A *ᵥ x) i = (A *ᵥ x) j := by
    let v : ι → ℝ := Pi.single i 1 - Pi.single j 1
    have hsum_v : ∑ k, v k = 0 := by simp [v, Finset.sum_sub_distrib]
    have h := stationary_along hA hx hsum hmin v hsum_v
    simp [v] at h
    linarith
  refine (solves_bordered_iff A x _).mpr ⟨funext fun i => ?_, hsum⟩
  have hsame : A *ᵥ x = fun _ => (A *ᵥ x) i := funext fun j => hrow j i
  calc
    (A *ᵥ x) i = (∑ j, x j) * (A *ᵥ x) i := by rw [hsum, one_mul]
    _ = x ⬝ᵥ (fun _ => (A *ᵥ x) i) := (dotProduct_const x _).symm
    _ = quadratic A x := congrArg (dotProduct x) hsame.symm

private def positiveSupport (x : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => 0 < x i)

@[simp] private theorem mem_positiveSupport {x : ι → ℝ} {i : ι} :
    i ∈ positiveSupport x ↔ 0 < x i := by
  simp [positiveSupport]

private theorem positiveSupport_nonempty {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) :
    (positiveSupport x).Nonempty := by
  have hx_ne : x ≠ 0 := by
    intro h
    have hsum := hx.2
    rw [h] at hsum
    simp at hsum
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
  exact ⟨i, mem_positiveSupport.mpr (lt_of_le_of_ne (hx.1 i) (Ne.symm hi))⟩

private theorem zeroExtend_positiveSupport [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : zeroExtend (positiveSupport x) (fun i => x i) = x := by
  funext i
  by_cases hi : i ∈ positiveSupport x
  · simp [zeroExtend, hi]
  · have hzero : x i = 0 := le_antisymm (le_of_not_gt (mt mem_positiveSupport.mpr hi)) (hx i)
    simp [zeroExtend, hi, hzero]

theorem zeroExtend_mem_stdSimplex [DecidableEq ι] [PartialOrder K]
    {S : Finset ι} {x : S → K} (hx : x ∈ stdSimplex K S) :
    zeroExtend S x ∈ stdSimplex K ι := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S
    · simpa [zeroExtend, hi] using hx.1 ⟨i, hi⟩
    · simp [zeroExtend, hi]
  · exact (sum_zeroExtend S x).trans hx.2

private theorem exists_least_support_minimizer [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ w ∈ stdSimplex ℝ ι, IsMinOn (quadratic A) (stdSimplex ℝ ι) w ∧
      ∀ y ∈ stdSimplex ℝ ι, IsMinOn (quadratic A) (stdSimplex ℝ ι) y →
        (positiveSupport w).card ≤ (positiveSupport y).card := by
  classical
  have hc : Continuous (quadratic A) := by
    unfold quadratic Matrix.mulVec dotProduct
    fun_prop
  have hne : (stdSimplex ℝ ι).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  obtain ⟨w, hw, hmin⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn hne hc.continuousOn
  let P (n : ℕ) := ∃ z ∈ stdSimplex ℝ ι, IsMinOn (quadratic A) (stdSimplex ℝ ι) z ∧
    (positiveSupport z).card = n
  have hP : ∃ n, P n := ⟨_, w, hw, hmin, rfl⟩
  obtain ⟨z, hz, hzmin, hzcard⟩ := Nat.find_spec hP
  refine ⟨z, hz, hzmin, fun y hy hymin => ?_⟩
  rw [hzcard]
  exact Nat.find_min' hP ⟨y, hy, hymin, rfl⟩

/-- Some real simplex minimizer solves a nonsingular bordered system on its positive support. -/
theorem exists_nonsingular_simplex_minimizer [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ (S : Finset ι) (x : S → ℝ), S.Nonempty ∧ (∀ i, 0 < x i) ∧
      (borderedMatrix (principal A S)).det ≠ 0 ∧
      borderedMatrix (principal A S) *ᵥ borderedVector x (quadratic (principal A S) x) =
        borderedVector 0 1 ∧
      IsMinOn (quadratic A) (stdSimplex ℝ ι) (zeroExtend S x) := by
  obtain ⟨w, hw, hmin, hleast⟩ := exists_least_support_minimizer A
  let S := positiveSupport w
  let x (i : S) := w i
  have hx : ∀ i, 0 < x i := fun i => (mem_positiveSupport (x := w)).mp i.property
  have hext : zeroExtend S x = w := zeroExtend_positiveSupport hw.1
  have hsum : ∑ i, x i = 1 := by
    rw [← sum_zeroExtend S x, hext]
    exact hw.2
  have hsmall : IsMinOn (quadratic (principal A S)) (stdSimplex ℝ S) x := by
    intro y hy
    calc
      quadratic (principal A S) x = quadratic A w := by rw [← quadratic_zeroExtend, hext]
      _ ≤ quadratic A (zeroExtend S y) := hmin (zeroExtend_mem_stdSimplex hy)
      _ = quadratic (principal A S) y := quadratic_zeroExtend A S y
  have hsymm : (principal A S).IsSymm := hA.submatrix Subtype.val
  have hsol := solves_bordered_of_positive_minimizer hsymm hx hsum hsmall
  refine ⟨S, x, positiveSupport_nonempty hw, hx, ?_, hsol, hext ▸ hmin⟩
  intro hdet
  obtain ⟨y, hy, hval, k, hk⟩ := singular_bordered_reaches_boundary hsymm hx hsol hdet
  let z := zeroExtend S y
  have hz : z ∈ stdSimplex ℝ ι := zeroExtend_mem_stdSimplex hy
  have hzval : quadratic A z = quadratic A w := by
    rw [← hext, quadratic_zeroExtend, quadratic_zeroExtend]
    exact hval
  have hzmin : IsMinOn (quadratic A) (stdSimplex ℝ ι) z := by
    intro a ha
    rw [hzval]
    exact hmin ha
  have hsub : positiveSupport z ⊆ S := by
    intro i hi
    by_contra hiS
    have hpos := mem_positiveSupport.mp hi
    simp [z, zeroExtend, hiS] at hpos
  have hmissing : (k : ι) ∉ positiveSupport z := by
    rw [mem_positiveSupport]
    simp [z, zeroExtend, k.property, hk]
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨k, k.property, hmissing⟩)
  exact (not_lt_of_ge (hleast z hz hzmin)) hlt

omit [Fintype ι] in
private theorem map_borderedMatrix {L : Type*} [CommRing L] (f : K →+* L)
    (A : Matrix ι ι K) : (borderedMatrix A).map f = borderedMatrix (A.map f) := by
  ext i j
  cases i <;> cases j <;> simp [borderedMatrix]

omit [Fintype ι] in
private theorem map_borderedVector {L : Type*} [CommRing L] (f : K →+* L)
    (x : ι → K) (a : K) :
    (f ∘ borderedVector x a) = borderedVector (f ∘ x) (f a) := by
  funext i
  cases i <;> rfl

private theorem map_mulVec_fun {L : Type*} [CommRing L] (f : K →+* L)
    (A : Matrix ι ι K) (x : ι → K) : (f ∘ (A *ᵥ x)) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec A x i

omit [Fintype ι] in
private theorem cast_zeroExtend [DecidableEq ι] (S : Finset ι) (x : S → ℚ) :
    (fun i => ((zeroExtend S x i : ℚ) : ℝ)) = zeroExtend S (fun i => (x i : ℝ)) := by
  funext i
  by_cases hi : i ∈ S <;> simp [zeroExtend, hi]

theorem cast_quadratic (A : Matrix ι ι ℚ) (x : ι → ℚ) :
    ((quadratic A x : ℚ) : ℝ) = quadratic (A.map (Rat.castHom ℝ)) (fun i => (x i : ℝ)) := by
  change (Rat.castHom ℝ) (x ⬝ᵥ (A *ᵥ x)) = _
  rw [(Rat.castHom ℝ).map_dotProduct, map_mulVec_fun]
  rfl

/-- A feasible rational solution of the nonsingular system for a given support. -/
structure Retained [DecidableEq ι] (A : Matrix ι ι ℚ) (S : Finset ι) where
  weights : S → ℚ
  value : ℚ
  nonsingular : (borderedMatrix (principal A S)).det ≠ 0
  nonnegative : ∀ i, 0 ≤ weights i
  solves : borderedMatrix (principal A S) *ᵥ borderedVector weights value = borderedVector 0 1

namespace Retained

variable [DecidableEq ι] {A : Matrix ι ι ℚ} {S : Finset ι}

/-- The candidate in the original coordinates. -/
def point (c : Retained A S) : ι → ℚ := zeroExtend S c.weights

theorem point_mem (c : Retained A S) : c.point ∈ stdSimplex ℚ ι :=
  zeroExtend_mem_stdSimplex ⟨c.nonnegative, ((solves_bordered_iff _ _ _).mp c.solves).2⟩

theorem point_value (c : Retained A S) : quadratic A c.point = c.value :=
  (quadratic_zeroExtend A S c.weights).trans (quadratic_eq_multiplier c.solves)

theorem real_point_mem (c : Retained A S) : (fun i => (c.point i : ℝ)) ∈ stdSimplex ℝ ι := by
  refine ⟨fun i => Rat.cast_nonneg.mpr (c.point_mem.1 i), ?_⟩
  change (∑ i, (c.point i : ℝ)) = 1
  rw [← Rat.cast_sum, c.point_mem.2, Rat.cast_one]

theorem real_point_value (c : Retained A S) :
    quadratic (A.map (Rat.castHom ℝ)) (fun i => (c.point i : ℝ)) = c.value := by
  rw [← cast_quadratic, c.point_value]

omit [Fintype ι] in
theorem support_nonempty (c : Retained A S) : S.Nonempty := by
  by_contra hn
  have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hsum := (solves_bordered_iff _ _ _).mp c.solves |>.2
  subst S
  simp at hsum

instance : Subsingleton (Retained A S) := ⟨fun c d => by
  have h := (mulVec_injective_iff_det_ne_zero _).mpr c.nonsingular
    (c.solves.trans d.solves.symm)
  have hw : c.weights = d.weights := funext fun i => congrFun h (some i)
  have hv : c.value = d.value := congrFun h none
  cases c
  cases d
  cases hw
  cases hv
  rfl⟩

end Retained

/-- The supports whose bordered systems are checked. -/
def supports (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powerset.erase ∅

@[simp] theorem mem_supports [DecidableEq ι] {S : Finset ι} :
    S ∈ supports ι ↔ S.Nonempty := by
  simp [supports, Finset.nonempty_iff_ne_empty]

theorem card_supports [DecidableEq ι] : (supports ι).card = 2 ^ Fintype.card ι - 1 := by
  rw [supports, Finset.card_erase_of_mem, Finset.card_powerset, Finset.card_univ]
  simp

omit [Fintype ι] in
theorem bordered_system_size (S : Finset ι) : Fintype.card (Option S) = S.card + 1 := by
  simp

theorem bordered_system_size_le (S : Finset ι) :
    Fintype.card (Option S) ≤ Fintype.card ι + 1 := by
  rw [bordered_system_size]
  exact Nat.add_le_add_right (Finset.card_le_univ S) 1

/-- A retained rational candidate with strictly positive weights attains the
real simplex minimum. -/
theorem exists_retained_real_minimizer [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℚ} (hA : A.IsSymm) :
    ∃ (S : Finset ι) (c : Retained A S), (∀ i, 0 < c.weights i) ∧
      IsMinOn (quadratic (A.map (Rat.castHom ℝ))) (stdSimplex ℝ ι)
        (fun i => (c.point i : ℝ)) := by
  let f := Rat.castHom ℝ
  obtain ⟨S, x, _, hx, hdet, hsol, hmin⟩ := exists_nonsingular_simplex_minimizer (hA.map f)
  let B := borderedMatrix (principal A S)
  have hmap : B.map f = borderedMatrix (principal (A.map f) S) :=
    map_borderedMatrix f (principal A S)
  have hdet_Q : B.det ≠ 0 := by
    intro hzero
    apply hdet
    rw [← hmap]
    change (f.mapMatrix B).det = 0
    rw [← f.map_det, hzero, map_zero]
  have hunit : IsUnit B := (B.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hdet_Q)
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (borderedVector 0 1)
  let w (i : S) := u (some i)
  let α := u none
  have hu_eq : borderedVector w α = u := by
    funext i
    cases i <;> rfl
  rw [← hu_eq] at hu
  have hcast : borderedMatrix (principal (A.map f) S) *ᵥ borderedVector (f ∘ w) (f α) =
      borderedVector 0 1 := by
    have h := congrArg (Function.comp f) hu
    have hcast_zero : f ∘ (0 : S → ℚ) = 0 := funext fun _ => map_zero f
    simpa only [map_mulVec_fun, hmap, map_borderedVector, hcast_zero, map_one] using h
  have hsame := (mulVec_injective_iff_det_ne_zero _).mpr hdet (hcast.trans hsol.symm)
  have hw : (fun i : S => (w i : ℝ)) = x := funext fun i => congrFun hsame (some i)
  have hpositive (i : S) : 0 < w i := Rat.cast_pos.mp ((congrFun hw i).symm ▸ hx i)
  let c : Retained A S := ⟨w, α, hdet_Q, fun i => (hpositive i).le, hu⟩
  refine ⟨S, c, hpositive, ?_⟩
  change IsMinOn _ _ (fun i => ((zeroExtend S w i : ℚ) : ℝ))
  rw [cast_zeroExtend, hw]
  exact hmin

/-- Comparing a retained value to all retained values is equivalent to global minimization. -/
theorem Retained.isMinOn_iff_le_all [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℚ}
    (hA : A.IsSymm) {S : Finset ι} (c : Retained A S) :
    IsMinOn (quadratic (A.map (Rat.castHom ℝ))) (stdSimplex ℝ ι)
      (fun i => (c.point i : ℝ)) ↔
      ∀ (T : Finset ι) (d : Retained A T), c.value ≤ d.value := by
  constructor
  · intro h T d
    have hle : quadratic (A.map (Rat.castHom ℝ)) (fun i => (c.point i : ℝ)) ≤
        quadratic (A.map (Rat.castHom ℝ)) (fun i => (d.point i : ℝ)) := h d.real_point_mem
    rw [c.real_point_value, d.real_point_value] at hle
    exact Rat.cast_le.mp hle
  · intro h y hy
    obtain ⟨T, d, _, hd⟩ := exists_retained_real_minimizer hA
    have hle : (c.value : ℝ) ≤ (d.value : ℝ) := Rat.cast_le.mpr (h T d)
    rw [← c.real_point_value, ← d.real_point_value] at hle
    exact hle.trans (hd hy)

/-- Nonnegativity of the quadratic form on the nonnegative orthant. -/
def Copositive (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ quadratic A x

theorem quadratic_smul (A : Matrix ι ι K) (c : K) (x : ι → K) :
    quadratic A (c • x) = c ^ 2 * quadratic A x := by
  simp only [quadratic, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two,
    mul_assoc]

theorem copositive_iff_simplex (A : Matrix ι ι ℝ) :
    Copositive A ↔ ∀ x ∈ stdSimplex ℝ ι, 0 ≤ quadratic A x := by
  constructor
  · exact fun h x hx => h x hx.1
  · intro h x hx
    let s := ∑ i, x i
    by_cases hs : s = 0
    · have hx_zero : x = 0 := by
        funext i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hs i (Finset.mem_univ i)
      simp [hx_zero, quadratic]
    · have hnonneg : 0 ≤ s := Finset.sum_nonneg (fun j _ => hx j)
      let y := s⁻¹ • x
      have hy : y ∈ stdSimplex ℝ ι := by
        refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hnonneg) (hx i), ?_⟩
        change (∑ i, s⁻¹ * x i) = 1
        rw [← Finset.mul_sum, inv_mul_cancel₀ hs]
      have hscale : s • y = x := by simp [y, smul_smul, hs]
      rw [← hscale, quadratic_smul]
      exact mul_nonneg (sq_nonneg _) (h y hy)

/-- The exact bordered-system check is equivalent to real copositivity. -/
theorem copositive_iff_retained_nonnegative [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℚ} (hA : A.IsSymm) :
    Copositive (A.map (Rat.castHom ℝ)) ↔
      ∀ (S : Finset ι) (c : Retained A S), 0 ≤ c.value := by
  rw [copositive_iff_simplex]
  constructor
  · intro h S c
    have hval := h _ c.real_point_mem
    rw [c.real_point_value] at hval
    exact Rat.cast_nonneg.mp hval
  · intro h x hx
    obtain ⟨S, c, _, hc⟩ := exists_retained_real_minimizer hA
    have hval : (0 : ℝ) ≤ c.value := Rat.cast_nonneg.mpr (h S c)
    rw [← c.real_point_value] at hval
    exact hval.trans (hc hx)

/-- Copositivity can be checked by comparing the retained values in the finite support enumeration. -/
theorem copositive_iff_check_supports [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℚ} (hA : A.IsSymm) :
    Copositive (A.map (Rat.castHom ℝ)) ↔
      ∀ (S : Finset ι), S ∈ supports ι → ∀ (c : Retained A S), 0 ≤ c.value := by
  rw [copositive_iff_retained_nonnegative hA]
  exact ⟨fun h S _ c => h S c, fun h S c => h S (mem_supports.mpr c.support_nonempty) c⟩

/-- Failure of copositivity is witnessed by a feasible rational retained point. -/
theorem exists_negative_retained_iff [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℚ} (hA : A.IsSymm) :
    (∃ (S : Finset ι) (c : Retained A S), c.value < 0) ↔
      ¬ Copositive (A.map (Rat.castHom ℝ)) := by
  rw [copositive_iff_retained_nonnegative hA]
  simp only [not_forall, not_le]

end

end Max.RationalSimplexCopositivity
