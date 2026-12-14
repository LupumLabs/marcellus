import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Cutoff
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Tail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Constants
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.EntranceCount
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Matrix.PosDef

/-! Detector counts for forms on a finite-dimensional source space, for `2 ≤ s ≤ n`. If the
dimension is at most `21 n - 31` and the threshold family
`modeCount QB QR (1 - δ) ≤ 48 + 136 a / √δ` holds for `δ ∈ (0,1)`, at most `235 n / s` modes lie
below `1/4`. If in addition coordinates make `QR` the Euclidean sum of squares, hence positive
definite, and `QB` diagonal with nonnegative weights, the trace deficit is at most `357 n / s`
(finite layer cake). Good subspaces give the family; for projection forms
`QB = ‖P_B T ·‖²`, `QR = ‖P_R T ·‖²` with `R = Rp ⊔ span φ ⊇ B`, `Rp ⟂ span φ` resolved in `B`,
cutoff certificates (IMS identity) give good subspaces, and tensor entrance data (channel tail
step and spectral floor) give cutoff certificates: `modeCount_le_235_of_entrance_data`.
Functionals whose common solutions carry entrance data give the good subspace, codimension
proved: `modeCount_le_235_of_entrance_equations`. A `TensorEntranceFrame` supplies the
functionals, gate rows (columns) of the reference coefficients against the eigenvectors of `Ay`
below `τy` (of `Ax` below `τx`), and the data on their solutions:
`modeCount_le_235_of_entrance_frames`. Its premises are the projection forms above on a source
space of dimension at most `21 n - 31`, `2 ≤ s ≤ n`, and for every `δ ∈ (0,1)` a frame with
`entranceCount ≤ 48 + 136 a / √δ`; the `trace_deficit_le_357_of_entrance_*` versions add the
coordinates above. A frame consists of the tensor Gram `Ax ⊗ I + I ⊗ Ay` with
positive-definite factors and no tail-to-low coupling, loads zero on the tails and under the
cutoff for every source, ramps in `[0,1]`, every generator where the cutoff complement is
nonzero in the base, row weights at most `2 δ τ`, and positive-weight rows in gate or tail. Not
mechanized: the entrance-count bound `6 b_y + 4 b_x` from the one-dimensional counts
`b_x, b_y`, the row-weight bound from the Legendre entries and the ramp slope, and the
rest of the frame for the physical five-cell pair, which need the order-`k` assembly. -/

open scoped Matrix Kronecker

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem modeCount_le_finrank [FiniteDimensional ℝ V] (QB QR : QuadraticForm ℝ V) (c : ℝ) :
    modeCount QB QR c ≤ finrank ℝ V :=
  sigPos_le_finrank _

/-- Threshold family from good subspaces: if for every `δ ∈ (0,1)` a subspace of codimension at
most `r δ` carries `(1 - δ) QR ≤ QB`, at most `r δ` modes lie below `1 - δ`. -/
theorem threshold_family_of_good_subspaces [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V}
    (r : ℝ → ℝ)
    (hgood : ∀ δ, 0 < δ → δ < 1 → ∃ J : Submodule ℝ V,
      (finrank ℝ V : ℝ) ≤ finrank ℝ J + r δ ∧ ∀ x ∈ J, (1 - δ) * QR x ≤ QB x) :
    ∀ δ, 0 < δ → δ < 1 → (modeCount QB QR (1 - δ) : ℝ) ≤ r δ := by
  intro δ h0 h1
  obtain ⟨J, hcodim, hJ⟩ := hgood δ h0 h1
  have h := modeCount_add_finrank_le hJ
  have h' : ((modeCount QB QR (1 - δ) + finrank ℝ J : ℕ) : ℝ) ≤ finrank ℝ V := by
    exact_mod_cast h
  push_cast at h'
  linarith

/-- Count constant for forms on a finite-dimensional space: dimension at most `21 n - 31` and
the threshold family at `δ = 3/4` give at most `235 n / s` modes below `1/4`. -/
theorem modeCount_le_235_of_threshold_family [FiniteDimensional ℝ V]
    {QB QR : QuadraticForm ℝ V} {n s : ℕ}
    (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ V : ℝ) ≤ reducedDim n)
    (hfamily : ∀ δ, 0 < δ → δ < 1 → (modeCount QB QR (1 - δ) : ℝ) ≤ thresholdBound n s δ) :
    (modeCount QB QR (1 / 4) : ℝ) ≤ 235 * n / s := by
  have hq := hfamily (3 / 4) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hq
  have hdim' : (modeCount QB QR (1 / 4) : ℝ) ≤ reducedDim n :=
    (Nat.cast_le.mpr (modeCount_le_finrank QB QR _)).trans hdim
  exact (le_min hdim' hq).trans (count_bound_arith_235_threshold hs hsn)

section LayerCake

/-- The potential `t ↦ min(t, N) + A² (1/(N + 1/2) - 1/(t + 1/2))₊` with `N = ⌊A⌋`, whose
increments dominate `min(1, A² / (t+1)²)`. -/
private def tailPotential (A : ℝ) (t : ℕ) : ℝ :=
  if t ≤ ⌊A⌋₊ then t else ⌊A⌋₊ + A ^ 2 * (1 / (⌊A⌋₊ + 1 / 2) - 1 / (t + 1 / 2))

private theorem tailPotential_of_ge {A : ℝ} {t : ℕ} (ht : ⌊A⌋₊ ≤ t) :
    tailPotential A t = ⌊A⌋₊ + A ^ 2 * (1 / (⌊A⌋₊ + 1 / 2) - 1 / (t + 1 / 2)) := by
  unfold tailPotential
  split_ifs with h
  · have : t = ⌊A⌋₊ := le_antisymm h ht
    subst this
    ring
  · rfl

private theorem tailPotential_le {A : ℝ} (hA : 0 ≤ A) (t : ℕ) : tailPotential A t ≤ 2 * A := by
  have hN : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA
  have hN1 : A < ⌊A⌋₊ + 1 := Nat.lt_floor_add_one A
  have hN0 : (0 : ℝ) ≤ ⌊A⌋₊ := Nat.cast_nonneg _
  unfold tailPotential
  split_ifs with h
  · have : (t : ℝ) ≤ ⌊A⌋₊ := by exact_mod_cast h
    linarith
  · have ht : (⌊A⌋₊ : ℝ) + 1 / 2 ≤ t + 1 / 2 := by
      have : (⌊A⌋₊ : ℝ) ≤ t := by exact_mod_cast (not_le.mp h).le
      linarith
    have hinv : 0 ≤ 1 / ((t : ℝ) + 1 / 2) := by positivity
    have hle : (⌊A⌋₊ : ℝ) + A ^ 2 * (1 / (⌊A⌋₊ + 1 / 2) - 1 / (t + 1 / 2)) ≤
        ⌊A⌋₊ + A ^ 2 / (⌊A⌋₊ + 1 / 2) := by
      have := mul_nonneg (sq_nonneg A) hinv
      rw [mul_sub, mul_one_div]
      linarith
    refine hle.trans ?_
    rw [← sub_nonneg]
    have hpos : (0 : ℝ) < ⌊A⌋₊ + 1 / 2 := by linarith
    have key : 0 ≤ 2 * A * (⌊A⌋₊ + 1 / 2) - ⌊A⌋₊ * (⌊A⌋₊ + 1 / 2) - A ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hN1.le)]
    have : 2 * A - (⌊A⌋₊ + A ^ 2 / (⌊A⌋₊ + 1 / 2)) =
        (2 * A * (⌊A⌋₊ + 1 / 2) - ⌊A⌋₊ * (⌊A⌋₊ + 1 / 2) - A ^ 2) / (⌊A⌋₊ + 1 / 2) := by
      field_simp
      ring
    rw [this]
    positivity

private theorem tailPotential_step (A : ℝ) (t : ℕ) :
    min 1 (A ^ 2 / ((t : ℝ) + 1) ^ 2) ≤ tailPotential A (t + 1) - tailPotential A t := by
  by_cases h : t + 1 ≤ ⌊A⌋₊
  · unfold tailPotential
    rw [if_pos h, if_pos (by omega)]
    push_cast
    linarith [min_le_left (1 : ℝ) (A ^ 2 / ((t : ℝ) + 1) ^ 2)]
  · have ht : ⌊A⌋₊ ≤ t := by omega
    rw [tailPotential_of_ge (by omega), tailPotential_of_ge ht]
    refine (min_le_right _ _).trans (le_of_eq_of_le rfl ?_)
    have h1 : (0 : ℝ) < t + 1 / 2 := by positivity
    have h2 : (0 : ℝ) < t + 1 + 1 / 2 := by positivity
    have hdiff : (⌊A⌋₊ : ℝ) + A ^ 2 * (1 / (⌊A⌋₊ + 1 / 2) - 1 / (((t + 1 : ℕ) : ℝ) + 1 / 2)) -
        (⌊A⌋₊ + A ^ 2 * (1 / (⌊A⌋₊ + 1 / 2) - 1 / ((t : ℝ) + 1 / 2))) =
        A ^ 2 / ((t + 1 / 2) * (t + 1 + 1 / 2)) := by
      push_cast
      field_simp
      ring
    rw [hdiff]
    apply div_le_div_of_nonneg_left (sq_nonneg A) (by positivity)
    nlinarith

/-- Pointwise step of the finite layer cake: `k > b` deficits at least `x` and the count bound
`b + A / √δ` force `x ≤ A² / (k - b)²`. -/
private theorem deficit_le_of_count {ι : Type*} [Fintype ι] {d : ι → ℝ} {b : ℕ} {A : ℝ}
    (hA : 0 ≤ A)
    (hcount : ∀ δ, 0 < δ → δ < 1 → ((univ.filter fun i => δ < d i).card : ℝ) ≤ b + A / √δ)
    {T : Finset ι} {x : ℝ} (hx1 : x ≤ 1) (hT : ∀ i ∈ T, x ≤ d i) (hk : b < T.card) :
    x ≤ A ^ 2 / ((T.card : ℝ) - b) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hkb : (b : ℝ) < T.card := by exact_mod_cast hk
  set δ₀ := A ^ 2 / ((T.card : ℝ) - b) ^ 2
  have hδ₀ : 0 ≤ δ₀ := by positivity
  set δ₁ := (δ₀ + x) / 2
  have h0 : 0 < δ₁ := by simp only [δ₁]; linarith
  have h1 : δ₁ < 1 := by simp only [δ₁]; linarith
  have hsub : T ⊆ univ.filter fun i => δ₁ < d i := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, by simp only [δ₁]; linarith [hT i hi]⟩
  have hcard : (T.card : ℝ) ≤ ((univ.filter fun i => δ₁ < d i).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hbound := hcard.trans (hcount δ₁ h0 h1)
  have hpos : (0 : ℝ) < T.card - b := by linarith
  have hroot : A / ((T.card : ℝ) - b) < √δ₁ := by
    rw [Real.lt_sqrt (div_nonneg hA hpos.le), div_pow]
    show δ₀ < δ₁
    simp only [δ₁]
    linarith
  have hsq : 0 < √δ₁ := Real.sqrt_pos.mpr h0
  have : A / √δ₁ < (T.card : ℝ) - b := by
    rw [div_lt_iff₀ hsq]
    rw [div_lt_iff₀ (by linarith)] at hroot
    linarith
  linarith

/-- Finite layer cake: deficits at most `1` whose strict counts above every `δ ∈ (0,1)` are at
most `b + A / √δ` sum to at most `b + 2A`. -/
theorem sum_le_of_count_bound {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd1 : ∀ i, d i ≤ 1)
    (b : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hcount : ∀ δ, 0 < δ → δ < 1 → ((univ.filter fun i => δ < d i).card : ℝ) ≤ b + A / √δ) :
    ∑ i, d i ≤ b + 2 * A := by
  classical
  have hP : ∀ s : Finset ι, ∑ i ∈ s, d i ≤
      (min s.card b : ℕ) + tailPotential A (s.card - b) := by
    intro s
    induction s using Finset.induction_on_min_value d with
    | empty => simp [tailPotential]
    | insert a s ha hmin ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have hT : ∀ i ∈ insert a s, d a ≤ d i := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact hmin i hi
      have hstep : d a ≤ ((min (s.card + 1) b : ℕ) : ℝ) + tailPotential A (s.card + 1 - b) -
          (((min s.card b : ℕ) : ℝ) + tailPotential A (s.card - b)) := by
        by_cases hk : s.card < b
        · rw [Nat.min_eq_left (by omega), Nat.min_eq_left hk.le,
            show s.card + 1 - b = 0 by omega, show s.card - b = 0 by omega]
          push_cast
          linarith [hd1 a]
        · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
            show s.card + 1 - b = (s.card - b) + 1 by omega]
          have hfrac := deficit_le_of_count hA hcount (hd1 a) hT
            (by rw [card_insert_of_notMem ha]; omega)
          rw [card_insert_of_notMem ha] at hfrac
          have hcast : ((s.card + 1 : ℕ) : ℝ) - b = ((s.card - b : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hcast] at hfrac
          have hmin1 : d a ≤ min 1 (A ^ 2 / (((s.card - b : ℕ) : ℝ) + 1) ^ 2) :=
            le_min (hd1 a) hfrac
          linarith [tailPotential_step A (s.card - b)]
      linarith
  have h := hP univ
  have hmin : ((min (univ : Finset ι).card b : ℕ) : ℝ) ≤ b := by exact_mod_cast min_le_right _ _
  linarith [tailPotential_le hA ((univ : Finset ι).card - b)]

end LayerCake

/-- Trace constant for forms. Premises: coordinates `e` in which `QR` is the Euclidean sum of
squares, hence positive definite, and `QB` has nonnegative weights `lam`; dimension at most
`21 n - 31`; and the threshold family. Then the trace deficit `Σ (1 - lam i)` is at most
`357 n / s`. -/
theorem trace_deficit_le_357 [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {QB QR : QuadraticForm ℝ V}
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ) (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2)
    (hR : ∀ x, QR x = ∑ i, e x i ^ 2) (hlam0 : ∀ i, 0 ≤ lam i) {n s : ℕ} (hs : 2 ≤ s)
    (hsn : s ≤ n) (hdim : (finrank ℝ V : ℝ) ≤ reducedDim n)
    (hfamily : ∀ δ, 0 < δ → δ < 1 → (modeCount QB QR (1 - δ) : ℝ) ≤ thresholdBound n s δ) :
    ∑ i, (1 - lam i) ≤ 357 * n / s := by
  classical
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have ha : 0 ≤ degreeRatio n s := by
    unfold degreeRatio
    apply div_nonneg (sq_nonneg _)
    apply mul_nonneg <;> linarith
  have hcount : ∀ δ, 0 < δ → δ < 1 →
      ((univ.filter fun i => δ < 1 - lam i).card : ℝ) ≤ (48 : ℕ) + 136 * degreeRatio n s / √δ := by
    intro δ h0 h1
    have h := hfamily δ h0 h1
    rw [modeCount_eq_ncard e lam hB hR, Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at h
    have hset : (univ.filter fun i => δ < 1 - lam i) = univ.filter fun i => lam i < 1 - δ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> intro h <;> linarith
    rw [hset]
    simpa [thresholdBound] using h
  have hlayer := sum_le_of_count_bound (fun i => 1 - lam i) (fun i => by linarith [hlam0 i]) 48
    (by positivity) hcount
  have hcard : ∑ i, (1 - lam i) ≤ reducedDim n := by
    have hle : ∑ i, (1 - lam i) ≤ ∑ _i : ι, (1 : ℝ) :=
      sum_le_sum fun i _ => by linarith [hlam0 i]
    have hfin : (finrank ℝ V : ℝ) = Fintype.card ι := by
      rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hle
    linarith
  have hmin : ∑ i, (1 - lam i) ≤ min (reducedDim n) (48 + 272 * degreeRatio n s) :=
    le_min hcard (by push_cast at hlayer; linarith)
  exact hmin.trans (trace_bound_arith_357 hs hsn)

section Galerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A trial vector of the base within `δ` of the reference image certifies the base fraction
`1 - δ`. -/
theorem baseFraction_of_trial {B R : Submodule ℝ F} [B.HasOrthogonalProjection]
    [R.HasOrthogonalProjection] (hBR : B ≤ R) (ξ : F) {v : F} (hv : v ∈ B) {δ : ℝ}
    (htrial : ‖R.starProjection ξ - v‖ ^ 2 ≤ δ * ‖R.starProjection ξ‖ ^ 2) :
    (1 - δ) * ‖R.starProjection ξ‖ ^ 2 ≤ ‖B.starProjection ξ‖ ^ 2 := by
  set r := R.starProjection ξ
  have hPB : B.starProjection ξ = B.starProjection r := by
    have h := congrArg (fun f => f ξ) (Submodule.starProjection_comp_starProjection_of_le hBR)
    exact h.symm
  have hmem : B.starProjection r - v ∈ B := B.sub_mem (B.starProjection_apply_mem r) hv
  have hres : r - B.starProjection r ∈ Bᗮ := B.sub_starProjection_mem_orthogonal r
  have h1 : ‖r - v‖ ^ 2 = ‖r - B.starProjection r‖ ^ 2 + ‖B.starProjection r - v‖ ^ 2 := by
    have := norm_add_sq_real (r - B.starProjection r) (B.starProjection r - v)
    rw [Submodule.inner_left_of_mem_orthogonal hmem hres, sub_add_sub_cancel] at this
    linarith
  have h2 : ‖r‖ ^ 2 = ‖B.starProjection r‖ ^ 2 + ‖r - B.starProjection r‖ ^ 2 := by
    have := norm_add_sq_real (B.starProjection r) (r - B.starProjection r)
    rw [Submodule.inner_right_of_mem_orthogonal (B.starProjection_apply_mem r) hres,
      add_sub_cancel] at this
    linarith
  rw [hPB]
  nlinarith [sq_nonneg ‖B.starProjection r - v‖]

/-- Coordinate cutoff certificate for the reference image of `ξ` in the generators `φ`:
Galerkin coefficients `u` for the Gram `K`, a cutoff `χ` that vanishes wherever the load
`⟪φ a, ξ⟫` does not, trial coefficients `(1 - χ) u` only on base generators, and an IMS sum at
most `δ` times the reference energy `uᵀ K u`. -/
structure CutoffCertificate {α : Type*} [Fintype α] (φ : α → F) (B : Submodule ℝ F) (ξ : F)
    (δ : ℝ) where
  K : Matrix α α ℝ
  u : α → ℝ
  χ : α → ℝ
  gram : ∀ a b, K a b = inner ℝ (φ a) (φ b)
  solves : K *ᵥ u = fun a => inner ℝ (φ a) ξ
  load_free : ∀ a, χ a * inner ℝ (φ a) ξ = 0
  base : ∀ a, (1 - χ a) * u a ≠ 0 → φ a ∈ B
  ims_le : 1 / 2 * ∑ a, ∑ b, |K a b| * (χ a - χ b) ^ 2 * |u a| * |u b| ≤ δ * (u ⬝ᵥ (K *ᵥ u))

/-- A cutoff certificate supplies a base trial within `δ` of the reference image in `span φ`. -/
theorem CutoffCertificate.trial {α : Type*} [Fintype α] {φ : α → F}
    {B : Submodule ℝ F} [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection] {ξ : F}
    {δ : ℝ} (cert : CutoffCertificate φ B ξ δ) :
    ∃ v ∈ B, ‖(Submodule.span ℝ (Set.range φ)).starProjection ξ - v‖ ^ 2 ≤
      δ * ‖(Submodule.span ℝ (Set.range φ)).starProjection ξ‖ ^ 2 := by
  set R := Submodule.span ℝ (Set.range φ)
  have hsymm : cert.K.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, cert.gram, cert.gram, real_inner_comm]
  have hproj : R.starProjection ξ = synthesis φ cert.u := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (synthesis_mem_span φ cert.u)
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      have h := congrFun cert.solves a
      simp only [Matrix.mulVec, dotProduct, cert.gram] at h
      rw [inner_sub_right, synthesis, inner_sum, ← h]
      simp only [real_inner_smul_right, mul_comm, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro t x _ hx
      rw [real_inner_smul_left, hx, mul_zero]
  have htrial_mem : synthesis φ ((1 - cert.χ) * cert.u) ∈ B := by
    refine B.sum_mem fun a _ => ?_
    by_cases h : ((1 - cert.χ) * cert.u) a = 0
    · rw [h, zero_smul]
      exact B.zero_mem
    · exact B.smul_mem _ (cert.base a (by simpa using h))
  have hdiff : synthesis φ cert.u - synthesis φ ((1 - cert.χ) * cert.u) =
      synthesis φ (cert.χ * cert.u) := by
    simp only [synthesis, ← Finset.sum_sub_distrib, ← sub_smul, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply]
    exact Finset.sum_congr rfl fun a _ => by congr 1; ring
  have hnorm (c : α → ℝ) : ‖synthesis φ c‖ ^ 2 = c ⬝ᵥ (cert.K *ᵥ c) := by
    rw [← real_inner_self_eq_norm_sq, inner_synthesis φ φ c c cert.K cert.gram]
  have hcut := cutoff_energy_le hsymm cert.solves fun a => cert.load_free a
  refine ⟨_, htrial_mem, ?_⟩
  rw [hproj, hdiff, hnorm, hnorm]
  exact hcut.trans cert.ims_le

private theorem starProjection_sup_of_orthogonal {P M : Submodule ℝ F}
    [P.HasOrthogonalProjection] [M.HasOrthogonalProjection] [(P ⊔ M).HasOrthogonalProjection]
    (h : P ≤ Mᗮ) (ξ : F) :
    (P ⊔ M).starProjection ξ = P.starProjection ξ + M.starProjection ξ := by
  have hMP : M ≤ Pᗮ := (Submodule.le_orthogonal_orthogonal M).trans (Submodule.orthogonal_le h)
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.add_mem_sup (P.starProjection_apply_mem _) (M.starProjection_apply_mem _)) ?_
  rw [← Submodule.inf_orthogonal]
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [sub_add_eq_sub_sub]
    exact Pᗮ.sub_mem (P.sub_starProjection_mem_orthogonal ξ) (hMP (M.starProjection_apply_mem ξ))
  · rw [sub_add_eq_sub_sub, sub_right_comm]
    exact Mᗮ.sub_mem (M.sub_starProjection_mem_orthogonal ξ) (h (P.starProjection_apply_mem ξ))

/-- Base fraction from a cutoff certificate on the block `span φ` of a reference space
`R = Rp ⊔ span φ` with `Rp ⟂ span φ`, when the `Rp` part of the reference image is already in
the base. With `Rp = ⊥` this is the plain certificate statement. -/
theorem CutoffCertificate.baseFraction {α : Type*} [Fintype α] {φ : α → F}
    {B : Submodule ℝ F} [B.HasOrthogonalProjection] {Rp : Submodule ℝ F}
    [Rp.HasOrthogonalProjection] [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) {ξ : F} (hres : Rp.starProjection ξ ∈ B)
    {δ : ℝ} (hδ : 0 ≤ δ) (cert : CutoffCertificate φ B ξ δ) :
    (1 - δ) * ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection ξ‖ ^ 2 ≤
      ‖B.starProjection ξ‖ ^ 2 := by
  obtain ⟨v, hv, htrial⟩ := cert.trial
  set M := Submodule.span ℝ (Set.range φ)
  have hsplit := starProjection_sup_of_orthogonal hortho ξ
  have hpy : ‖Rp.starProjection ξ + M.starProjection ξ‖ ^ 2 =
      ‖Rp.starProjection ξ‖ ^ 2 + ‖M.starProjection ξ‖ ^ 2 := by
    have := norm_add_sq_real (Rp.starProjection ξ) (M.starProjection ξ)
    rw [Submodule.inner_left_of_mem_orthogonal (M.starProjection_apply_mem ξ)
      (hortho (Rp.starProjection_apply_mem ξ))] at this
    linarith
  refine baseFraction_of_trial hBR ξ (B.add_mem hres hv) ?_
  rw [hsplit, show Rp.starProjection ξ + M.starProjection ξ - (Rp.starProjection ξ + v) =
    M.starProjection ξ - v by abel, hpy]
  nlinarith [htrial, mul_nonneg hδ (sq_nonneg ‖Rp.starProjection ξ‖)]

/-- Threshold family from cutoff certificates. Take forms `QB d = ‖P_B (T d)‖²` and
`QR d = ‖P_R (T d)‖²` with `R = Rp ⊔ span φ ⊇ B`, `Rp ⟂ span φ`, and the `Rp` part of every
reference image in the base. Good subspaces of codimension at most `r δ` whose sources carry
cutoff certificates at level `δ` then give at most `r δ` modes below `1 - δ`. -/
theorem threshold_family_of_cutoff_certificates {D : Type*} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) {α : Type*}
    [Fintype α] (φ : α → F) {B Rp : Submodule ℝ F} [B.HasOrthogonalProjection]
    [Rp.HasOrthogonalProjection] [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    (r : ℝ → ℝ)
    (hcert : ∀ δ, 0 < δ → δ < 1 → ∃ J : Submodule ℝ D,
      (finrank ℝ D : ℝ) ≤ finrank ℝ J + r δ ∧
        ∀ d ∈ J, Nonempty (CutoffCertificate φ B (T d) δ)) :
    ∀ δ, 0 < δ → δ < 1 → (modeCount QB QR (1 - δ) : ℝ) ≤ r δ := by
  refine threshold_family_of_good_subspaces r fun δ h0 h1 => ?_
  obtain ⟨J, hcodim, hJ⟩ := hcert δ h0 h1
  refine ⟨J, hcodim, fun d hd => ?_⟩
  obtain ⟨cert⟩ := hJ d hd
  rw [hQB, hQR]
  exact cert.baseFraction hortho hBR (hres d) h0.le

/-- Count constant from cutoff certificates, under the premises of
`threshold_family_of_cutoff_certificates` with `r = 48 + 136 a / √δ`, source dimension at most
`21 n - 31` and `2 ≤ s ≤ n`: at most `235 n / s` modes lie below `1/4`. -/
theorem modeCount_le_235_of_cutoff_certificates {D : Type*} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) {α : Type*}
    [Fintype α] (φ : α → F) {B Rp : Submodule ℝ F} [B.HasOrthogonalProjection]
    [Rp.HasOrthogonalProjection] [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (hcert : ∀ δ, 0 < δ → δ < 1 → ∃ J : Submodule ℝ D,
      (finrank ℝ D : ℝ) ≤ finrank ℝ J + thresholdBound n s δ ∧
        ∀ d ∈ J, Nonempty (CutoffCertificate φ B (T d) δ)) :
    (modeCount QB QR (1 / 4) : ℝ) ≤ 235 * n / s :=
  modeCount_le_235_of_threshold_family hs hsn hdim
    (threshold_family_of_cutoff_certificates T φ hortho hBR hres hQB hQR _ hcert)

end Galerkin

section Tensor

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]

/-- Product cutoff `χ(i, j) = 1 - (1 - ρx i)(1 - ρy j)` on tensor coefficients. -/
def productCutoff (ρx : ιx → ℝ) (ρy : ιy → ℝ) : ιx × ιy → ℝ :=
  fun p => 1 - (1 - ρx p.1) * (1 - ρy p.2)

/-- IMS weight `Σ_k |A i k| (ρ i - ρ k)²` of row `i`. -/
def rowWeight {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ρ : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, |A i k| * (ρ i - ρ k) ^ 2

omit [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy] in
/-- One direction of the tensor IMS sum: with a transverse factor `|σ| ≤ 1` the weighted
neighbour products are at most the row weights times the squared row norms. -/
private theorem directional_ims_le {A : Matrix ιx ιx ℝ} (hA : A.IsSymm) (ρ : ιx → ℝ)
    [Fintype ιy] {σ : ιy → ℝ} (hσ : ∀ b, σ b ^ 2 ≤ 1) (V : Matrix ιx ιy ℝ) :
    ∑ a, ∑ b, ∑ c, |A a c| * (σ b * (ρ a - ρ c)) ^ 2 * |V a b| * |V c b| ≤
      ∑ a, rowWeight A ρ a * ∑ b, V a b ^ 2 := by
  have hterm (a : ιx) (b : ιy) (c : ιx) :
      |A a c| * (σ b * (ρ a - ρ c)) ^ 2 * |V a b| * |V c b| ≤
        |A a c| * (ρ a - ρ c) ^ 2 * (V a b ^ 2 / 2) +
          |A a c| * (ρ a - ρ c) ^ 2 * (V c b ^ 2 / 2) := by
    have hw : 0 ≤ |A a c| * (ρ a - ρ c) ^ 2 := by positivity
    have hprod : |V a b| * |V c b| ≤ V a b ^ 2 / 2 + V c b ^ 2 / 2 := by
      nlinarith [sq_nonneg (|V a b| - |V c b|), sq_abs (V a b), sq_abs (V c b)]
    have hsq : (σ b * (ρ a - ρ c)) ^ 2 ≤ (ρ a - ρ c) ^ 2 := by
      rw [mul_pow]
      nlinarith [hσ b, sq_nonneg (ρ a - ρ c)]
    calc |A a c| * (σ b * (ρ a - ρ c)) ^ 2 * |V a b| * |V c b|
        = |A a c| * (σ b * (ρ a - ρ c)) ^ 2 * (|V a b| * |V c b|) := by ring
      _ ≤ |A a c| * (ρ a - ρ c) ^ 2 * (V a b ^ 2 / 2 + V c b ^ 2 / 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) hprod
            (by positivity) hw
      _ = _ := by ring
  have hsplit := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hterm a b c
  refine hsplit.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b, ∑ c, |A a c| * (ρ a - ρ c) ^ 2 * (V a b ^ 2 / 2) =
      ∑ a, rowWeight A ρ a * ∑ b, V a b ^ 2 / 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rowWeight, Finset.sum_mul_sum]
    exact Finset.sum_comm
  have h2 : ∑ a, ∑ b, ∑ c, |A a c| * (ρ a - ρ c) ^ 2 * (V c b ^ 2 / 2) =
      ∑ a, rowWeight A ρ a * ∑ b, V a b ^ 2 / 2 := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rowWeight, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hA.apply a c]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq ιx] in
/-- The longitudinal energy `uᵀ (Ax ⊗ I) u` is the sum of the column energies. -/
theorem longitudinalEnergy_eq (Ax : Matrix ιx ιx ℝ) (U : Matrix ιx ιy ℝ) :
    tensorVec U ⬝ᵥ ((Ax ⊗ₖ (1 : Matrix ιy ιy ℝ)) *ᵥ tensorVec U) =
      ∑ j, Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) := by
  rw [kronecker_one_right_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, tensorVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec]
  rw [Finset.sum_comm]

omit [Fintype ιx] [Fintype ιy] in
private theorem kronecker_abs_le (Ax : Matrix ιx ιx ℝ) (Ay : Matrix ιy ιy ℝ)
    (p q : ιx × ιy) :
    |(Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q| ≤
      |Ax p.1 q.1| * (1 : Matrix ιy ιy ℝ) p.2 q.2 +
        (1 : Matrix ιx ιx ℝ) p.1 q.1 * |Ay p.2 q.2| := by
  have h1 : 0 ≤ (1 : Matrix ιy ιy ℝ) p.2 q.2 := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  have h2 : 0 ≤ (1 : Matrix ιx ιx ℝ) p.1 q.1 := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  rw [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

/-- Tensor IMS bound. For the stiffness `Ax ⊗ I + I ⊗ Ay` with symmetric positive-semidefinite
factors, the product cutoff of ramps `ρx, ρy ∈ [0,1]`, row weights at most `2 δ τy` (columns
`2 δ τx`), and every row of positive weight in the `Ay`-region above `τy` (columns: `Ax` above
`τx`), the IMS sum is at most `δ` times the energy. -/
theorem tensor_ims_le {Ax : Matrix ιx ιx ℝ} {Ay : Matrix ιy ιy ℝ} (hAx : Ax.IsSymm)
    (hAy : Ay.IsSymm) (hAxp : Ax.PosSemidef) (hAyp : Ay.PosSemidef) {ρx : ιx → ℝ}
    {ρy : ιy → ℝ} (hρx : ∀ i, 0 ≤ ρx i ∧ ρx i ≤ 1) (hρy : ∀ j, 0 ≤ ρy j ∧ ρy j ≤ 1)
    (U : Matrix ιx ιy ℝ) {τx τy δ : ℝ} (hδ : 0 ≤ δ)
    (hwx : ∀ i, rowWeight Ax ρx i ≤ 2 * δ * τy) (hwy : ∀ j, rowWeight Ay ρy j ≤ 2 * δ * τx)
    (hactx : ∀ i, rowWeight Ax ρx i ≠ 0 → τy * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ (Ay *ᵥ U i))
    (hacty : ∀ j, rowWeight Ay ρy j ≠ 0 → τx * (Uᵀ j ⬝ᵥ Uᵀ j) ≤ Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j)) :
    1 / 2 * ∑ p, ∑ q, |(Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q| *
        (productCutoff ρx ρy p - productCutoff ρx ρy q) ^ 2 * |tensorVec U p| *
          |tensorVec U q| ≤
      δ * (tensorVec U ⬝ᵥ ((Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ
        tensorVec U)) := by
  set G : ιx × ιy → ιx × ιy → ℝ := fun p q =>
    (productCutoff ρx ρy p - productCutoff ρx ρy q) ^ 2 * |tensorVec U p| * |tensorVec U q|
  have hG : ∀ p q, 0 ≤ G p q := fun p q => by positivity
  have hbound : ∑ p, ∑ q, |(Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q| *
      (productCutoff ρx ρy p - productCutoff ρx ρy q) ^ 2 * |tensorVec U p| * |tensorVec U q| ≤
      ∑ p, ∑ q, |Ax p.1 q.1| * (1 : Matrix ιy ιy ℝ) p.2 q.2 * G p q +
        ∑ p, ∑ q, (1 : Matrix ιx ιx ℝ) p.1 q.1 * |Ay p.2 q.2| * G p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have := mul_le_mul_of_nonneg_right (kronecker_abs_le Ax Ay p q) (hG p q)
    simp only [G] at this ⊢
    nlinarith [this]
  have hX : ∑ p, ∑ q, |Ax p.1 q.1| * (1 : Matrix ιy ιy ℝ) p.2 q.2 * G p q =
      ∑ i, ∑ j, ∑ k, |Ax i k| * ((1 - ρy j) * (ρx i - ρx k)) ^ 2 * |U i j| * |U k j| := by
    simp only [Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, G, productCutoff, tensorVec]
    ring
  have hY : ∑ p, ∑ q, (1 : Matrix ιx ιx ℝ) p.1 q.1 * |Ay p.2 q.2| * G p q =
      ∑ j, ∑ i, ∑ l, |Ay j l| * ((1 - ρx i) * (ρy j - ρy l)) ^ 2 * |Uᵀ j i| * |Uᵀ l i| := by
    simp only [Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, G, productCutoff, tensorVec, Matrix.transpose_apply]
    ring
  have hσx : ∀ j, (1 - ρy j) ^ 2 ≤ 1 := fun j => by nlinarith [hρy j]
  have hσy : ∀ i, (1 - ρx i) ^ 2 ≤ 1 := fun i => by nlinarith [hρx i]
  have hXd := directional_ims_le hAx ρx hσx U
  have hYd := directional_ims_le hAy ρy hσy Uᵀ
  have hrowx : ∑ i, rowWeight Ax ρx i * ∑ j, U i j ^ 2 ≤
      2 * δ * ∑ i, U i ⬝ᵥ (Ay *ᵥ U i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnorm : ∑ j, U i j ^ 2 = U i ⬝ᵥ U i := by simp [dotProduct, sq]
    have hpsd : 0 ≤ U i ⬝ᵥ (Ay *ᵥ U i) := by simpa using hAyp.dotProduct_mulVec_nonneg (U i)
    have hn0 : 0 ≤ U i ⬝ᵥ U i := by
      rw [← hnorm]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [hnorm]
    by_cases h : rowWeight Ax ρx i = 0
    · rw [h, zero_mul]
      exact mul_nonneg (by positivity) hpsd
    · have hact := hactx i h
      nlinarith [hwx i, mul_le_mul_of_nonneg_left hact hδ]
  have hrowy : ∑ j, rowWeight Ay ρy j * ∑ i, Uᵀ j i ^ 2 ≤
      2 * δ * ∑ j, Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hnorm : ∑ i, Uᵀ j i ^ 2 = Uᵀ j ⬝ᵥ Uᵀ j := by simp [dotProduct, sq]
    have hpsd : 0 ≤ Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) := by
      simpa using hAxp.dotProduct_mulVec_nonneg (Uᵀ j)
    have hn0 : 0 ≤ Uᵀ j ⬝ᵥ Uᵀ j := by
      rw [← hnorm]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hnorm]
    by_cases h : rowWeight Ay ρy j = 0
    · rw [h, zero_mul]
      exact mul_nonneg (by positivity) hpsd
    · have hact := hacty j h
      nlinarith [hwy j, mul_le_mul_of_nonneg_left hact hδ]
  have henergy : tensorVec U ⬝ᵥ ((Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ
      tensorVec U) = ∑ j, Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) + ∑ i, U i ⬝ᵥ (Ay *ᵥ U i) := by
    rw [Matrix.add_mulVec, dotProduct_add, longitudinalEnergy_eq, transverseEnergy_eq]
  rw [henergy]
  rw [hX] at hbound
  rw [hY] at hbound
  linarith

/-- A tensor cutoff certificate: generators `φ` on `ιx × ιy` with Gram `Ax ⊗ I + I ⊗ Ay`,
Galerkin coefficients `U`, the product cutoff vanishing on the load support, trial
coefficients only on base generators, and the row-weight and active-row premises of
`tensor_ims_le`. -/
structure TensorCutoffCertificate {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : ιx × ιy → F) (B : Submodule ℝ F) (ξ : F) (δ : ℝ) where
  Ax : Matrix ιx ιx ℝ
  Ay : Matrix ιy ιy ℝ
  U : Matrix ιx ιy ℝ
  ρx : ιx → ℝ
  ρy : ιy → ℝ
  τx : ℝ
  τy : ℝ
  gram : ∀ p q, (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q =
    inner ℝ (φ p) (φ q)
  symm_x : Ax.IsSymm
  symm_y : Ay.IsSymm
  psd_x : Ax.PosSemidef
  psd_y : Ay.PosSemidef
  solves : (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U =
    fun p => inner ℝ (φ p) ξ
  ramp_x : ∀ i, 0 ≤ ρx i ∧ ρx i ≤ 1
  ramp_y : ∀ j, 0 ≤ ρy j ∧ ρy j ≤ 1
  load_free : ∀ p, productCutoff ρx ρy p * inner ℝ (φ p) ξ = 0
  base : ∀ p, (1 - ρx p.1) * (1 - ρy p.2) * U p.1 p.2 ≠ 0 → φ p ∈ B
  weight_x : ∀ i, rowWeight Ax ρx i ≤ 2 * δ * τy
  weight_y : ∀ j, rowWeight Ay ρy j ≤ 2 * δ * τx
  active_x : ∀ i, rowWeight Ax ρx i ≠ 0 → τy * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ (Ay *ᵥ U i)
  active_y : ∀ j, rowWeight Ay ρy j ≠ 0 → τx * (Uᵀ j ⬝ᵥ Uᵀ j) ≤ Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j)

/-- A tensor cutoff certificate at level `δ ≥ 0` is a cutoff certificate. -/
def TensorCutoffCertificate.toCutoffCertificate {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {φ : ιx × ιy → F} {B : Submodule ℝ F} {ξ : F} {δ : ℝ}
    (hδ : 0 ≤ δ) (cert : TensorCutoffCertificate φ B ξ δ) : CutoffCertificate φ B ξ δ where
  K := cert.Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ cert.Ay
  u := tensorVec cert.U
  χ := productCutoff cert.ρx cert.ρy
  gram := cert.gram
  solves := cert.solves
  load_free := cert.load_free
  base := fun p h => cert.base p (by
    simpa [productCutoff, tensorVec] using h)
  ims_le := tensor_ims_le cert.symm_x cert.symm_y cert.psd_x cert.psd_y cert.ramp_x
    cert.ramp_y cert.U hδ cert.weight_x cert.weight_y cert.active_x cert.active_y

/-- Rayleigh floor from the spectral theorem: a vector orthogonal to every eigenvector of
eigenvalue below `τ` has `τ ‖r‖² ≤ rᵀ A r`. -/
theorem rayleigh_ge_of_orthogonal_low {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {τ : ℝ} {r : ι → ℝ}
    (hr : ∀ k, hA.eigenvalues k < τ → r ⬝ᵥ ⇑(hA.eigenvectorBasis k) = 0) :
    τ * (r ⬝ᵥ r) ≤ r ⬝ᵥ (A *ᵥ r) := by
  set b := hA.eigenvectorBasis
  set R : EuclideanSpace ℝ ι := WithLp.toLp 2 r
  have hc (k : ι) : inner ℝ (b k) R = r ⬝ᵥ ⇑(b k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [R]
  have hexp : r = ∑ k, (r ⬝ᵥ ⇑(b k)) • ⇑(b k) := by
    have h := congrArg WithLp.ofLp (b.sum_repr' R)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, hc] at h
    exact h.symm
  have hAr : A *ᵥ r = ∑ k, ((r ⬝ᵥ ⇑(b k)) * hA.eigenvalues k) • ⇑(b k) := by
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hquad : r ⬝ᵥ (A *ᵥ r) = ∑ k, hA.eigenvalues k * (r ⬝ᵥ ⇑(b k)) ^ 2 := by
    rw [hAr, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  have hnorm : r ⬝ᵥ r = ∑ k, (r ⬝ᵥ ⇑(b k)) ^ 2 := by
    have h := b.sum_inner_mul_inner R R
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [R, star_trivial] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, hc, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : hA.eigenvalues k < τ
  · rw [hr k hk]
    simp
  · exact mul_le_mul_of_nonneg_right (not_lt.mp hk) (sq_nonneg _)

private theorem isSymm_of_posSemidef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : A.IsSymm := by
  have h := hA.1
  unfold Matrix.IsHermitian at h
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Active rows from entrance conditions. In the tensor equation with `Ax` positive definite
and without tail-to-low coupling, `Ay` positive semidefinite, the load zero on tail rows, and
every channel of an `Ay` eigenvalue below `τ` zero on the gate rows, each gate or tail row `i`
has `τ ‖U i‖² ≤ U iᵀ Ay U i`. -/
theorem activeRow_of_entrance {Ax : Matrix ιx ιx ℝ} {Ay : Matrix ιy ιy ℝ} (hAx : Ax.PosDef)
    (hAy : Ay.PosSemidef) {tail gate : Set ιx} (sparse : NoTailLowCoupling Ax tail gate)
    {U Fm : Matrix ιx ιy ℝ}
    (hsolve : (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U =
      tensorVec Fm)
    (hload : ∀ t ∈ tail, ∀ j, Fm t j = 0) {τ : ℝ}
    (hentrance : ∀ k, hAy.1.eigenvalues k < τ → ∀ g ∈ gate,
      U g ⬝ᵥ ⇑(hAy.1.eigenvectorBasis k) = 0)
    {i : ιx} (hi : i ∈ tail ∨ i ∈ gate) :
    τ * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ (Ay *ᵥ U i) := by
  refine rayleigh_ge_of_orthogonal_low hAy.1 fun k hk => ?_
  set v := ⇑(hAy.1.eigenvectorBasis k)
  have hchannel := channel_equation (isSymm_of_posSemidef hAy) hsolve
    (hAy.1.mulVec_eigenvectorBasis k)
  have htail := tail_eq_zero_of_gate hAx (hAy.eigenvalues_nonneg k) sparse hchannel
    (fun t ht => by simp [Matrix.mulVec, dotProduct, hload t ht])
    (fun g hg => hentrance k hk g hg)
  rcases hi with hi | hi
  · exact htail i hi
  · exact hentrance k hk i hi

private theorem tensor_transpose_solve {Ax : Matrix ιx ιx ℝ} {Ay : Matrix ιy ιy ℝ}
    {U Fm : Matrix ιx ιy ℝ}
    (hsolve : (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U =
      tensorVec Fm) :
    (Ay ⊗ₖ (1 : Matrix ιx ιx ℝ) + (1 : Matrix ιy ιy ℝ) ⊗ₖ Ax) *ᵥ tensorVec Uᵀ = tensorVec Fmᵀ := by
  rw [Matrix.add_mulVec, kronecker_one_right_mulVec, kronecker_one_left_mulVec] at hsolve ⊢
  funext p
  obtain ⟨j, i⟩ := p
  have h := congrFun hsolve (i, j)
  simp only [Pi.add_apply, tensorVec, Matrix.mul_apply, Matrix.transpose_apply] at h ⊢
  rw [← h, add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Tensor entrance data for the reference image of `ξ`: positive-definite factors `Ax, Ay`
without tail-to-low coupling, the reference solve, loads zero on tail rows and columns, the
product cutoff vanishing on the load support and landing in the base, row weights at most
`2 δ τ`, positive-weight rows only in gate or tail, and the entrance conditions: every channel
of an eigenvalue below `τy` (columns: `τx`) vanishes on the gate rows (columns). -/
structure TensorEntranceData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : ιx × ιy → F) (B : Submodule ℝ F) (ξ : F) (δ : ℝ) where
  Ax : Matrix ιx ιx ℝ
  Ay : Matrix ιy ιy ℝ
  U : Matrix ιx ιy ℝ
  ρx : ιx → ℝ
  ρy : ιy → ℝ
  τx : ℝ
  τy : ℝ
  tailx : Set ιx
  gatex : Set ιx
  taily : Set ιy
  gatey : Set ιy
  gram : ∀ p q, (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q =
    inner ℝ (φ p) (φ q)
  posDef_x : Ax.PosDef
  posDef_y : Ay.PosDef
  sparse_x : NoTailLowCoupling Ax tailx gatex
  sparse_y : NoTailLowCoupling Ay taily gatey
  solves : (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U =
    fun p => inner ℝ (φ p) ξ
  load_tail_x : ∀ t ∈ tailx, ∀ j, inner ℝ (φ (t, j)) ξ = 0
  load_tail_y : ∀ t ∈ taily, ∀ i, inner ℝ (φ (i, t)) ξ = 0
  ramp_x : ∀ i, 0 ≤ ρx i ∧ ρx i ≤ 1
  ramp_y : ∀ j, 0 ≤ ρy j ∧ ρy j ≤ 1
  load_free : ∀ p, productCutoff ρx ρy p * inner ℝ (φ p) ξ = 0
  base : ∀ p, (1 - ρx p.1) * (1 - ρy p.2) * U p.1 p.2 ≠ 0 → φ p ∈ B
  weight_x : ∀ i, rowWeight Ax ρx i ≤ 2 * δ * τy
  weight_y : ∀ j, rowWeight Ay ρy j ≤ 2 * δ * τx
  active_rows_x : ∀ i, rowWeight Ax ρx i ≠ 0 → i ∈ tailx ∨ i ∈ gatex
  active_rows_y : ∀ j, rowWeight Ay ρy j ≠ 0 → j ∈ taily ∨ j ∈ gatey
  entrance_x : ∀ k, posDef_y.posSemidef.1.eigenvalues k < τy → ∀ g ∈ gatex,
    U g ⬝ᵥ ⇑(posDef_y.posSemidef.1.eigenvectorBasis k) = 0
  entrance_y : ∀ k, posDef_x.posSemidef.1.eigenvalues k < τx → ∀ g ∈ gatey,
    Uᵀ g ⬝ᵥ ⇑(posDef_x.posSemidef.1.eigenvectorBasis k) = 0

/-- Entrance data give a tensor cutoff certificate: the channel tail step and the spectral
floor supply the active-row conditions. -/
def TensorEntranceData.toTensorCutoffCertificate {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {φ : ιx × ιy → F} {B : Submodule ℝ F} {ξ : F} {δ : ℝ}
    (data : TensorEntranceData φ B ξ δ) : TensorCutoffCertificate φ B ξ δ :=
  have hsolve : (data.Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ data.Ay) *ᵥ
      tensorVec data.U = tensorVec fun i j => inner ℝ (φ (i, j)) ξ := data.solves
  { Ax := data.Ax
    Ay := data.Ay
    U := data.U
    ρx := data.ρx
    ρy := data.ρy
    τx := data.τx
    τy := data.τy
    gram := data.gram
    symm_x := isSymm_of_posSemidef data.posDef_x.posSemidef
    symm_y := isSymm_of_posSemidef data.posDef_y.posSemidef
    psd_x := data.posDef_x.posSemidef
    psd_y := data.posDef_y.posSemidef
    solves := data.solves
    ramp_x := data.ramp_x
    ramp_y := data.ramp_y
    load_free := data.load_free
    base := data.base
    weight_x := data.weight_x
    weight_y := data.weight_y
    active_x := fun i hi => activeRow_of_entrance data.posDef_x data.posDef_y.posSemidef
      data.sparse_x hsolve (fun t ht j => data.load_tail_x t ht j) data.entrance_x
      (data.active_rows_x i hi)
    active_y := fun j hj => activeRow_of_entrance data.posDef_y data.posDef_x.posSemidef
      data.sparse_y (tensor_transpose_solve hsolve) (fun t ht i => data.load_tail_y t ht i)
      data.entrance_y (data.active_rows_y j hj) }

/-- Count constant from tensor entrance data. Take forms `QB d = ‖P_B (T d)‖²` and
`QR d = ‖P_R (T d)‖²` on a finite-dimensional source space, with `R = Rp ⊔ span φ ⊇ B`,
`Rp ⟂ span φ` resolved in the base, source dimension at most `21 n - 31`, `2 ≤ s ≤ n`, and for
every `δ ∈ (0,1)` a subspace of codimension at most `48 + 136 a / √δ` whose sources carry tensor
entrance data at level `δ`. Then at most `235 n / s` modes lie below `1/4`. -/
theorem modeCount_le_235_of_entrance_data {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (hdata : ∀ δ, 0 < δ → δ < 1 → ∃ J : Submodule ℝ D,
      (finrank ℝ D : ℝ) ≤ finrank ℝ J + thresholdBound n s δ ∧
        ∀ d ∈ J, Nonempty (TensorEntranceData φ B (T d) δ)) :
    (modeCount QB QR (1 / 4) : ℝ) ≤ 235 * n / s := by
  refine modeCount_le_235_of_cutoff_certificates T φ hortho hBR hres hQB hQR hs hsn hdim
    fun δ h0 h1 => ?_
  obtain ⟨J, hcodim, hJ⟩ := hdata δ h0 h1
  exact ⟨J, hcodim, fun d hd =>
    (hJ d hd).map fun data => data.toTensorCutoffCertificate.toCutoffCertificate h0.le⟩

/-- Trace constant from tensor entrance data. Premises: those of
`modeCount_le_235_of_entrance_data`, plus coordinates `e` in which `QR` is the Euclidean sum of
squares, hence positive definite on the source space, and `QB` has nonnegative weights `lam`.
Then the trace deficit `Σ (1 - lam i)` is at most `357 n / s`. -/
theorem trace_deficit_le_357_of_entrance_data {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {ι : Type*} [Fintype ι] (e : D ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ)
    (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2) (hR : ∀ x, QR x = ∑ i, e x i ^ 2)
    (hlam0 : ∀ i, 0 ≤ lam i)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (hdata : ∀ δ, 0 < δ → δ < 1 → ∃ J : Submodule ℝ D,
      (finrank ℝ D : ℝ) ≤ finrank ℝ J + thresholdBound n s δ ∧
        ∀ d ∈ J, Nonempty (TensorEntranceData φ B (T d) δ)) :
    ∑ i, (1 - lam i) ≤ 357 * n / s := by
  refine trace_deficit_le_357 e lam hB hR hlam0 hs hsn hdim
    (threshold_family_of_cutoff_certificates T φ hortho hBR hres hQB hQR _ fun δ h0 h1 => ?_)
  obtain ⟨J, hcodim, hJ⟩ := hdata δ h0 h1
  exact ⟨J, hcodim, fun d hd =>
    (hJ d hd).map fun data => data.toTensorCutoffCertificate.toCutoffCertificate h0.le⟩

section Equations

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {D : Type*}
  [AddCommGroup D] [Module ℝ D]

/-- Good subspace from entrance equations. On a finite-dimensional source space, if every
common solution of the functionals `f, g` carries tensor entrance data at level `δ`, their
common kernel has codimension at most `|ι| + |κ|` and its sources carry the data. -/
theorem entranceSubspace_of_equations [FiniteDimensional ℝ D] (T : D →ₗ[ℝ] F)
    (φ : ιx × ιy → F) (B : Submodule ℝ F) {δ : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → D →ₗ[ℝ] ℝ) (g : κ → D →ₗ[ℝ] ℝ)
    (hdata : ∀ d, (∀ i, f i d = 0) → (∀ k, g k d = 0) →
      Nonempty (TensorEntranceData φ B (T d) δ)) :
    (finrank ℝ D : ℝ) ≤ finrank ℝ (solutions (Sum.elim f g)) +
        ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ∧
      ∀ d ∈ solutions (Sum.elim f g), Nonempty (TensorEntranceData φ B (T d) δ) := by
  refine ⟨?_, fun d hd => ?_⟩
  · have h := finrank_le_finrank_solutions_add (Sum.elim f g)
    rw [Fintype.card_sum] at h
    exact_mod_cast h
  · have h := mem_solutions.mp hd
    exact hdata d (fun i => h (Sum.inl i)) fun k => h (Sum.inr k)

/-- Threshold family from entrance equations. Take forms `QB d = ‖P_B (T d)‖²` and
`QR d = ‖P_R (T d)‖²` on a finite-dimensional source space with `R = Rp ⊔ span φ ⊇ B`,
`Rp ⟂ span φ`, and the `Rp` part of every reference image in the base. Suppose for every
`δ ∈ (0,1)` some `mx + my ≤ r δ` functionals `f, g` on the source space have common solutions
that carry tensor entrance data at level `δ`. Then at most `r δ` modes lie below `1 - δ`. The
codimension of the solutions is proved, by `finrank_le_finrank_solutions_add`. -/
theorem threshold_family_of_entrance_equations [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    (r : ℝ → ℝ)
    (heq : ∀ δ, 0 < δ → δ < 1 → ∃ (mx my : ℕ) (f : Fin mx → D →ₗ[ℝ] ℝ)
      (g : Fin my → D →ₗ[ℝ] ℝ), ((mx + my : ℕ) : ℝ) ≤ r δ ∧
        ∀ d, (∀ i, f i d = 0) → (∀ k, g k d = 0) →
          Nonempty (TensorEntranceData φ B (T d) δ)) :
    ∀ δ, 0 < δ → δ < 1 → (modeCount QB QR (1 - δ) : ℝ) ≤ r δ := by
  refine threshold_family_of_cutoff_certificates T φ hortho hBR hres hQB hQR r fun δ h0 h1 => ?_
  obtain ⟨mx, my, f, g, hcard, hdata⟩ := heq δ h0 h1
  obtain ⟨hcodim, hJ⟩ := entranceSubspace_of_equations T φ B f g hdata
  simp only [Fintype.card_fin] at hcodim
  exact ⟨_, hcodim.trans (by linarith), fun d hd =>
    (hJ d hd).map fun data => data.toTensorCutoffCertificate.toCutoffCertificate h0.le⟩

/-- Count constant from entrance equations. Premises: the projection forms of
`threshold_family_of_entrance_equations` on a finite-dimensional source space of dimension at
most `21 n - 31`, `2 ≤ s ≤ n`, and for every `δ ∈ (0,1)` some
`mx + my ≤ 48 + 136 a / √δ` functionals on the source space whose common solutions carry tensor
entrance data at level `δ`. Then at most `235 n / s` modes lie below `1/4`. -/
theorem modeCount_le_235_of_entrance_equations [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (heq : ∀ δ, 0 < δ → δ < 1 → ∃ (mx my : ℕ) (f : Fin mx → D →ₗ[ℝ] ℝ)
      (g : Fin my → D →ₗ[ℝ] ℝ), ((mx + my : ℕ) : ℝ) ≤ thresholdBound n s δ ∧
        ∀ d, (∀ i, f i d = 0) → (∀ k, g k d = 0) →
          Nonempty (TensorEntranceData φ B (T d) δ)) :
    (modeCount QB QR (1 / 4) : ℝ) ≤ 235 * n / s :=
  modeCount_le_235_of_threshold_family hs hsn hdim
    (threshold_family_of_entrance_equations T φ hortho hBR hres hQB hQR _ heq)

/-- Trace constant from entrance equations. Premises: those of
`modeCount_le_235_of_entrance_equations`, plus coordinates `e` in which `QR` is the Euclidean
sum of squares, hence positive definite on the source space, and `QB` has nonnegative weights
`lam`. Then the trace deficit `Σ (1 - lam i)` is at most `357 n / s`. -/
theorem trace_deficit_le_357_of_entrance_equations [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {ι : Type*} [Fintype ι] (e : D ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ)
    (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2) (hR : ∀ x, QR x = ∑ i, e x i ^ 2)
    (hlam0 : ∀ i, 0 ≤ lam i)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (heq : ∀ δ, 0 < δ → δ < 1 → ∃ (mx my : ℕ) (f : Fin mx → D →ₗ[ℝ] ℝ)
      (g : Fin my → D →ₗ[ℝ] ℝ), ((mx + my : ℕ) : ℝ) ≤ thresholdBound n s δ ∧
        ∀ d, (∀ i, f i d = 0) → (∀ k, g k d = 0) →
          Nonempty (TensorEntranceData φ B (T d) δ)) :
    ∑ i, (1 - lam i) ≤ 357 * n / s :=
  trace_deficit_le_357 e lam hB hR hlam0 hs hsn hdim
    (threshold_family_of_entrance_equations T φ hortho hBR hres hQB hQR _ heq)

/-- A positive-definite `Ax` and a positive-semidefinite `Ay` make the tensor stiffness
`Ax ⊗ I + I ⊗ Ay` invertible. -/
private theorem tensorStiffness_isUnit {Ax : Matrix ιx ιx ℝ}
    {Ay : Matrix ιy ιy ℝ} (hAx : Ax.PosDef) (hAy : Ay.PosSemidef) :
    IsUnit (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  set K := Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay
  set U : Matrix ιx ιy ℝ := fun i j => (x - y) (i, j)
  have hU : tensorVec U = x - y := rfl
  have hzero : K *ᵥ tensorVec U = 0 := by
    rw [hU, Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hxy
  have henergy : ∑ j, Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) + ∑ i, U i ⬝ᵥ (Ay *ᵥ U i) = 0 := by
    rw [← longitudinalEnergy_eq, ← transverseEnergy_eq, ← dotProduct_add, ← Matrix.add_mulVec]
    change tensorVec U ⬝ᵥ (K *ᵥ tensorVec U) = 0
    rw [hzero, dotProduct_zero]
  have hx0 : ∀ j, 0 ≤ Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) := fun j => by
    simpa using hAx.posSemidef.dotProduct_mulVec_nonneg (Uᵀ j)
  have hy0 : ∀ i, 0 ≤ U i ⬝ᵥ (Ay *ᵥ U i) := fun i => by
    simpa using hAy.dotProduct_mulVec_nonneg (U i)
  have hsx : ∑ j, Uᵀ j ⬝ᵥ (Ax *ᵥ Uᵀ j) = 0 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hx0 j
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hy0 i
    linarith
  have hcol (j : ιy) : Uᵀ j = 0 := by
    by_contra hj
    have hpos := hAx.dotProduct_mulVec_pos hj
    rw [star_trivial] at hpos
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) => hx0 j).mp hsx j
      (Finset.mem_univ j)
    linarith
  funext p
  obtain ⟨i, j⟩ := p
  have h := congrFun (hcol j) i
  simp only [Matrix.transpose_apply, Pi.zero_apply, U, Pi.sub_apply] at h
  exact sub_eq_zero.mp h

/-- The functional `d ↦ ⟨c d (g, ·), v⟩`: row `g` of the coefficients against `v`. -/
def rowFunctional (c : D →ₗ[ℝ] (ιx × ιy → ℝ)) (g : ιx) (v : ιy → ℝ) : D →ₗ[ℝ] ℝ where
  toFun d := (fun j => c d (g, j)) ⬝ᵥ v
  map_add' a b := by simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- The functional `d ↦ ⟨c d (·, g), v⟩`: column `g` of the coefficients against `v`. -/
def colFunctional (c : D →ₗ[ℝ] (ιx × ιy → ℝ)) (g : ιy) (v : ιx → ℝ) : D →ₗ[ℝ] ℝ where
  toFun d := (fun i => c d (i, g)) ⬝ᵥ v
  map_add' a b := by simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- Entrance frame at level `δ` for the source map `T`: the fields of `TensorEntranceData`
other than the coefficients and the entrance conditions, with the load conditions for every
source. Positive-definite factors `Ax, Ay` without tail-to-low coupling whose tensor sum is the
Gram of `φ`; for every source `d`, loads `⟪φ p, T d⟫` zero on tail rows and columns and under
the product cutoff; ramps in `[0, 1]`; every generator where the cutoff complement
`(1 - ρx)(1 - ρy)` is nonzero in the base; row weights at most `2 δ τ`; and positive-weight
rows in gate or tail. -/
structure TensorEntranceFrame (φ : ιx × ιy → F) (B : Submodule ℝ F) (T : D →ₗ[ℝ] F)
    (δ : ℝ) where
  Ax : Matrix ιx ιx ℝ
  Ay : Matrix ιy ιy ℝ
  ρx : ιx → ℝ
  ρy : ιy → ℝ
  τx : ℝ
  τy : ℝ
  tailx : Set ιx
  gatex : Finset ιx
  taily : Set ιy
  gatey : Finset ιy
  gram : ∀ p q, (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) p q =
    inner ℝ (φ p) (φ q)
  posDef_x : Ax.PosDef
  posDef_y : Ay.PosDef
  sparse_x : NoTailLowCoupling Ax tailx (gatex : Set ιx)
  sparse_y : NoTailLowCoupling Ay taily (gatey : Set ιy)
  load_tail_x : ∀ d, ∀ t ∈ tailx, ∀ j, inner ℝ (φ (t, j)) (T d) = 0
  load_tail_y : ∀ d, ∀ t ∈ taily, ∀ i, inner ℝ (φ (i, t)) (T d) = 0
  ramp_x : ∀ i, 0 ≤ ρx i ∧ ρx i ≤ 1
  ramp_y : ∀ j, 0 ≤ ρy j ∧ ρy j ≤ 1
  load_free : ∀ d p, productCutoff ρx ρy p * inner ℝ (φ p) (T d) = 0
  base : ∀ p, (1 - ρx p.1) * (1 - ρy p.2) ≠ 0 → φ p ∈ B
  weight_x : ∀ i, rowWeight Ax ρx i ≤ 2 * δ * τy
  weight_y : ∀ j, rowWeight Ay ρy j ≤ 2 * δ * τx
  active_rows_x : ∀ i, rowWeight Ax ρx i ≠ 0 → i ∈ tailx ∨ i ∈ gatex
  active_rows_y : ∀ j, rowWeight Ay ρy j ≠ 0 → j ∈ taily ∨ j ∈ gatey

namespace TensorEntranceFrame

variable {φ : ιx × ιy → F} {B : Submodule ℝ F} {T : D →ₗ[ℝ] F} {δ : ℝ}
  (fr : TensorEntranceFrame φ B T δ)

/-- Reference coefficients of a source `d`: the tensor stiffness inverse applied to the load
`⟪φ p, T d⟫`. -/
def coeff : D →ₗ[ℝ] (ιx × ιy → ℝ) :=
  (fr.Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ fr.Ay)⁻¹.mulVecLin ∘ₗ
    LinearMap.pi fun p => innerₛₗ ℝ (φ p) ∘ₗ T

/-- The reference coefficients solve the tensor equation against the load. -/
theorem coeff_solves (d : D) :
    (fr.Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ fr.Ay) *ᵥ fr.coeff d =
      fun p => inner ℝ (φ p) (T d) := by
  have hK := tensorStiffness_isUnit fr.posDef_x fr.posDef_y.posSemidef
  have hload : (LinearMap.pi fun p => innerₛₗ ℝ (φ p) ∘ₗ T) d =
      fun p => inner ℝ (φ p) (T d) := by
    funext p
    simp
  rw [coeff, LinearMap.comp_apply, Matrix.mulVecLin_apply, hload, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK), Matrix.one_mulVec]

/-- Index of the `x` entrance equations: a channel of `Ay` below `τy` and a gate row. -/
abbrev IndexX : Type _ :=
  {k : ιy // fr.posDef_y.posSemidef.1.eigenvalues k < fr.τy} × fr.gatex

/-- Index of the `y` entrance equations: a channel of `Ax` below `τx` and a gate column. -/
abbrev IndexY : Type _ :=
  {k : ιx // fr.posDef_x.posSemidef.1.eigenvalues k < fr.τx} × fr.gatey

/-- The `x` entrance equation of a low `Ay` channel `k` and a gate row `g`: row `g` of the
reference coefficients against the eigenvector `k`. -/
def equationX (a : fr.IndexX) : D →ₗ[ℝ] ℝ :=
  rowFunctional fr.coeff a.2 ⇑(fr.posDef_y.posSemidef.1.eigenvectorBasis a.1.1)

/-- The `y` entrance equation of a low `Ax` channel `k` and a gate column `g`: column `g` of
the reference coefficients against the eigenvector `k`. -/
def equationY (a : fr.IndexY) : D →ₗ[ℝ] ℝ :=
  colFunctional fr.coeff a.2 ⇑(fr.posDef_x.posSemidef.1.eigenvectorBasis a.1.1)

/-- Number of entrance equations: gate rows times the eigenvalues of `Ay` below `τy`, plus gate
columns times the eigenvalues of `Ax` below `τx`, with multiplicity. -/
def entranceCount : ℕ :=
  fr.gatex.card * Fintype.card {k : ιy // fr.posDef_y.posSemidef.1.eigenvalues k < fr.τy} +
    fr.gatey.card * Fintype.card {k : ιx // fr.posDef_x.posSemidef.1.eigenvalues k < fr.τx}

/-- The entrance equations number `entranceCount`. -/
theorem card_index : Fintype.card fr.IndexX + Fintype.card fr.IndexY = fr.entranceCount := by
  simp only [IndexX, IndexY, entranceCount, Fintype.card_prod, Fintype.card_coe]
  ring

/-- A common solution of the entrance equations carries tensor entrance data, with the
reference coefficients `coeff d`. -/
def entranceData (d : D) (hx : ∀ a, fr.equationX a d = 0) (hy : ∀ a, fr.equationY a d = 0) :
    TensorEntranceData φ B (T d) δ where
  Ax := fr.Ax
  Ay := fr.Ay
  U := fun i j => fr.coeff d (i, j)
  ρx := fr.ρx
  ρy := fr.ρy
  τx := fr.τx
  τy := fr.τy
  tailx := fr.tailx
  gatex := fr.gatex
  taily := fr.taily
  gatey := fr.gatey
  gram := fr.gram
  posDef_x := fr.posDef_x
  posDef_y := fr.posDef_y
  sparse_x := fr.sparse_x
  sparse_y := fr.sparse_y
  solves := fr.coeff_solves d
  load_tail_x := fr.load_tail_x d
  load_tail_y := fr.load_tail_y d
  ramp_x := fr.ramp_x
  ramp_y := fr.ramp_y
  load_free := fr.load_free d
  base := fun p h => fr.base p (left_ne_zero_of_mul h)
  weight_x := fr.weight_x
  weight_y := fr.weight_y
  active_rows_x := fr.active_rows_x
  active_rows_y := fr.active_rows_y
  entrance_x := fun k hk g hg => hx (⟨k, hk⟩, ⟨g, hg⟩)
  entrance_y := fun k hk g hg => hy (⟨k, hk⟩, ⟨g, hg⟩)

/-- The entrance equations of a frame, reindexed by `Fin`: `entranceCount` functionals on the
source space whose common solutions carry tensor entrance data. -/
theorem exists_equations : ∃ (mx my : ℕ) (f : Fin mx → D →ₗ[ℝ] ℝ) (g : Fin my → D →ₗ[ℝ] ℝ),
    mx + my = fr.entranceCount ∧ ∀ d, (∀ i, f i d = 0) → (∀ k, g k d = 0) →
      Nonempty (TensorEntranceData φ B (T d) δ) := by
  refine ⟨Fintype.card fr.IndexX, Fintype.card fr.IndexY,
    fun i => fr.equationX ((Fintype.equivFin _).symm i),
    fun k => fr.equationY ((Fintype.equivFin _).symm k), fr.card_index, fun d hf hg => ?_⟩
  refine ⟨fr.entranceData d (fun a => ?_) fun a => ?_⟩
  · simpa using hf (Fintype.equivFin _ a)
  · simpa using hg (Fintype.equivFin _ a)

end TensorEntranceFrame

/-- Count constant from entrance frames. Premises: the projection forms of
`threshold_family_of_entrance_equations` on a finite-dimensional source space of dimension at
most `21 n - 31`, `2 ≤ s ≤ n`, and for every `δ ∈ (0,1)` an entrance frame at level `δ` whose
entrance count is at most `48 + 136 a / √δ`. The entrance equations and the entrance data on
their solutions are constructed, and their codimension is proved. Then at most `235 n / s`
modes lie below `1/4`. -/
theorem modeCount_le_235_of_entrance_frames [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (hframe : ∀ δ, 0 < δ → δ < 1 → ∃ fr : TensorEntranceFrame φ B T δ,
      (fr.entranceCount : ℝ) ≤ thresholdBound n s δ) :
    (modeCount QB QR (1 / 4) : ℝ) ≤ 235 * n / s := by
  refine modeCount_le_235_of_entrance_equations T φ hortho hBR hres hQB hQR hs hsn hdim
    fun δ h0 h1 => ?_
  obtain ⟨fr, hfr⟩ := hframe δ h0 h1
  obtain ⟨mx, my, f, g, hcard, hdata⟩ := fr.exists_equations
  exact ⟨mx, my, f, g, by rw [hcard]; exact hfr, hdata⟩

/-- Trace constant from entrance frames. Premises: those of
`modeCount_le_235_of_entrance_frames`, plus coordinates `e` in which `QR` is the Euclidean sum
of squares, hence positive definite on the source space, and `QB` has nonnegative weights
`lam`. Then the trace deficit `Σ (1 - lam i)` is at most `357 n / s`. -/
theorem trace_deficit_le_357_of_entrance_frames [FiniteDimensional ℝ D]
    {QB QR : QuadraticForm ℝ D} (T : D →ₗ[ℝ] F) (φ : ιx × ιy → F) {B Rp : Submodule ℝ F}
    [B.HasOrthogonalProjection] [Rp.HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    [(Rp ⊔ Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection]
    (hortho : Rp ≤ (Submodule.span ℝ (Set.range φ))ᗮ)
    (hBR : B ≤ Rp ⊔ Submodule.span ℝ (Set.range φ)) (hres : ∀ d, Rp.starProjection (T d) ∈ B)
    (hQB : ∀ d, QB d = ‖B.starProjection (T d)‖ ^ 2)
    (hQR : ∀ d, QR d = ‖(Rp ⊔ Submodule.span ℝ (Set.range φ)).starProjection (T d)‖ ^ 2)
    {ι : Type*} [Fintype ι] (e : D ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ)
    (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2) (hR : ∀ x, QR x = ∑ i, e x i ^ 2)
    (hlam0 : ∀ i, 0 ≤ lam i)
    {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hdim : (finrank ℝ D : ℝ) ≤ reducedDim n)
    (hframe : ∀ δ, 0 < δ → δ < 1 → ∃ fr : TensorEntranceFrame φ B T δ,
      (fr.entranceCount : ℝ) ≤ thresholdBound n s δ) :
    ∑ i, (1 - lam i) ≤ 357 * n / s := by
  refine trace_deficit_le_357_of_entrance_equations T φ hortho hBR hres hQB hQR e lam hB hR
    hlam0 hs hsn hdim fun δ h0 h1 => ?_
  obtain ⟨fr, hfr⟩ := hframe δ h0 h1
  obtain ⟨mx, my, f, g, hcard, hdata⟩ := fr.exists_equations
  exact ⟨mx, my, f, g, by rw [hcard]; exact hfr, hdata⟩

end Equations

end Tensor

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
