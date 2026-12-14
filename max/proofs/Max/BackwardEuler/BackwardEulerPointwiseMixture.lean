import Max.BackwardEuler.BackwardEulerCoupledMoments
import Max.Remeshing.RemeshingProjectionContraction

/-! # Coupled flow mixtures at a fixed initial state

For two commensurate spectra, the endpoint at one initial state is determined by
one signed moment equation per final eigenvector. The same finite law must satisfy
every row. A lower bound on the product of the two base coordinates bounds the
total physical duration of every atom of positive mass.
-/

namespace Max.BackwardEulerCoupled

open LossRelative Matrix
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Convex combinations of chronological endpoints from `x` with a shared total deadline. -/
def pointwiseTimeHull (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (H : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  convexHull ℝ {y | ∃ t : ℝ≥0 × ℝ≥0, (t.1 : ℝ) + t.2 ≤ H ∧ exactPair A B t x = y}

theorem mem_pointwiseTimeHull_iff {A B : Matrix ι ι ℝ} {x y : EuclideanSpace ℝ ι} {H : ℝ} :
    y ∈ pointwiseTimeHull A B x H ↔
      ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∀ k, ((t k).1 : ℝ) + (t k).2 ≤ H) ∧
        ∑ k, w k • exactPair A B (t k) x = y := by
  rw [pointwiseTimeHull, mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨K, inst, w, z, hw, mass, hz, eq⟩
    choose t ht he using hz
    exact ⟨K, inst, w, t, hw, mass, ht, by simpa only [he] using eq⟩
  · rintro ⟨K, inst, w, t, hw, mass, ht, eq⟩
    exact ⟨K, inst, w, fun k => exactPair A B (t k) x, hw, mass, fun k => ⟨t k, ht k, rfl⟩, eq⟩

/-- The deadline only constrains positive-mass atoms. -/
theorem mem_pointwiseTimeHull_of_mixture [Fintype κ] {A B : Matrix ι ι ℝ}
    {x y : EuclideanSpace ℝ ι} {H : ℝ} (w : κ → ℝ) (t : κ → ℝ≥0 × ℝ≥0)
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (ht : ∀ k, 0 < w k → ((t k).1 : ℝ) + (t k).2 ≤ H)
    (eq : ∑ k, w k • exactPair A B (t k) x = y) : y ∈ pointwiseTimeHull A B x H := by
  rw [← eq, ← finsum_eq_sum_of_fintype, pointwiseTimeHull]
  apply (convex_convexHull ℝ _).finsum_mem hw (by rwa [finsum_eq_sum_of_fintype])
  intro k hk
  exact subset_convexHull ℝ _ ⟨t k, ht k (lt_of_le_of_ne (hw k) (Ne.symm hk)), rfl⟩

/-- A squared linear read bounded by energy drop on the same exact schedules
transfers to every fixed-state endpoint in their convex hull. -/
theorem read_sq_le_of_mem_pointwiseTimeHull {A B : Matrix ι ι ℝ} {x y : EuclideanSpace ℝ ι}
    {H : ℝ} (hy : y ∈ pointwiseTimeHull A B x H) (g : EuclideanSpace ℝ ι) {c : ℝ}
    (hc : 0 ≤ c) (cap : ∀ t : ℝ≥0 × ℝ≥0, (t.1 : ℝ) + t.2 ≤ H →
      ⟪g, exactPair A B t x - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖exactPair A B t x‖ ^ 2)) :
    ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have convex : Convex ℝ {z | ⟪g, z - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖z‖ ^ 2)} := by
    refine convex_iff_add_mem.mpr ?_
    intro a ha b hb t u ht hu htu
    obtain rfl : u = 1 - t := by linarith
    exact Max.RemeshingProjectionContraction.read_sq_le_segment g x a b hc ht (by linarith) ha hb
  refine convexHull_min ?_ convex hy
  rintro _ ⟨t, ht, rfl⟩
  exact cap t ht

/-- The centered row polynomial in mixed eigenbasis coordinates. `C j i` is the
signed overlap and `z i` is the initial state's first-basis coordinate. -/
def coordinateRowResidual (C : ι → ι → ℝ) (z : ι → ℝ) (a b : ι → ℕ) (β : ℝ)
    (h : ℝ≥0 × ℝ≥0) (u v : ℝ) (j : ι) : ℝ :=
  ∑ i, (C j i * z i) * (u ^ a i * v ^ b j -
    (1 + (h.1 : ℝ) * (β * (a i : ℝ)))⁻¹ * (1 + (h.2 : ℝ) * (β * (b j : ℝ)))⁻¹)

/-- The row of the exact endpoint minus the Euler endpoint for one submitted state. -/
def stateRowResidual (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (a b : ι → ℕ) (β : ℝ) (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι)
    (u v : ℝ) (j : ι) : ℝ :=
  coordinateRowResidual (fun j i => ⟪V j, U i⟫_ℝ) (fun i => ⟪U i, x⟫_ℝ) a b β h u v j

/-- Base coordinate for a physical time at spectral spacing `β`. -/
def scaledDecay (β : ℝ) (t : ℝ≥0) : ℝ := Real.exp (-((t : ℝ) * β))

private theorem exp_rate_nat (β : ℝ) (t : ℝ≥0) (n : ℕ) :
    Real.exp (-((t : ℝ) * (β * (n : ℝ)))) = scaledDecay β t ^ n := by
  rw [scaledDecay, ← Real.exp_nat_mul]
  congr 1
  ring

omit [DecidableEq ι] in
private theorem pair_apply_row (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (S T : Module.End ℝ (EuclideanSpace ℝ ι)) (p q : ι → ℝ) (hT : T.IsSymmetric)
    (hu : ∀ i, S (U i) = p i • U i) (hv : ∀ j, T (V j) = q j • V j)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    ⟪V j, (T.comp S) x⟫_ℝ = ∑ i, (⟪V j, U i⟫_ℝ * ⟪U i, x⟫_ℝ) * (p i * q j) := by
  have entry (i : ι) : ⟪V j, (T.comp S) (U i)⟫_ℝ = (p i * q j) * ⟪V j, U i⟫_ℝ := by
    rw [LinearMap.comp_apply, ← hT, hu, hv, real_inner_smul_left, real_inner_smul_right]
    ring
  calc
    _ = ⟪V j, (T.comp S) (∑ i, ⟪U i, x⟫_ℝ • U i)⟫_ℝ :=
      congrArg (fun y => ⟪V j, (T.comp S) y⟫_ℝ) (U.sum_repr' x).symm
    _ = _ := by
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, entry]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Each signed polynomial is the corresponding final-basis coordinate of the
physical endpoint error. Eigenvalues may repeat or vanish. -/
theorem stateRowResidual_eq_inner {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h t : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) (j : ι) :
    stateRowResidual U V a b β h x (scaledDecay β t.1) (scaledDecay β t.2) j =
      ⟪V j, exactPair A B t x - eulerPair A B h x⟫_ℝ := by
  have exactRow := pair_apply_row U V (exactFlow A t.1) (exactFlow B t.2)
    (fun i => scaledDecay β t.1 ^ a i) (fun j => scaledDecay β t.2 ^ b j)
    (exactFlow_isSymmetric hB _) (fun i => by rw [exactFlow_apply_of_eigen _ (eu i), exp_rate_nat])
    (fun j => by rw [exactFlow_apply_of_eigen _ (ev j), exp_rate_nat]) x j
  have eulerRow := pair_apply_row U V (implicitEuler A h.1) (implicitEuler B h.2)
    (fun i => (1 + (h.1 : ℝ) * (β * (a i : ℝ)))⁻¹)
    (fun j => (1 + (h.2 : ℝ) * (β * (b j : ℝ)))⁻¹) (implicitEuler_isSymmetric hB _)
    (fun i => implicitEuler_apply_of_eigen hA _ (mul_nonneg hβ (Nat.cast_nonneg _)) (eu i))
    (fun j => implicitEuler_apply_of_eigen hB _ (mul_nonneg hβ (Nat.cast_nonneg _)) (ev j)) x j
  simp only [stateRowResidual, coordinateRowResidual, inner_sub_right, exactPair, eulerPair,
    exactRow, eulerRow, mul_sub, Finset.sum_sub_distrib]

/-- With mass one, the mixture reproduces the Euler endpoint at `x` exactly when
the same law makes all centered output rows vanish. -/
theorem pointwise_mixture_iff_rowResidual [Fintype κ] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) (w : κ → ℝ) (t : κ → ℝ≥0 × ℝ≥0)
    (mass : ∑ k, w k = 1) :
    (∑ k, w k • exactPair A B (t k) x) = eulerPair A B h x ↔
      ∀ j, ∑ k, w k * stateRowResidual U V a b β h x
        (scaledDecay β (t k).1) (scaledDecay β (t k).2) j = 0 := by
  have row (j : ι) : (∑ k, w k * stateRowResidual U V a b β h x
      (scaledDecay β (t k).1) (scaledDecay β (t k).2) j) =
      ⟪V j, ∑ k, w k • exactPair A B (t k) x⟫_ℝ - ⟪V j, eulerPair A B h x⟫_ℝ := by
    simp only [stateRowResidual_eq_inner hA hB U V a b hβ eu ev, inner_sub_right, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul, inner_sum, real_inner_smul_right]
  simp_rw [row, sub_eq_zero]
  constructor
  · intro eq j
    rw [eq]
  · intro rows
    apply V.repr.injective
    ext j
    simpa only [OrthonormalBasis.repr_apply_apply] using rows j

/-- A base node specifies the finite duration `-log u / β`, with zero duration at `u = 1`. -/
def nodeTime {β : ℝ} (hβ : 0 < β) (u : ℝ) (hu : u ∈ Set.Ioc 0 1) : ℝ≥0 :=
  ⟨-Real.log u / β, div_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)) hβ.le⟩

@[simp] theorem scaledDecay_nodeTime {β : ℝ} (hβ : 0 < β) (u : ℝ) (hu : u ∈ Set.Ioc 0 1) :
    scaledDecay β (nodeTime hβ u hu) = u := by
  change Real.exp (-(-Real.log u / β * β)) = u
  rw [div_mul_cancel₀ _ hβ.ne', neg_neg, Real.exp_log hu.1]

/-- A product cutoff is equivalent to the additive physical deadline at common spacing. -/
theorem nodeTime_add_le_iff {β q u v : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hu : u ∈ Set.Ioc 0 1) (hv : v ∈ Set.Ioc 0 1) :
    (nodeTime hβ u hu : ℝ) + nodeTime hβ v hv ≤ -Real.log q / β ↔ q ≤ u * v := by
  change -Real.log u / β + -Real.log v / β ≤ -Real.log q / β ↔ _
  rw [← add_div, div_le_div_iff_of_pos_right hβ, ← neg_add, neg_le_neg_iff,
    ← Real.log_mul hu.1.ne' hv.1.ne', Real.log_le_log_iff hq (mul_pos hu.1 hv.1)]

/-- A normalized submitted law reproduces the complete endpoint at `x` when its
rows vanish. The displayed times can be used directly for chronological replay. -/
theorem pointwise_mixture_of_rowResidual [Fintype κ] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 < β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) (w u v : κ → ℝ)
    (hu : ∀ k, u k ∈ Set.Ioc 0 1) (hv : ∀ k, v k ∈ Set.Ioc 0 1)
    (mass : ∑ k, w k = 1)
    (rows : ∀ j, ∑ k, w k * stateRowResidual U V a b β h x (u k) (v k) j = 0) :
    ∑ k, w k • exactPair A B (nodeTime hβ (u k) (hu k), nodeTime hβ (v k) (hv k)) x =
      eulerPair A B h x := by
  apply (pointwise_mixture_iff_rowResidual hA hB U V a b hβ.le eu ev h x w
    (fun k => (nodeTime hβ (u k) (hu k), nodeTime hβ (v k) (hv k))) mass).2
  simpa only [scaledDecay_nodeTime] using rows

/-- Verifying the joint cutoff on every positive-weight atom and the centered
rows at one initial state gives that state's deadline-bounded endpoint certificate. -/
theorem eulerPair_mem_pointwiseTimeHull_of_rowResidual [Fintype κ] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 < β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) (w u v : κ → ℝ)
    (hu : ∀ k, u k ∈ Set.Ioc 0 1) (hv : ∀ k, v k ∈ Set.Ioc 0 1)
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1) {q : ℝ} (hq : 0 < q)
    (support : ∀ k, 0 < w k → q ≤ u k * v k)
    (rows : ∀ j, ∑ k, w k * stateRowResidual U V a b β h x (u k) (v k) j = 0) :
    eulerPair A B h x ∈ pointwiseTimeHull A B x (-Real.log q / β) := by
  apply mem_pointwiseTimeHull_of_mixture w
    (fun k => (nodeTime hβ (u k) (hu k), nodeTime hβ (v k) (hv k))) hw mass
  · exact fun k hk => (nodeTime_add_le_iff hβ hq (hu k) (hv k)).2 (support k hk)
  · exact pointwise_mixture_of_rowResidual hA hB U V a b hβ eu ev h x w u v hu hv mass rows

/-- info: 'Max.BackwardEulerCoupled.pointwise_mixture_iff_rowResidual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_mixture_iff_rowResidual

/-- info: 'Max.BackwardEulerCoupled.eulerPair_mem_pointwiseTimeHull_of_rowResidual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPair_mem_pointwiseTimeHull_of_rowResidual

/-- info: 'Max.BackwardEulerCoupled.read_sq_le_of_mem_pointwiseTimeHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_mem_pointwiseTimeHull

end

end Max.BackwardEulerCoupled
