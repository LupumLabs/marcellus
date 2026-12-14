import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-! Exact finite-moment ambiguity and one-sided endpoint accounting for directional laws.
The examples live on finite spectra in the unit interval. The two loads have the same
polynomial expectations on a common spectrum, including the same total mass. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.MovingWindows

noncomputable section

open Filter Topology Polynomial

/-- Expectation for a finite spectral table. For a unit load its weights are its squared
coordinates in the eigenbasis. -/
def expectation {I : Type*} [Fintype I] (node mass : I → ℝ) (test : ℝ → ℝ) : ℝ :=
  ∑ i, mass i * test (node i)

def IsProbability {I : Type*} [Fintype I] (mass : I → ℝ) : Prop :=
  (∀ i, 0 ≤ mass i) ∧ ∑ i, mass i = 1

/-- The inclusive interval with an arbitrary weight on it. -/
def window (a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then w x else 0

/-- Two probability laws on one diagonal spectrum. All moments through degree `N` agree,
but only the first law sees the closed band. Every bit of its band mass is at `edge`. -/
structure MomentTwins (I : Type*) [Fintype I] (N : ℕ) (a b edge ε : ℝ) where
  node : I → ℝ
  hit : I → ℝ
  miss : I → ℝ
  unit_interval : ∀ i, node i ∈ Set.Icc 0 1
  hit_probability : IsProbability hit
  miss_probability : IsProbability miss
  matching : ∀ p : ℝ[X], p.natDegree ≤ N →
    expectation node hit p.eval = expectation node miss p.eval
  edgeMass : ℝ
  edgeMass_pos : 0 < edgeMass
  edgeMass_gt : 1 - ε < edgeMass
  hit_window : ∀ w, expectation node hit (window a b w) = edgeMass * w edge
  miss_window : ∀ w, expectation node miss (window a b w) = 0

private abbrev Rows (N : ℕ) := Fin (N + 1)

private def cardinalRow {N : ℕ} (v : Rows N → ℝ) (i : Rows N) (y : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ v i).eval y

private theorem interpolation {N : ℕ} {v : Rows N → ℝ} (hv : Function.Injective v)
    (y : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    ∑ i, cardinalRow v i y * p.eval (v i) = p.eval y := by
  have hd : p.degree < ↑(Finset.univ : Finset (Rows N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have h := congrArg (fun q : ℝ[X] => q.eval y) (Lagrange.eq_interpolate hv.injOn hd)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, cardinalRow, mul_comm] using h.symm

private theorem cardinalRow_at {N : ℕ} {v : Rows N → ℝ} (hv : Function.Injective v)
    (i : Rows N) : cardinalRow v i (v 0) = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [cardinalRow, Lagrange.eval_basis_self hv.injOn]
  · simp [cardinalRow, hi, Lagrange.eval_basis_of_ne]

private theorem split_interpolation {N : ℕ} {v : Rows N → ℝ} (hv : Function.Injective v)
    (y : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    ∑ i, max (cardinalRow v i y) 0 * p.eval (v i) =
      p.eval y + ∑ i, max (-cardinalRow v i y) 0 * p.eval (v i) := by
  apply sub_eq_iff_eq_add.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  exact interpolation hv y p hp

/-- A path starts at a cut and immediately enters the exterior of the closed band.
Interpolation nodes along this path give exact positive moment controls at any degree. -/
private theorem twins_on_path (N : ℕ) {a b ε : ℝ} (hε : 0 < ε)
    (s : ℝ → ℝ) (hs : Continuous s) (hinj : Function.Injective s)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, s t ∈ Set.Icc 0 1)
    (hcut : s 0 ∈ Set.Icc a b)
    (hout : ∀ t ∈ Set.Ioc (0 : ℝ) 1, s t ∉ Set.Icc a b) :
    Nonempty (MomentTwins (Option (Rows N)) N a b (s 0) ε) := by
  classical
  let t (i : Rows N) : ℝ := (i.val : ℝ) / (N + 1 : ℝ)
  have hd : 0 < (N + 1 : ℝ) := by positivity
  have t₀ : t 0 = 0 := by simp [t]
  have ht (i : Rows N) : t i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr ?_⟩
    exact_mod_cast i.isLt.le
  have htpos {i : Rows N} (hi : i ≠ 0) : 0 < t i :=
    div_pos (Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hi)) hd
  let v (i : Rows N) : ℝ := s (t i)
  have hv : Function.Injective v := by
    intro i j hij
    have h := (div_left_inj' hd.ne').mp (hinj hij : t i = t j)
    exact Fin.ext (Nat.cast_inj.mp h)
  let plus (z : ℝ) (i : Rows N) := max (cardinalRow v i (s z)) 0
  let minus (z : ℝ) (i : Rows N) := max (-cardinalRow v i (s z)) 0
  let total (z : ℝ) := 1 + ∑ i, minus z i
  have htot (z : ℝ) : 0 < total z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hs₀ : s 0 = v 0 := by simp [v, t₀]
  have hp₀ : plus 0 0 = 1 := by simp [plus, hs₀, cardinalRow_at hv]
  have hminus (i : Rows N) : minus 0 i = 0 := by
    by_cases hi : i = 0 <;> simp [minus, hs₀, cardinalRow_at hv, hi]
  have htot₀ : total 0 = 1 := by simp [total, hminus]
  have hrow (i : Rows N) : Continuous (fun z => cardinalRow v i (s z)) :=
    (Lagrange.basis Finset.univ v i).continuous.comp hs
  have hplus : Continuous (fun z => plus z 0) := (hrow 0).max continuous_const
  have htotal : Continuous total :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (hrow i).neg.max continuous_const)
  have hratio : Continuous (fun z => plus z 0 / total z) :=
    hplus.div htotal fun z => (htot z).ne'
  have hr₀ : plus 0 0 / total 0 = 1 := by rw [hp₀, htot₀, div_one]
  have hr : ∀ᶠ z in 𝓝 (0 : ℝ), 1 - ε < plus z 0 / total z :=
    continuousAt_const.eventually_lt hratio.continuousAt (by rw [hr₀]; linarith)
  have hp : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < plus z 0 :=
    continuousAt_const.eventually_lt hplus.continuousAt (by rw [hp₀]; norm_num)
  have hzprec : ∀ᶠ z in 𝓝[>] (0 : ℝ),
      (1 - ε < plus z 0 / total z) ∧ 0 < plus z 0 ∧ z < 1 ∧ 0 < z := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨z, hzlarge, hzplus, hzsmall, hzpos⟩ := hzprec.exists
  have hm₀ : minus z 0 = 0 := by
    have hc : 0 < cardinalRow v 0 (s z) := (lt_max_iff.mp hzplus).resolve_right (lt_irrefl 0)
    exact max_eq_right (neg_nonpos.mpr hc.le)
  have hsum : ∑ i, plus z i = total z := by
    simpa only [Polynomial.eval_one, mul_one, plus, minus, total] using
      split_interpolation hv (s z) (1 : ℝ[X]) (by simp)
  let node : Option (Rows N) → ℝ := fun i => i.elim (s z) v
  let hit : Option (Rows N) → ℝ := fun i => i.elim 0 (plus z) / total z
  let miss : Option (Rows N) → ℝ := fun i => i.elim 1 (minus z) / total z
  have hband {i : Rows N} (hi : i ≠ 0) : v i ∉ Set.Icc a b :=
    hout (t i) ⟨htpos hi, (ht i).2⟩
  have hzout := hout z ⟨hzpos, hzsmall.le⟩
  have only_edge (w : ℝ → ℝ) (u : Rows N → ℝ) :
      ∑ i, u i * window a b w (v i) = u 0 * w (s 0) := by
    rw [Finset.sum_eq_single (0 : Rows N)]
    · simp only [← hs₀, window, if_pos hcut]
    · intro i _ hi
      simp [window, hband hi]
    · simp
  refine ⟨⟨node, hit, miss, ?_, ?_, ?_, ?_, plus z 0 / total z,
    div_pos hzplus (htot z), hzlarge, ?_, ?_⟩⟩
  · rintro (_ | i)
    · exact hunit z ⟨hzpos.le, hzsmall.le⟩
    · exact hunit (t i) (ht i)
  · constructor
    · rintro (_ | i)
      · exact div_nonneg le_rfl (htot z).le
      · exact div_nonneg (le_max_right _ _) (htot z).le
    · simp [hit, Fintype.sum_option, ← Finset.sum_div, hsum, (htot z).ne']
  · constructor
    · rintro (_ | i)
      · exact div_nonneg zero_le_one (htot z).le
      · exact div_nonneg (le_max_right _ _) (htot z).le
    · simp only [miss, ← Finset.sum_div, Fintype.sum_option, Option.elim, total,
        div_self (htot z).ne']
  · intro p hp
    simp only [expectation, hit, miss, node, Fintype.sum_option, Option.elim, zero_mul,
      zero_add, div_mul_eq_mul_div, one_mul, ← Finset.sum_div]
    exact congrArg (fun x => x / total z) (split_interpolation hv (s z) p hp)
  · intro w
    simp only [expectation, hit, node, Fintype.sum_option, Option.elim, zero_mul,
      zero_add, div_mul_eq_mul_div, ← Finset.sum_div, only_edge]
  · intro w
    simp only [expectation, miss, node, Fintype.sum_option, Option.elim, window, if_neg hzout,
      mul_zero, zero_add]
    change ∑ i, (minus z i / total z) * window a b w (v i) = 0
    rw [only_edge, hm₀, zero_div, zero_mul]

abbrev lower : ℝ := 1 / 20
abbrev upper : ℝ := 2299 / 10000

/-- For every finite degree, exact moment equality permits a gap arbitrarily close to the
entire unit mass at either inclusive band cut. The same construction handles every weight. -/
theorem exact_moments_at_either_cut (N : ℕ) {ε edge : ℝ} (hε : 0 < ε)
    (hedge : edge = lower ∨ edge = upper) :
    Nonempty (MomentTwins (Option (Fin (N + 1))) N lower upper edge ε) := by
  rcases hedge with rfl | rfl
  · let s (z : ℝ) := lower - z / 40
    have h := twins_on_path N (a := lower) (b := upper) hε s (by fun_prop)
      (fun x y hxy => by dsimp [s] at hxy; linarith)
      (fun z hz => ⟨by dsimp [s]; linarith [hz.2], by dsimp [s]; linarith [hz.1]⟩)
      (by norm_num [s, Set.mem_Icc])
      (fun z hz hm => by have := hm.1; dsimp [s] at this; linarith [hz.1])
    simpa [s] using h
  · let s (z : ℝ) := upper + z / 40
    have h := twins_on_path N (a := lower) (b := upper) hε s (by fun_prop)
      (fun x y hxy => by dsimp [s] at hxy; linarith)
      (fun z hz => ⟨by dsimp [s]; linarith [hz.1], by dsimp [s]; linarith [hz.2]⟩)
      (by norm_num [s, Set.mem_Icc])
      (fun z hz hm => by have := hm.2; dsimp [s] at this; linarith [hz.1])
    simpa [s] using h

/-- Continuous extension of `(1 - x) / x` from `[lower, upper]`. -/
def exteriorWeight (x : ℝ) : ℝ :=
  (1 - max lower (min upper x)) / max lower (min upper x)

theorem exteriorWeight_on_band {x : ℝ} (hx : x ∈ Set.Icc lower upper) :
    exteriorWeight x = (1 - x) / x := by
  rw [exteriorWeight, min_eq_right hx.2, max_eq_right hx.1]

theorem exteriorWeight_continuous : Continuous exteriorWeight := by
  have h (x : ℝ) : 0 < max lower (min upper x) :=
    lt_of_lt_of_le (by norm_num : 0 < lower) (le_max_left ..)
  unfold exteriorWeight
  exact (by fun_prop : Continuous (fun x : ℝ => 1 - max lower (min upper x))).div
    (by fun_prop) fun x => (h x).ne'

theorem exteriorWeight_nonneg (x : ℝ) : 0 ≤ exteriorWeight x := by
  have hu : max lower (min upper x) ≤ 1 :=
    max_le (by norm_num) ((min_le_left ..).trans (by norm_num : upper ≤ 1))
  exact div_nonneg (sub_nonneg.mpr hu) ((by norm_num : 0 ≤ lower).trans (le_max_left ..))

section Realization

variable {I : Type*} [Fintype I]

/-- Adjoin a common spectral line of zero overlap. It can lie strictly inside the band. -/
def MomentTwins.withSpectator {N : ℕ} {a b e ε : ℝ} (C : MomentTwins I N a b e ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) : MomentTwins (Option I) N a b e ε where
  node i := i.elim t C.node
  hit i := i.elim 0 C.hit
  miss i := i.elim 0 C.miss
  unit_interval := by rintro (_ | i); exact ht; exact C.unit_interval i
  hit_probability := by
    refine ⟨?_, ?_⟩
    · rintro (_ | i); exact le_rfl; exact C.hit_probability.1 i
    · simpa [Fintype.sum_option] using C.hit_probability.2
  miss_probability := by
    refine ⟨?_, ?_⟩
    · rintro (_ | i); exact le_rfl; exact C.miss_probability.1 i
    · simpa [Fintype.sum_option] using C.miss_probability.2
  matching p hp := by simpa [expectation, Fintype.sum_option] using C.matching p hp
  edgeMass := C.edgeMass
  edgeMass_pos := C.edgeMass_pos
  edgeMass_gt := C.edgeMass_gt
  hit_window w := by simpa [expectation, Fintype.sum_option] using C.hit_window w
  miss_window w := by simpa [expectation, Fintype.sum_option] using C.miss_window w

abbrev H (I : Type*) [Fintype I] := EuclideanSpace ℝ I

/-- The self-adjoint diagonal multiplier with the displayed eigenvalues. -/
def diagonal (v : I → ℝ) : Module.End ℝ (H I) where
  toFun x := WithLp.toLp 2 (fun i => v i * x i)
  map_add' x y := by ext i; exact mul_add ..
  map_smul' c x := by ext i; exact mul_left_comm ..

theorem diagonal_basis (v : I → ℝ) (i : I) :
    diagonal v (EuclideanSpace.basisFun I ℝ i) = v i • EuclideanSpace.basisFun I ℝ i := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    rfl
  · simp [diagonal, EuclideanSpace.basisFun_apply, h]

theorem diagonal_symmetric (v : I → ℝ) : (diagonal v).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, Real.inner_apply]
  change v i * x i * y i = x i * (v i * y i)
  ring

theorem diagonal_aeval (v : I → ℝ) (p : ℝ[X]) :
    aeval (diagonal v) p = diagonal (p.eval ∘ v) := by
  apply (EuclideanSpace.basisFun I ℝ).toBasis.ext
  intro i
  change (aeval (diagonal v) p) (EuclideanSpace.basisFun I ℝ i) = _
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (diagonal_basis v i)]
  exact (diagonal_basis (p.eval ∘ v) i).symm

/-- A nonnegative probability table determines a unit vector by square roots. -/
def load (m : I → ℝ) : H I := WithLp.toLp 2 (fun i => Real.sqrt (m i))

theorem load_unit {m : I → ℝ} (hm : IsProbability m) : ‖load m‖ = 1 := by
  have hsq : ‖load m‖ ^ 2 = 1 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, load, PiLp.toLp_apply, Real.sq_sqrt (hm.1 _)]
      using hm.2
  nlinarith [norm_nonneg (load m)]

theorem diagonal_expectation (v m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (φ : ℝ → ℝ) :
    inner ℝ (load m) (diagonal (φ ∘ v) (load m)) = expectation v m φ := by
  rw [PiLp.inner_apply, expectation]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  change Real.sqrt (m i) * (φ (v i) * Real.sqrt (m i)) = m i * φ (v i)
  calc
    _ = Real.sqrt (m i) ^ 2 * φ (v i) := by ring
    _ = _ := by rw [Real.sq_sqrt (hm i)]

def bandSpace (v : I → ℝ) (a b : ℝ) : Submodule ℝ (H I) :=
  ⨆ t : Set.Icc a b, Module.End.eigenspace (diagonal v) t.val

/-- On the common spectrum the inclusive spectral projector is the diagonal indicator,
including repeated eigenvalues at either cut. -/
theorem band_projection (v : I → ℝ) (a b : ℝ) :
    (bandSpace v a b).starProjection.toLinearMap =
      diagonal (window a b (fun _ => 1) ∘ v) := by
  apply (EuclideanSpace.basisFun I ℝ).toBasis.ext
  intro i
  let u := EuclideanSpace.basisFun I ℝ i
  change (bandSpace v a b).starProjection u = diagonal _ u
  rw [diagonal_basis]
  have he : u ∈ Module.End.eigenspace (diagonal v) (v i) :=
    Module.End.mem_eigenspace_iff.mpr (diagonal_basis v i)
  by_cases hi : v i ∈ Set.Icc a b
  · have hu : u ∈ bandSpace v a b :=
      (le_iSup (fun t : Set.Icc a b => Module.End.eigenspace (diagonal v) t.val) ⟨_, hi⟩) he
    simp only [Function.comp_apply, window, if_pos hi, one_smul,
      (bandSpace v a b).starProjection_eq_self_iff.mpr hu]
    rfl
  · have hle : bandSpace v a b ≤ (Module.End.eigenspace (diagonal v) (v i))ᗮ := by
      refine iSup_le fun t y hy z hz => ?_
      exact (diagonal_symmetric v).orthogonalFamily_eigenspaces (i := v i) (j := t.val)
        (fun h => hi (h ▸ t.property)) ⟨z, hz⟩ ⟨y, hy⟩
    have hu := (Submodule.orthogonal_le hle) ((Submodule.le_orthogonal_orthogonal _) he)
    simp [Function.comp_apply, window, hi, (bandSpace v a b).starProjection_apply_eq_zero_iff.mpr hu]

theorem weighted_band_expectation (v m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (a b : ℝ)
    (w : ℝ → ℝ) :
    inner ℝ (load m) (diagonal (w ∘ v) ((bandSpace v a b).starProjection (load m))) =
      expectation v m (window a b w) := by
  rw [← diagonal_expectation v m hm (window a b w)]
  congr 1
  change diagonal _ (((bandSpace v a b).starProjection.toLinearMap) (load m)) = _
  rw [band_projection]
  ext i
  change w (v i) * (window a b (fun _ => 1) (v i) * load m i) =
    window a b w (v i) * load m i
  unfold window
  split <;> simp

/-- The canonical isometric inclusion into the first summand. -/
def includeFirst (x : H I) : H (I ⊕ I) := WithLp.toLp 2 (Sum.elim (fun i => x i) (fun _ => 0))

theorem includeFirst_norm (x : H I) : ‖includeFirst x‖ = ‖x‖ := by
  have hsq : ‖includeFirst x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, includeFirst, Fintype.sum_sum_type]
  nlinarith [norm_nonneg (includeFirst x), norm_nonneg x]

/-- One line in each coordinate plane, spanned there by `(√v, √(1-v))`. -/
def dilationSpace (v : I → ℝ) : Submodule ℝ (H (I ⊕ I)) where
  carrier := {x | ∀ i, Real.sqrt (1 - v i) * x (.inl i) = Real.sqrt (v i) * x (.inr i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simpa only [PiLp.add_apply, mul_add] using congrArg₂ (· + ·) (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_left_comm] using congrArg (c * ·) (hx i)

/-- The first coordinates of an actual orthogonal projection give exactly `diagonal v`
on every vector. This works at the extreme eigenvalues zero and one as well. -/
theorem diagonal_projection_compression (v : I → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) (x : H I)
    (i : I) : (dilationSpace v).starProjection (includeFirst x) (.inl i) = diagonal v x i := by
  let candidate : H (I ⊕ I) := WithLp.toLp 2 (Sum.elim (fun j => v j * x j)
    (fun j => Real.sqrt (v j) * Real.sqrt (1 - v j) * x j))
  have hP : (dilationSpace v).starProjection (includeFirst x) = candidate := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · intro j
      change Real.sqrt (1 - v j) * (v j * x j) =
        Real.sqrt (v j) * (Real.sqrt (v j) * Real.sqrt (1 - v j) * x j)
      rw [← Real.sq_sqrt (hv j).1] at ⊢
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    · intro z hz
      rw [PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Real.inner_apply, PiLp.sub_apply, includeFirst, candidate,
        Sum.elim_inl, Sum.elim_inr, zero_sub]
      have h := congrArg (fun r : ℝ => x j * Real.sqrt (1 - v j) * r) (hz j)
      change _ * (Real.sqrt (1 - v j) * z (.inl j)) =
        _ * (Real.sqrt (v j) * z (.inr j)) at h
      have hsq := Real.sq_sqrt (sub_nonneg.mpr (hv j).2)
      linear_combination h - x j * z (.inl j) * hsq
  rw [hP]
  rfl

end Realization

structure OperatorControls {I : Type*} [Fintype I] {N : ℕ} {a b edge ε : ℝ}
    (C : MomentTwins I N a b edge ε) : Prop where
  hit_unit : ‖load C.hit‖ = 1
  miss_unit : ‖load C.miss‖ = 1
  compression : ∀ x i, (dilationSpace C.node).starProjection (includeFirst x) (.inl i) =
    diagonal C.node x i
  moments : ∀ p : ℝ[X], p.natDegree ≤ N →
    inner ℝ (load C.hit) ((aeval (diagonal C.node) p) (load C.hit)) =
      inner ℝ (load C.miss) ((aeval (diagonal C.node) p) (load C.miss))
  closed_band : ∀ w : ℝ → ℝ, let P := (bandSpace C.node a b).starProjection
    inner ℝ (load C.hit) (diagonal (w ∘ C.node) (P (load C.hit))) = C.edgeMass * w edge ∧
    inner ℝ (load C.miss) (diagonal (w ∘ C.node) (P (load C.miss))) = 0

theorem MomentTwins.operatorControls {I : Type*} [Fintype I] {N : ℕ} {a b e ε : ℝ}
    (C : MomentTwins I N a b e ε) : OperatorControls C := by
  refine ⟨load_unit C.hit_probability, load_unit C.miss_probability,
    diagonal_projection_compression C.node C.unit_interval, ?_, ?_⟩
  · intro p hp
    rw [diagonal_aeval, diagonal_expectation _ _ C.hit_probability.1,
      diagonal_expectation _ _ C.miss_probability.1, C.matching p hp]
  · intro w P
    exact ⟨(weighted_band_expectation _ _ C.hit_probability.1 _ _ w).trans (C.hit_window w),
      (weighted_band_expectation _ _ C.miss_probability.1 _ _ w).trans (C.miss_window w)⟩

/-- Exact controls on two unit vectors for one compression of one orthogonal projection.
The extra eigenline at one tenth is inside the band and orthogonal to both loads. -/
theorem projection_controls_at_either_cut (N : ℕ) {ε edge : ℝ} (hε : 0 < ε)
    (hedge : edge = lower ∨ edge = upper) :
    ∃ C : MomentTwins (Option (Option (Fin (N + 1)))) N lower upper edge ε,
      C.node none = 1 / 10 ∧ load C.hit none = 0 ∧ load C.miss none = 0 ∧ OperatorControls C := by
  obtain ⟨D⟩ := exact_moments_at_either_cut N hε hedge
  let C := D.withSpectator (1 / 10) (by norm_num [Set.mem_Icc])
  exact ⟨C, rfl, Real.sqrt_zero, Real.sqrt_zero, C.operatorControls⟩

theorem MomentTwins.edgeMass_le_one {I : Type*} [Fintype I] {N : ℕ} {a b e ε : ℝ}
    (C : MomentTwins I N a b e ε) : C.edgeMass ≤ 1 := by
  have h := C.hit_window (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  refine le_trans (b := ∑ i, C.hit i) (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (C.hit_probability.1 i) ?_) C.hit_probability.2.le
  unfold window
  split <;> norm_num

/-- A single sequence agrees eventually *exactly* on every fixed polynomial. Its two
weighted closed-band expectations nevertheless separate by the entire limiting edge
weight, simultaneously for every weight. -/
theorem moving_laws_at_either_cut {edge : ℝ} (hedge : edge = lower ∨ edge = upper) :
    ∃ C : (N : ℕ) → MomentTwins (Option (Fin (N + 1))) N lower upper edge (1 / (N + 1 : ℝ)),
      (∀ p : ℝ[X], ∀ᶠ N in atTop,
        expectation (C N).node (C N).hit p.eval = expectation (C N).node (C N).miss p.eval) ∧
      ∀ w, Tendsto (fun N => expectation (C N).node (C N).hit (window lower upper w) -
        expectation (C N).node (C N).miss (window lower upper w)) atTop (𝓝 (w edge)) := by
  let C (N : ℕ) := (exact_moments_at_either_cut N
    (show 0 < 1 / (N + 1 : ℝ) by positivity) hedge).some
  refine ⟨C, fun p => (eventually_ge_atTop p.natDegree).mono fun N hN => (C N).matching p hN, ?_⟩
  have hlo : Tendsto (fun N : ℕ => 1 - 1 / (N + 1 : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
  have hmass : Tendsto (fun N => (C N).edgeMass) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun N => (C N).edgeMass_gt.le) (fun N => (C N).edgeMass_le_one)
  intro w
  simpa only [MomentTwins.hit_window, MomentTwins.miss_window, sub_zero, one_mul] using
    hmass.mul_const (w edge)

/-- The outer ramp equals one at both cuts. Its transition lies strictly outside the band. -/
def outerRamp (a b d x : ℝ) : ℝ :=
  max 0 (min 1 (1 - max (a - x) (x - b) / d))

theorem outerRamp_continuous (a b d : ℝ) : Continuous (outerRamp a b d) := by
  unfold outerRamp
  fun_prop

/-- The two exterior collars omit both cut points. -/
def outerCollar (a b d : ℝ) : Set ℝ := Set.Icc (a - d) (b + d) \ Set.Icc a b

theorem outerCollar_eq {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    outerCollar a b d = Set.Ico (a - d) a ∪ Set.Ioc b (b + d) := by
  ext x
  simp only [outerCollar, Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc]
  grind

def collarWeight (a b d : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ outerCollar a b d then w x else 0

private theorem ramp_bounds {a b d : ℝ} (hd : 0 < d) (w : ℝ → ℝ) {x : ℝ} (hw : 0 ≤ w x) :
    window a b w x ≤ w x * outerRamp a b d x ∧
      w x * outerRamp a b d x ≤ window a b w x + collarWeight a b d w x := by
  have h₀ : 0 ≤ outerRamp a b d x := le_max_left ..
  have h₁ : outerRamp a b d x ≤ 1 := max_le zero_le_one (min_le_left ..)
  by_cases hband : x ∈ Set.Icc a b
  · have hmax : max (a - x) (x - b) ≤ 0 :=
      max_le (sub_nonpos.mpr hband.1) (sub_nonpos.mpr hband.2)
    have hone : outerRamp a b d x = 1 := by
      simp [outerRamp, min_eq_left (show 1 ≤ 1 - max (a - x) (x - b) / d by
        linarith only [div_nonpos_of_nonpos_of_nonneg hmax hd.le])]
    simp [window, collarWeight, outerCollar, hband, hone]
  · simp only [window, if_neg hband, zero_add]
    refine ⟨mul_nonneg hw h₀, ?_⟩
    by_cases hfar : x ∈ Set.Icc (a - d) (b + d)
    · rw [collarWeight, if_pos (show x ∈ outerCollar a b d from ⟨hfar, hband⟩)]
      exact mul_le_of_le_one_right hw h₁
    · have hdist : d ≤ max (a - x) (x - b) := by
        by_cases h : a - d ≤ x
        · have hright : b + d < x := lt_of_not_ge fun hb => hfar ⟨h, hb⟩
          exact le_trans (by linarith : d ≤ x - b) (le_max_right ..)
        · exact le_trans (by linarith : d ≤ a - x) (le_max_left ..)
      have hr : 1 - max (a - x) (x - b) / d ≤ 0 :=
        sub_nonpos.mpr ((one_le_div hd).mpr hdist)
      have hz : outerRamp a b d x = 0 := max_eq_left ((min_le_right ..).trans hr)
      simp [hz, collarWeight, outerCollar, hfar]

/-- A positive finite spectral table. Its total mass can vary with order. -/
structure Spectrum (I : Type*) where
  node : I → ℝ
  mass : I → ℝ
  unit_interval : ∀ i, node i ∈ Set.Icc 0 1
  nonneg : ∀ i, 0 ≤ mass i

abbrev Spectrum.test {I : Type*} [Fintype I] (S : Spectrum I) :=
  expectation S.node S.mass

/-- Subtracting just the two exterior collar costs gives an inclusive lower bound for
the same continuous test which gives the upper bound. Endpoint atoms are retained. -/
theorem Spectrum.window_bounds {I : Type*} [Fintype I] (S : Spectrum I) {a b d : ℝ}
    (hd : 0 < d) (w : ℝ → ℝ) (hw : ∀ i, 0 ≤ w (S.node i)) :
    S.test (window a b w) ≤ S.test (fun x => w x * outerRamp a b d x) ∧
      S.test (fun x => w x * outerRamp a b d x) ≤
        S.test (window a b w) + S.test (collarWeight a b d w) := by
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ramp_bounds hd w (hw i)).1 (S.nonneg i)
  · unfold Spectrum.test expectation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ramp_bounds hd w (hw i)).2 (S.nonneg i)

private theorem test_error {I : Type*} [Fintype I] (S : Spectrum I) (p f : ℝ → ℝ)
    {η : ℝ} (hη : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x - f x| ≤ η) :
    |S.test p - S.test f| ≤ (∑ i, S.mass i) * η := by
  calc
    _ = |∑ i, S.mass i * (p (S.node i) - f (S.node i))| := by
      simp only [Spectrum.test, expectation, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |S.mass i * (p (S.node i) - f (S.node i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, S.mass i * η := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (S.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hη _ (S.unit_interval i)) (S.nonneg i)
    _ = _ := (Finset.sum_mul ..).symm

/-- Fixed polynomial expectation differences tending to zero transfer the weighted closed
band if, at arbitrarily small cost, a fixed pair of exterior collars works eventually on
both sides. The finite spectral spaces and both loads may vary with the index. -/
theorem transfer_of_moments_outer_collars {K : Type*} {L : Filter K}
    {I J : K → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (S : (k : K) → Spectrum (I k)) (T : (k : K) → Spectrum (J k))
    {a b M : ℝ} (hM : 0 < M) (w : ℝ → ℝ) (hw : Continuous w)
    (hw₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x)
    (hmass : ∀ᶠ k in L, (∑ i, (S k).mass i) ≤ M ∧ (∑ j, (T k).mass j) ≤ M)
    (hmom : ∀ p : ℝ[X], Tendsto (fun k => (S k).test p.eval - (T k).test p.eval) L (𝓝 0))
    (hcollar : ∀ η > 0, ∃ d > 0, ∀ᶠ k in L,
      (S k).test (collarWeight a b d w) ≤ η ∧ (T k).test (collarWeight a b d w) ≤ η) :
    Tendsto (fun k => (S k).test (window a b w) - (T k).test (window a b w)) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hc⟩ := hcollar (ε / 4) (by positivity)
  let f (x : ℝ) := w x * outerRamp a b d x
  have hf : Continuous f := hw.mul (outerRamp_continuous ..)
  let η := ε / (4 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn η hη
  have hbudget : M * η = ε / 4 := by dsimp [η]; field_simp
  have hnear (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) := (hp x hx).le
  have hpoly := Metric.tendsto_nhds.mp (hmom p) (ε / 4) (by positivity)
  filter_upwards [hmass, hc, hpoly] with k hk hkc hkp
  simp only [Real.dist_eq, sub_zero] at hkp ⊢
  obtain ⟨hsl, hsu⟩ := (S k).window_bounds hd w (fun i => hw₀ _ ((S k).unit_interval i))
  obtain ⟨htl, htu⟩ := (T k).window_bounds hd w (fun i => hw₀ _ ((T k).unit_interval i))
  change _ ≤ (S k).test f at hsl
  change (S k).test f ≤ _ at hsu
  change _ ≤ (T k).test f at htl
  change (T k).test f ≤ _ at htu
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp ((test_error (S k) p.eval f hnear).trans
    ((mul_le_mul_of_nonneg_right hk.1 hη.le).trans_eq hbudget))
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ((test_error (T k) p.eval f hnear).trans
    ((mul_le_mul_of_nonneg_right hk.2 hη.le).trans_eq hbudget))
  exact abs_lt.mpr ⟨by linarith only [hsu, htl, hkc.1, hs₂, ht₁, (abs_lt.mp hkp).1],
    by linarith only [hsl, htu, hkc.2, hs₁, ht₂, (abs_lt.mp hkp).2]⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.MovingWindows
