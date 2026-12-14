import Navier.Semantics.FreeSurfaceModeCrosswind
import Mathlib.MeasureTheory.Function.Holder

/-! Pairings of one depth profile used by the drift load.

A phase pair `F : PhasePair` holds the two phases of an `L2` depth profile. Three maps carry
every drift term: multiplication by an essentially bounded speed (`mulL`, Hölder `L∞ • L2`),
the tail `∫_s^1 f`, bounded by `‖f‖` and taken into `L∞` (`tailInfty`), and the outer product
`outer g w = (w 0 • g, w 1 • g)` of a kernel with a phase vector, whose pairing
`⟨outer g w, F⟩ = w 0 ⟨g, F 0⟩ + w 1 ⟨g, F 1⟩` is the integral of `g` against `⟨F, w⟩`.
`turn_cauchy` is Cauchy-Schwarz for the complex kernel `a + i b`. -/

namespace Navier.Semantics.DriftKernel

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeTraction
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- The two phases of an `L2` depth profile. -/
abbrev PhasePair := PiLp 2 (fun _ : Fin 2 => L2)

/-! ### Multiplication by a bounded speed -/

/-- Multiplication by an essentially bounded speed, Hölder `L∞ • L2 → L2`. -/
def mulL : Lp ℝ ∞ unitMeasure →L[ℝ] L2 →L[ℝ] L2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL unitMeasure ∞ 2 2

/-- `mulL U f` is the pointwise product. -/
theorem mulL_coe (U : Lp ℝ ∞ unitMeasure) (f : L2) :
    mulL U f =ᵐ[unitMeasure] fun s => U s * f s :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) U f

/-- Multiplication by a bounded speed is symmetric. -/
theorem mulL_inner (U : Lp ℝ ∞ unitMeasure) (f g : L2) :
    inner ℝ (mulL U f) g = inner ℝ f (mulL U g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL_coe U f, mulL_coe U g] with s hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### The tail of a profile -/

/-- The tail `∫_s^1 f`, pointwise. -/
def tail (f : L2) (s : ℝ) : ℝ := trace f - primitive f s

private def prefixIndicator {s : ℝ} : L2 :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) s) measurableSet_Icc (by finiteness) (1 : ℝ)

private theorem prefixIndicator_inner (f : L2) {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) :
    inner ℝ (prefixIndicator (s := s)) f = primitive f s := by
  rw [primitive_eq_prefix f inside]
  exact L2.inner_indicatorConstLp_one (𝕜 := ℝ) (s := Icc (0 : ℝ) s) measurableSet_Icc
    (by finiteness) f

private theorem prefixIndicator_norm_sq {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) :
    ‖prefixIndicator (s := s)‖ ^ 2 = s := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (indicatorConstLp 2 (s := Icc (0 : ℝ) s) measurableSet_Icc (by finiteness) (1 : ℝ))
    (indicatorConstLp 2 (s := Icc (0 : ℝ) s) measurableSet_Icc (by finiteness) (1 : ℝ)) = s
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  simp only [inter_self, unitMeasure, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl inside.2), Real.volume_real_Icc_of_le inside.1,
    sub_zero]

/-- Suffix Cauchy-Schwarz: `(∫_s^1 f) ^ 2 ≤ (1 - s) ‖f‖ ^ 2`. -/
theorem tail_sq_le (f : L2) {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) :
    tail f s ^ 2 ≤ (1 - s) * ‖f‖ ^ 2 := by
  set e : L2 := prefixIndicator (s := s)
  have value : inner ℝ (one - e) f = tail f s := by
    rw [inner_sub_left, prefixIndicator_inner f inside]
    rfl
  have cross : inner ℝ one e = s := by
    rw [real_inner_comm, prefixIndicator_inner one inside, primitive_one inside]
  have size : ‖one - e‖ ^ 2 = 1 - s := by
    rw [norm_sub_sq_real, one_norm_sq, cross, prefixIndicator_norm_sq inside]
    ring
  have bound : |tail f s| ≤ ‖one - e‖ * ‖f‖ := by
    rw [← value]
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (one - e) f
  have square := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 bound
  simpa only [sq_abs, mul_pow, size] using square

/-- The tail is bounded by the norm. -/
theorem tail_abs_le (f : L2) {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) : |tail f s| ≤ ‖f‖ := by
  have square := tail_sq_le f inside
  have weight : (1 - s) * ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 := by nlinarith [inside.1, sq_nonneg ‖f‖]
  exact abs_le.2 (abs_le_of_sq_le_sq' (square.trans weight) (norm_nonneg f))

private theorem tail_continuous (f : L2) : Continuous (tail f) :=
  continuous_const.sub (primitive_continuous f)

private theorem tail_memLp (f : L2) : MemLp (tail f) ∞ unitMeasure :=
  memLp_top_of_bound (tail_continuous f).aestronglyMeasurable ‖f‖ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact tail_abs_le f hs)

private theorem tail_add (f g : L2) (s : ℝ) : tail (f + g) s = tail f s + tail g s := by
  simp only [tail, map_add, primitive_add]
  ring

private theorem tail_smul (c : ℝ) (f : L2) (s : ℝ) : tail (c • f) s = c * tail f s := by
  simp only [tail, map_smul, smul_eq_mul, primitive_smul]
  ring

/-- The tail as an essentially bounded profile, of norm at most `‖f‖`. -/
def tailInfty : L2 →L[ℝ] Lp ℝ ∞ unitMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f => (tail_memLp f).toLp (tail f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (tail_memLp (f + g)), MemLp.coeFn_toLp (tail_memLp f),
          MemLp.coeFn_toLp (tail_memLp g),
          Lp.coeFn_add ((tail_memLp f).toLp (tail f)) ((tail_memLp g).toLp (tail g))]
          with s hsum hf hg hadd
        rw [hsum, hadd, Pi.add_apply, hf, hg, tail_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (tail_memLp (c • f)), MemLp.coeFn_toLp (tail_memLp f),
          Lp.coeFn_smul c ((tail_memLp f).toLp (tail f))] with s hcf hf hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, tail_smul, smul_eq_mul] }
    1 (fun f => by
      change ‖(tail_memLp f).toLp (tail f)‖ ≤ 1 * ‖f‖
      have bound := Lp.norm_le_of_ae_bound (norm_nonneg f) (f := (tail_memLp f).toLp (tail f)) (by
        filter_upwards [MemLp.coeFn_toLp (tail_memLp f), ae_restrict_mem measurableSet_Icc]
          with s hs inside
        rw [hs, Real.norm_eq_abs]
        exact tail_abs_le f inside)
      simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero] using bound)

/-- `tailInfty f` is the tail pointwise. -/
theorem tailInfty_coe (f : L2) : tailInfty f =ᵐ[unitMeasure] tail f :=
  MemLp.coeFn_toLp (tail_memLp f)

/-- Multiplication of a shear `g` by the tail of a profile `f`. -/
def shearMul : L2 →L[ℝ] L2 →L[ℝ] L2 :=
  (mulL.bilinearComp tailInfty (ContinuousLinearMap.id ℝ L2)).flip

/-- `shearMul g f` multiplies `g` by the tail of `f`. -/
theorem shearMul_apply (g f : L2) : shearMul g f = mulL (tailInfty f) g := rfl

/-- `shearMul g f` is the pointwise product of the tail of `f` and `g`. -/
theorem shearMul_coe (g f : L2) : shearMul g f =ᵐ[unitMeasure] fun s => tail f s * g s := by
  filter_upwards [mulL_coe (tailInfty f) g, tailInfty_coe f] with s hm ht
  rw [shearMul_apply, hm, ht]

/-! ### Phase pairs -/

/-- Quarter-turn of the two phases, `(F 1, -F 0)`. -/
def pairTurn : PhasePair →L[ℝ] PhasePair :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![PiLp.proj 2 (fun _ : Fin 2 => L2) 1,
      -(PiLp.proj 2 (fun _ : Fin 2 => L2) 0)])

/-- The first phase of the turn is the second phase. -/
theorem pairTurn_zero (F : PhasePair) : pairTurn F 0 = F 1 := rfl

/-- The second phase of the turn is minus the first phase. -/
theorem pairTurn_one (F : PhasePair) : pairTurn F 1 = -F 0 := rfl

/-- `⟨P, J F⟩ = ⟨P 0, F 1⟩ - ⟨P 1, F 0⟩`, the integral of `⟨J F, P⟩`. -/
theorem inner_pairTurn (P F : PhasePair) :
    inner ℝ P (pairTurn F) = inner ℝ (P 0) (F 1) - inner ℝ (P 1) (F 0) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, pairTurn_zero, pairTurn_one, inner_neg_right]
  ring

/-- A map on one phase applied to both. -/
def pairMap (A : L2 →L[ℝ] L2) : PhasePair →L[ℝ] PhasePair :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => A.comp (PiLp.proj 2 (fun _ : Fin 2 => L2) i))

/-- `pairMap A` acts phase by phase. -/
theorem pairMap_apply (A : L2 →L[ℝ] L2) (F : PhasePair) (i : Fin 2) : pairMap A F i = A (F i) := rfl

private theorem pair_norm_sq (F : PhasePair) : ‖F‖ ^ 2 = ‖F 0‖ ^ 2 + ‖F 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- A bilinear map on one phase applied phase by phase. -/
def pairwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] L2 →L[ℝ] L2) :
    E →L[ℝ] PhasePair →L[ℝ] PhasePair :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun e F => WithLp.toLp 2 (fun i => B e (F i)))
      (fun e₁ e₂ F => by ext i : 1; simp)
      (fun c e F => by ext i : 1; simp)
      (fun e F₁ F₂ => by ext i : 1; simp)
      (fun c e F => by ext i : 1; simp))
    ‖B‖ (fun e F => by
      change ‖(WithLp.toLp 2 (fun i => B e (F i)) : PhasePair)‖ ≤ ‖B‖ * ‖e‖ * ‖F‖
      have bound : ∀ i, ‖B e (F i)‖ ≤ ‖B‖ * ‖e‖ * ‖F i‖ := fun i => B.le_opNorm₂ e (F i)
      have scale : 0 ≤ ‖B‖ * ‖e‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg scale (norm_nonneg _))).1
      rw [pair_norm_sq, mul_pow, pair_norm_sq]
      change ‖B e (F 0)‖ ^ 2 + ‖B e (F 1)‖ ^ 2 ≤ _
      have zero := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg scale (norm_nonneg _))).2 (bound 0)
      have one := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg scale (norm_nonneg _))).2 (bound 1)
      rw [mul_pow] at zero one
      linarith)

/-- `pairwise B e` acts phase by phase. -/
theorem pairwise_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] L2 →L[ℝ] L2) (e : E) (F : PhasePair) (i : Fin 2) :
    pairwise B e F i = B e (F i) := rfl

/-- Outer product `(w 0 • g, w 1 • g)` of a kernel and a phase vector. -/
def outer : L2 →L[ℝ] PhaseVector →L[ℝ] PhasePair :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun g w => WithLp.toLp 2 (fun i => w i • g))
      (fun g₁ g₂ w => by ext i : 1; simp [smul_add])
      (fun c g w => by ext i : 1; simp [smul_smul, mul_comm])
      (fun g w₁ w₂ => by ext i : 1; simp [add_smul])
      (fun c g w => by ext i : 1; simp [smul_smul]))
    1 (fun g w => by
      change ‖(WithLp.toLp 2 (fun i => w i • g) : PhasePair)‖ ≤ 1 * ‖g‖ * ‖w‖
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [pair_norm_sq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq w (𝕜 := ℝ)]
      change ‖w 0 • g‖ ^ 2 + ‖w 1 • g‖ ^ 2 ≤ _
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith)

/-- Phase `i` of `outer g w` is `w i • g`. -/
theorem outer_apply (g : L2) (w : PhaseVector) (i : Fin 2) : outer g w i = w i • g := rfl

/-- The pairing of an outer product is the moment of the kernel against the phases. -/
theorem outer_inner (g : L2) (w : PhaseVector) (F : PhasePair) :
    inner ℝ (outer g w) F = w 0 * inner ℝ g (F 0) + w 1 * inner ℝ g (F 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, outer_apply, outer_apply, real_inner_smul_left,
    real_inner_smul_left]

/-- Outer products against the primitives move the kernel to `Kstar`. -/
theorem outer_inner_K (g : L2) (w : PhaseVector) (F : PhasePair) :
    inner ℝ (outer g w) (pairMap K F) = inner ℝ (outer (Kstar g) w) F := by
  rw [outer_inner, outer_inner, pairMap_apply, pairMap_apply, real_inner_comm (K (F 0)) g,
    real_inner_comm (K (F 1)) g, Kstar_adjoint, Kstar_adjoint, real_inner_comm (Kstar g) (F 0),
    real_inner_comm (Kstar g) (F 1)]

/-- The constant kernel reads the top values `trace F i`. -/
theorem outer_inner_one (w : PhaseVector) (F : PhasePair) :
    inner ℝ (outer one w) F = w 0 * trace (F 0) + w 1 * trace (F 1) := by
  rw [outer_inner]
  rfl

/-- Cauchy-Schwarz for an outer product. -/
theorem outer_inner_le (g : L2) (w : PhaseVector) (F : PhasePair) :
    |inner ℝ (outer g w) F| ≤ ‖g‖ * ‖w‖ * ‖F‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := (outer.le_opNorm₂ g w)
  have norm : ‖outer‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  calc ‖outer g w‖ * ‖F‖ ≤ ‖g‖ * ‖w‖ * ‖F‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
        refine this.trans ?_
        nlinarith [norm_nonneg g, norm_nonneg w, mul_nonneg (norm_nonneg g) (norm_nonneg w)]
    _ = _ := rfl

/-- Cauchy-Schwarz for the complex kernel `a + i b`: with `c, d` the two moments,
`c ^ 2 + d ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) ‖F‖ ^ 2`. -/
theorem turn_cauchy (a b : L2) (η : PhaseVector) (F : PhasePair) :
    |inner ℝ (outer a (-phaseTurn η) + outer b η) F| ≤
      Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖η‖ * ‖F‖ := by
  set c := inner ℝ a (F 1) + inner ℝ b (F 0)
  set d := inner ℝ b (F 1) - inner ℝ a (F 0)
  have value : inner ℝ (outer a (-phaseTurn η) + outer b η) F = η 0 * c + η 1 * d := by
    rw [inner_add_left, outer_inner, outer_inner]
    simp only [phaseTurn_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have moments : c ^ 2 + d ^ 2 = inner ℝ (c • b - d • a) (F 0) + inner ℝ (c • a + d • b) (F 1) := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, c, d]
    ring
  have sizes : ‖c • b - d • a‖ ^ 2 + ‖c • a + d • b‖ ^ 2 =
      (c ^ 2 + d ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b]
    ring
  have first := real_inner_le_norm (c • b - d • a) (F 0)
  have second := real_inner_le_norm (c • a + d • b) (F 1)
  have pair := pair_norm_sq F
  set S := c ^ 2 + d ^ 2 with hS
  set N := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have S0 : 0 ≤ S := by positivity
  have N0 : 0 ≤ N := by positivity
  have squares : S ^ 2 ≤ S * N * ‖F‖ ^ 2 := by
    have sum : S ≤ ‖c • b - d • a‖ * ‖F 0‖ + ‖c • a + d • b‖ * ‖F 1‖ := by linarith
    have cs : (‖c • b - d • a‖ * ‖F 0‖ + ‖c • a + d • b‖ * ‖F 1‖) ^ 2 ≤
        (‖c • b - d • a‖ ^ 2 + ‖c • a + d • b‖ ^ 2) * (‖F 0‖ ^ 2 + ‖F 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖c • b - d • a‖ * ‖F 1‖ - ‖c • a + d • b‖ * ‖F 0‖)]
    have sq := pow_le_pow_left₀ S0 sum 2
    rw [sizes, ← pair] at cs
    nlinarith
  have bound : S ≤ N * ‖F‖ ^ 2 := by
    rcases S0.eq_or_lt with zero | positive
    · rw [← zero]
      positivity
    · nlinarith
  have rootS : Real.sqrt S ≤ Real.sqrt N * ‖F‖ := by
    rw [← Real.sqrt_sq (norm_nonneg F), ← Real.sqrt_mul N0]
    exact Real.sqrt_le_sqrt bound
  have phase : |η 0 * c + η 1 * d| ≤ ‖η‖ * Real.sqrt S := by
    have norm : ‖η‖ = Real.sqrt (η 0 ^ 2 + η 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
    rw [norm, ← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (η 0 * d - η 1 * c)]
  rw [value]
  calc |η 0 * c + η 1 * d| ≤ ‖η‖ * Real.sqrt S := phase
    _ ≤ ‖η‖ * (Real.sqrt N * ‖F‖) := mul_le_mul_of_nonneg_left rootS (norm_nonneg η)
    _ = _ := by ring

end

end Navier.Semantics.DriftKernel

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftKernel.PhasePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.PhasePair

/-- info: 'Navier.Semantics.DriftKernel.mulL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.mulL

/-- info: 'Navier.Semantics.DriftKernel.mulL_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.mulL_coe

/-- info: 'Navier.Semantics.DriftKernel.mulL_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.mulL_inner

/-- info: 'Navier.Semantics.DriftKernel.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.tail

/-- info: 'Navier.Semantics.DriftKernel.tail_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.tail_sq_le

/-- info: 'Navier.Semantics.DriftKernel.tail_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.tail_abs_le

/-- info: 'Navier.Semantics.DriftKernel.tailInfty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.tailInfty

/-- info: 'Navier.Semantics.DriftKernel.tailInfty_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.tailInfty_coe

/-- info: 'Navier.Semantics.DriftKernel.shearMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.shearMul

/-- info: 'Navier.Semantics.DriftKernel.shearMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.shearMul_apply

/-- info: 'Navier.Semantics.DriftKernel.shearMul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.shearMul_coe

/-- info: 'Navier.Semantics.DriftKernel.pairTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairTurn

/-- info: 'Navier.Semantics.DriftKernel.pairTurn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairTurn_zero

/-- info: 'Navier.Semantics.DriftKernel.pairTurn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairTurn_one

/-- info: 'Navier.Semantics.DriftKernel.inner_pairTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.inner_pairTurn

/-- info: 'Navier.Semantics.DriftKernel.pairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairMap

/-- info: 'Navier.Semantics.DriftKernel.pairMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairMap_apply

/-- info: 'Navier.Semantics.DriftKernel.pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairwise

/-- info: 'Navier.Semantics.DriftKernel.pairwise_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.pairwise_apply

/-- info: 'Navier.Semantics.DriftKernel.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer

/-- info: 'Navier.Semantics.DriftKernel.outer_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer_apply

/-- info: 'Navier.Semantics.DriftKernel.outer_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer_inner

/-- info: 'Navier.Semantics.DriftKernel.outer_inner_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer_inner_K

/-- info: 'Navier.Semantics.DriftKernel.outer_inner_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer_inner_one

/-- info: 'Navier.Semantics.DriftKernel.outer_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.outer_inner_le

/-- info: 'Navier.Semantics.DriftKernel.turn_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftKernel.turn_cauchy
