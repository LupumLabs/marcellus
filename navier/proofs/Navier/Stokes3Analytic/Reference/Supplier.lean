import Navier.Stokes3Analytic.Reference.Residual
import Navier.Stokes3Analytic.Reference.RestartMesh
import Navier.Stokes3Analytic.Error

/-! Finite Fourier packets from original rational Hermite rows.

Representatives are selected in the original integer index, before applying
the matrix whose columns are the problem's three frequencies. Both physical
signs are inserted. The positive amplitude retains the original phase and
the factor `-i`; no translated-frame or numerical-return premise is used.
-/

namespace Navier.Stokes3Analytic.Reference.Supplier

open Set FinitePath MeasureTheory Filter Topology
open scoped ENNReal

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

/-- Rust's first-nonzero-coordinate convention, on the raw index. -/
def Positive (m : Mode) : Prop :=
  0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ 0 < m 2)

instance positive_decidable (m : Mode) : Decidable (Positive m) := by
  unfold Positive
  infer_instance

def indexNorm (m : Mode) : ℤ := |m 0| + |m 1| + |m 2|

/-- The unordered denotation of `reference_modes(N)`. Ordering is a later
source adapter; the analytic packet reads each original row once. -/
noncomputable def rawModes (N : ℕ) : Finset Mode :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun m => Positive m ∧ indexNorm m ≤ (N : ℤ)

abbrev Index (N : ℕ) := ↥(rawModes N)

theorem mem_rawModes {N : ℕ} {m : Mode} :
    m ∈ rawModes N ↔ Positive m ∧ indexNorm m ≤ (N : ℤ) := by
  unfold rawModes
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have bounds : ∀ i, |m i| ≤ (N : ℤ) := by
      have a := abs_nonneg (m 0)
      have b := abs_nonneg (m 1)
      have c := abs_nonneg (m 2)
      have total := h.2
      unfold indexNorm at total
      intro i
      fin_cases i <;> dsimp <;> omega
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), h⟩
    exact Finset.mem_Icc.mpr (abs_le.mp (bounds i))

theorem positive_nonzero {m : Mode} (positive : Positive m) : m ≠ 0 := by
  intro zero
  subst m
  simp [Positive] at positive

theorem positive_not_neg {m : Mode} (positive : Positive m) : ¬ Positive (-m) := by
  simp only [Positive, Pi.neg_apply] at *
  omega

theorem index_positive {N : ℕ} (m : Index N) : Positive m.val :=
  (mem_rawModes.mp m.property).1

/-- `K[a,j]` is the original frequency `k_j[a]`. -/
def frequency (K : IntMatrix) (m : Mode) : Mode := K.mulVec m

theorem frequency_add (K : IntMatrix) (m n : Mode) :
    frequency K (m + n) = frequency K m + frequency K n :=
  Matrix.mulVec_add K m n

theorem frequency_neg (K : IntMatrix) (m : Mode) :
    frequency K (-m) = -frequency K m :=
  Matrix.mulVec_neg m K

/-- The finite integer determinant test supplies injectivity; it is not an
extra geometric or continuum premise. No division by the determinant occurs. -/
theorem frequency_injective {K : IntMatrix} (determinant : K.det ≠ 0) :
    Function.Injective (frequency K) := by
  intro m n equal
  have lifted := congrArg (fun v : Mode => K.adjugate.mulVec v) equal
  change K.adjugate.mulVec (K.mulVec m) = K.adjugate.mulVec (K.mulVec n) at lifted
  have scaled : K.det • m = K.det • n := by
    simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] using lifted
  funext i
  apply mul_left_cancel₀ determinant
  simpa only [Pi.smul_apply, smul_eq_mul] using congrFun scaled i

theorem index_frequency_injective {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) :
    Function.Injective (fun m : Index N => frequency K m.val) := by
  intro m n equal
  exact Subtype.ext (frequency_injective determinant equal)

theorem index_frequency_nonzero {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (m : Index N) : frequency K m.val ≠ 0 := by
  intro zero
  apply positive_nonzero (index_positive m)
  apply frequency_injective determinant
  simpa only [frequency, Matrix.mulVec_zero] using zero

theorem index_frequency_ne_neg {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (m n : Index N) : frequency K m.val ≠ -frequency K n.val := by
  intro equal
  have raw : m.val = -n.val := frequency_injective determinant
    (equal.trans (frequency_neg K n.val).symm)
  apply positive_not_neg (index_positive n)
  simpa only [raw] using index_positive m

noncomputable def positiveCarrier (K : IntMatrix) (N : ℕ) : Finset Mode :=
  Finset.univ.image fun m : Index N => frequency K m.val

noncomputable def negativeCarrier (K : IntMatrix) (N : ℕ) : Finset Mode :=
  Finset.univ.image fun m : Index N => -frequency K m.val

noncomputable def carrier (K : IntMatrix) (N : ℕ) : Finset Mode :=
  positiveCarrier K N ∪ negativeCarrier K N

theorem carrier_disjoint {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) :
    Disjoint (positiveCarrier K N) (negativeCarrier K N) := by
  apply Finset.disjoint_left.mpr
  intro l positive negative
  obtain ⟨m, _, hm⟩ := Finset.mem_image.mp positive
  obtain ⟨n, _, hn⟩ := Finset.mem_image.mp negative
  exact index_frequency_ne_neg determinant m n (hm.trans hn.symm)

theorem zero_not_carrier {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) :
    (0 : Mode) ∉ carrier K N := by
  intro inside
  rcases Finset.mem_union.mp inside with positive | negative
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp positive
    exact index_frequency_nonzero determinant m equal
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp negative
    exact index_frequency_nonzero determinant m (neg_eq_zero.mp equal)

/-- One complete signed pair, at the scalar coordinate level. -/
noncomputable def pairScalar (K : IntMatrix) (m : Mode) (a : Fin 3 → ℂ)
    (l : Mode) (i : Fin 3) : ℂ :=
  (if l = frequency K m then a i else 0) +
    (if l = -frequency K m then starRingEnd ℂ (a i) else 0)

/-- A finite sum at the actual physical integer modes. The use of `toLp`
retains the existing Euclidean coefficient norm, rather than a coordinate sup norm. -/
noncomputable def packet (K : IntMatrix) (N : ℕ) (a : Index N → Fin 3 → ℂ) : Coeff :=
  fun l => WithLp.toLp 2 fun i => ∑ m : Index N, pairScalar K m.val (a m) l i

theorem packet_positive {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (a : Index N → Fin 3 → ℂ) (m : Index N) :
    packet K N a (frequency K m.val) = WithLp.toLp 2 (a m) := by
  classical
  ext i
  change (∑ n : Index N, pairScalar K n.val (a n) (frequency K m.val) i) = a m i
  rw [Finset.sum_eq_single m]
  · simp [pairScalar, index_frequency_ne_neg determinant m m]
  · intro n _ distinct
    have different : frequency K m.val ≠ frequency K n.val :=
      fun equal => distinct (index_frequency_injective determinant equal).symm
    simp [pairScalar, different, index_frequency_ne_neg determinant m n]
  · exact fun absent => (absent (Finset.mem_univ m)).elim

theorem packet_negative {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (a : Index N → Fin 3 → ℂ) (m : Index N) :
    packet K N a (-frequency K m.val) =
      WithLp.toLp 2 (fun i => starRingEnd ℂ (a m i)) := by
  classical
  ext i
  change (∑ n : Index N, pairScalar K n.val (a n) (-frequency K m.val) i) =
    starRingEnd ℂ (a m i)
  rw [Finset.sum_eq_single m]
  · simp [pairScalar, (index_frequency_ne_neg determinant m m).symm]
  · intro n _ distinct
    have different : -frequency K m.val ≠ -frequency K n.val :=
      fun equal => distinct (index_frequency_injective determinant (neg_injective equal)).symm
    simp [pairScalar, different, (index_frequency_ne_neg determinant n m).symm]
  · exact fun absent => (absent (Finset.mem_univ m)).elim

theorem packet_real (K : IntMatrix) (N : ℕ) (a : Index N → Fin 3 → ℂ) :
    IsReal (packet K N a) := by
  classical
  intro l i
  change (∑ m : Index N, pairScalar K m.val (a m) (-l) i) =
    starRingEnd ℂ (∑ m : Index N, pairScalar K m.val (a m) l i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [pairScalar, map_add, neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> simp only [map_zero, starRingEnd_self_apply, zero_add, add_zero]
  ring

theorem packet_onCarrier (K : IntMatrix) (N : ℕ) (a : Index N → Fin 3 → ℂ) :
    OnCarrier (carrier K N) (packet K N a) := by
  classical
  intro l outside
  ext i
  change (∑ m : Index N, pairScalar K m.val (a m) l i) = 0
  apply Finset.sum_eq_zero
  intro m _
  have positive : l ≠ frequency K m.val := by
    intro equal
    apply outside
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, equal.symm⟩)
  have negative : l ≠ -frequency K m.val := by
    intro equal
    apply outside
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, equal.symm⟩)
  simp [pairScalar, positive, negative]

theorem packet_meanZero {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (a : Index N → Fin 3 → ℂ) : MeanZero (packet K N a) :=
  packet_onCarrier K N a 0 (zero_not_carrier determinant)

theorem carrier_lattice (K : IntMatrix) (N : ℕ) {l : Mode} (inside : l ∈ carrier K N) :
    l ∈ Lattice.latticeOf K := by
  rcases Finset.mem_union.mp inside with positive | negative
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp positive
    exact Lattice.mem_latticeOf.mpr ⟨m.val, equal⟩
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp negative
    apply Lattice.mem_latticeOf.mpr
    exact ⟨-m.val, (frequency_neg K m.val).trans equal⟩

theorem packet_lattice (K : IntMatrix) (N : ℕ) (a : Index N → Fin 3 → ℂ) :
    Lattice.Supported (Lattice.latticeOf K) (packet K N a) := by
  intro l outside
  exact packet_onCarrier K N a l (fun inside => outside (carrier_lattice K N inside))

/-- Each signed pair preserves divergence, including coincident frequencies. -/
theorem packet_solenoidal (K : IntMatrix) (N : ℕ) (L : Lengths)
    (a : Index N → Fin 3 → ℂ)
    (divergence : ∀ m, ∑ i, ((kappa L (frequency K m.val) i : ℝ) : ℂ) * a m i = 0) :
    Solenoidal L (packet K N a) := by
  classical
  intro l
  change (∑ i, ((kappa L l i : ℝ) : ℂ) *
    ∑ m : Index N, pairScalar K m.val (a m) l i) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  have positive : (∑ i, ((kappa L l i : ℝ) : ℂ) *
      (if l = frequency K m.val then a m i else 0)) = 0 := by
    by_cases equal : l = frequency K m.val
    · subst l
      simpa using divergence m
    · simp [equal]
  have negative : (∑ i, ((kappa L l i : ℝ) : ℂ) *
      (if l = -frequency K m.val then starRingEnd ℂ (a m i) else 0)) = 0 := by
    by_cases equal : l = -frequency K m.val
    · subst l
      have conjugate := congrArg (starRingEnd ℂ) (divergence m)
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at conjugate
      simpa only [if_pos rfl, if_true, kappa_neg, PiLp.neg_apply, Complex.ofReal_neg,
        neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using conjugate
    · simp [equal]
  simp only [pairScalar, mul_add, Finset.sum_add_distrib]
  rw [positive, negative, add_zero]

theorem norm_conjugate (a : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 fun i => starRingEnd ℂ (a i) : Vector)‖ =
      ‖(WithLp.toLp 2 a : Vector)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- Both signs contribute once. This is an equality for the full weighted norm. -/
theorem packet_normRho {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (a : Index N → Fin 3 → ℂ) (ρ : ℝ) (L : Lengths) :
    normRho ρ L (packet K N a) =
      2 * ∑ m : Index N, weight ρ L (frequency K m.val) * ‖(WithLp.toLp 2 (a m) : Vector)‖ := by
  classical
  rw [FinitePath.normRho_eq_sum (packet_onCarrier K N a)]
  rw [carrier, Finset.sum_union (carrier_disjoint determinant)]
  unfold positiveCarrier negativeCarrier
  rw [Finset.sum_image (fun m _ n _ equal => index_frequency_injective determinant equal),
    Finset.sum_image (fun m _ n _ equal => index_frequency_injective determinant
      (neg_injective equal))]
  simp_rw [packet_positive determinant, packet_negative determinant, weight_neg, norm_conjugate]
  ring

theorem continuous_packet {K : IntMatrix} {N : ℕ} {a : ℝ → Index N → Fin 3 → ℂ}
    (coefficients : ∀ m i, Continuous (fun t => a t m i)) (l : Mode) :
    Continuous (fun t => packet K N (a t) l) := by
  classical
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro m _
  unfold pairScalar
  apply Continuous.add
  · split_ifs <;> first | exact coefficients m i | exact continuous_const
  · split_ifs <;> first
      | exact Complex.continuous_conj.comp (coefficients m i)
      | exact continuous_const

theorem packet_pathIn {K : IntMatrix} {N : ℕ} {a : ℝ → Index N → Fin 3 → ℂ}
    (coefficients : ∀ m i, Continuous (fun t => a t m i)) (ρ T : ℝ) (L : Lengths) :
    Mild.PathIn ρ L T (fun t => packet K N (a t)) := by
  apply FinitePath.pathIn (S := carrier K N)
  · exact fun t _ => packet_onCarrier K N (a t)
  · exact fun l _ => (continuous_packet coefficients l).continuousOn

theorem packet_hasDerivAt {K : IntMatrix} {N : ℕ} {a : ℝ → Index N → Fin 3 → ℂ}
    {da : Index N → Fin 3 → ℂ} {t : ℝ}
    (derivative : ∀ m i, HasDerivAt (fun x => a x m i) (da m i) t) (l : Mode) :
    HasDerivAt (fun x => packet K N (a x) l) (packet K N da l) t := by
  classical
  have components : HasDerivAt
      (fun x i => ∑ m : Index N, pairScalar K m.val (a x m) l i)
      (fun i => ∑ m : Index N, pairScalar K m.val (da m) l i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply HasDerivAt.fun_sum
    intro m _
    have positive : HasDerivAt
        (fun x => if l = frequency K m.val then a x m i else 0)
        (if l = frequency K m.val then da m i else 0) t := by
      split_ifs <;> first | exact derivative m i | exact hasDerivAt_const t 0
    have conjugate : HasDerivAt (fun x => starRingEnd ℂ (a x m i))
        (starRingEnd ℂ (da m i)) t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (derivative m i)
    have negative : HasDerivAt
        (fun x => if l = -frequency K m.val then starRingEnd ℂ (a x m i) else 0)
        (if l = -frequency K m.val then starRingEnd ℂ (da m i) else 0) t := by
      split_ifs <;> first | exact conjugate | exact hasDerivAt_const t 0
    exact positive.add negative
  have mapped := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t components
  simpa only [packet, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv] using mapped

/-- The original `exp(+2*pi*i*m.phi)` and `-i` sine coefficient. -/
noncomputable def sineAmplitude (phi : Fin 3 → ℚ) (m : Mode) (b : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => -Complex.I * Residual.phase (fun j => (phi j : ℝ)) m * (b i : ℂ)

theorem conjugate_sineAmplitude (phi : Fin 3 → ℚ) (m : Mode) (b : Fin 3 → ℝ) (i : Fin 3) :
    starRingEnd ℂ (sineAmplitude phi m b i) =
      Complex.I * Residual.phase (fun j => (phi j : ℝ)) (-m) * (b i : ℂ) := by
  rw [Residual.phase_neg]
  simp [sineAmplitude]

/-- The original phase and sine factor are scalar in the physical coordinates. -/
theorem sineAmplitude_projected_zero (phi : Fin 3 → ℚ) (m : Mode)
    {L : Lengths} {l : Mode} {b : Fin 3 → ℝ}
    (divergence : ∑ i, kappa L l i * b i = 0) :
    ∑ i, ((kappa L l i : ℝ) : ℂ) * sineAmplitude phi m b i = 0 := by
  calc
    _ = (-Complex.I * Residual.phase (fun j => (phi j : ℝ)) m) *
        ((∑ i, kappa L l i * b i : ℝ) : ℂ) := by
      simp only [sineAmplitude, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [divergence, Complex.ofReal_zero, mul_zero]

theorem sineAmplitude_norm (phi : Fin 3 → ℚ) (m : Mode) (b : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (sineAmplitude phi m b) : Vector)‖ =
      ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3))‖ := by
  have factor : (WithLp.toLp 2 (sineAmplitude phi m b) : Vector) =
      (-Complex.I * Residual.phase (fun j => (phi j : ℝ)) m) •
        WithLp.toLp 2 (fun i => (b i : ℂ)) := by
    ext i
    rfl
  rw [factor, norm_smul, norm_mul, norm_neg, Complex.norm_I, Residual.norm_phase,
    one_mul, one_mul]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- Finite original rational rows, with one physical coordinate per row. -/
abbrev Rows (N M : ℕ) := Index N → Fin 3 → Hermite.Row M

/-- The admitted positive rational lengths in the existing Fourier class. -/
def rationalLengths (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) : Lengths where
  L i := (lengths i : ℝ)
  positive i := by exact_mod_cast positive i

/-- The exact `l_a/L_a` check on every original value and physical slope. -/
def NodalSolenoidal {N M : ℕ} (K : IntMatrix) (lengths : Fin 3 → ℚ)
    (r : Rows N M) : Prop :=
  ∀ (m : Index N) (n : Fin (M + 1)),
    (∑ i, ((frequency K m.val i : ℚ) / lengths i) * (r m i).nodes n = 0) ∧
      (∑ i, ((frequency K m.val i : ℚ) / lengths i) * (r m i).slopes n = 0)

/-- Casting the finite admission and restoring the common factor `2*pi`. -/
theorem nodalSolenoidal_real {K : IntMatrix} {N M : ℕ} (lengths : Fin 3 → ℚ)
    (positive : ∀ i, 0 < lengths i) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) (m : Index N) (n : Fin (M + 1)) :
    (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
        ((r m i).nodes n : ℝ) = 0) ∧
      (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
        ((r m i).slopes n : ℝ) = 0) := by
  have value : (∑ i, ((frequency K m.val i : ℝ) / (lengths i : ℝ)) *
      ((r m i).nodes n : ℝ)) = 0 := by exact_mod_cast (admitted m n).1
  have slope : (∑ i, ((frequency K m.val i : ℝ) / (lengths i : ℝ)) *
      ((r m i).slopes n : ℝ)) = 0 := by exact_mod_cast (admitted m n).2
  have factor (z : Fin 3 → ℝ) :
      (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i * z i) =
        (2 * Real.pi) * ∑ i, ((frequency K m.val i : ℝ) / (lengths i : ℝ)) * z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (2 * Real.pi * (frequency K m.val i : ℝ) / (lengths i : ℝ)) * z i = _
    ring
  constructor
  · rw [factor, value, mul_zero]
  · rw [factor, slope, mul_zero]

/-- Finite coordinate projection commutes with the original physical cubic. -/
theorem cell_projected_sum {M : ℕ} (w : Fin 3 → ℝ) (r : Fin 3 → Hermite.Row M)
    (h : ℝ) (c : ℕ) (t : ℝ) :
    (∑ i, w i * ((r i).cell h c).eval t) =
        (Hermite.physical ((c : ℝ) * h) h (Hermite.«local» h
          (∑ i, w i * (r i).nodeAt c) (∑ i, w i * (r i).nodeAt (c + 1))
          (∑ i, w i * (r i).slopeAt c) (∑ i, w i * (r i).slopeAt (c + 1)))).eval t ∧
      (∑ i, w i * ((r i).cell h c).rate t) =
        (Hermite.physical ((c : ℝ) * h) h (Hermite.«local» h
          (∑ i, w i * (r i).nodeAt c) (∑ i, w i * (r i).nodeAt (c + 1))
          (∑ i, w i * (r i).slopeAt c) (∑ i, w i * (r i).slopeAt (c + 1)))).rate t := by
  constructor
  · simp only [Hermite.Row.cell, Hermite.physical_eval]
    simp only [Hermite.«local», Hermite.Cubic.eval,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  · simp only [Hermite.Row.cell, Hermite.physical_rate]
    simp only [Hermite.«local», Hermite.Cubic.rate,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring

/-- Both endpoint values and physical slopes force the entire cell projection. -/
theorem nodalSolenoidal_cell {K : IntMatrix} {N M : ℕ} (lengths : Fin 3 → ℚ)
    (positive : ∀ i, 0 < lengths i) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) {c : ℕ} (inside : c < M)
    (h t : ℝ) (m : Index N) :
    (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
        ((r m i).cell h c).eval t = 0) ∧
      (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
        ((r m i).cell h c).rate t = 0) := by
  have original (n : ℕ) (within : n ≤ M) :
      (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
          (r m i).nodeAt n = 0) ∧
        (∑ i, kappa (rationalLengths lengths positive) (frequency K m.val) i *
          (r m i).slopeAt n = 0) := by
    simpa only [Hermite.Row.nodeAt, Hermite.Row.slopeAt, Nat.min_eq_left within] using
      nodalSolenoidal_real lengths positive r admitted m ⟨n, Nat.lt_succ_of_le within⟩
  obtain ⟨leftValue, leftSlope⟩ := original c (Nat.le_of_lt inside)
  obtain ⟨rightValue, rightSlope⟩ := original (c + 1) (by omega)
  have projected := cell_projected_sum
    (fun i => kappa (rationalLengths lengths positive) (frequency K m.val) i) (r m) h c t
  simp only [leftValue, rightValue, leftSlope, rightSlope] at projected
  simpa [Hermite.physical, Hermite.«local», Hermite.Cubic.eval, Hermite.Cubic.rate] using projected

noncomputable def cellWidth (T : ℚ) (M : ℕ) : ℝ := (T : ℝ) / (M : ℝ)

theorem cellWidth_cast (T : ℚ) (M : ℕ) :
    cellWidth T M = ((T / (M : ℚ) : ℚ) : ℝ) := by
  simp [cellWidth]

theorem cellWidth_pos {T : ℚ} {M : ℕ} (horizon : 0 < T) (cells : 0 < M) :
    0 < cellWidth T M :=
  div_pos (by exact_mod_cast horizon) (by exact_mod_cast cells)

theorem cellWidth_horizon (T : ℚ) {M : ℕ} (cells : 0 < M) :
    (M : ℝ) * cellWidth T M = (T : ℝ) := by
  have nonzero : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt cells)
  unfold cellWidth
  field_simp [nonzero]

noncomputable def rowAmplitude {N M : ℕ} (phi : Fin 3 → ℚ) (h : ℝ) (r : Rows N M)
    (t : ℝ) (m : Index N) : Fin 3 → ℂ :=
  sineAmplitude phi m.val (fun i => (r m i).value h t)

noncomputable def rowRate {N M : ℕ} (phi : Fin 3 → ℚ) (h : ℝ) (r : Rows N M)
    (t : ℝ) (m : Index N) : Fin 3 → ℂ :=
  sineAmplitude phi m.val (fun i => (r m i).derivative h t)

theorem rowAmplitude_derivative {N M : ℕ} (phi : Fin 3 → ℚ) (h : ℝ) (r : Rows N M)
    (t : ℝ) (m : Index N) (i : Fin 3) :
    HasDerivAt (fun x => rowAmplitude phi h r x m i) (rowRate phi h r t m i) t := by
  have converted := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((r m i).hasDerivAt_value h t)
  simpa only [rowAmplitude, rowRate, sineAmplitude, Function.comp_def, Complex.ofRealCLM_apply]
    using converted.const_mul (-Complex.I * Residual.phase (fun j => (phi j : ℝ)) m.val)

theorem rowRate_continuous {N M : ℕ} (phi : Fin 3 → ℚ) (h : ℝ) (r : Rows N M)
    (m : Index N) (i : Fin 3) : Continuous (fun t => rowRate phi h r t m i) :=
  continuous_const.mul (Complex.continuous_ofReal.comp ((r m i).continuous_derivative h))

noncomputable def reference {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (t : ℝ) : Coeff :=
  packet K N (rowAmplitude phi (cellWidth T M) r t)

noncomputable def referenceRate {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (t : ℝ) : Coeff :=
  packet K N (rowRate phi (cellWidth T M) r t)

theorem reference_positive {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (T : ℚ) (r : Rows N M) (t : ℝ) (m : Index N) :
    reference K phi T r t (frequency K m.val) =
      WithLp.toLp 2 (sineAmplitude phi m.val (fun i => (r m i).value (cellWidth T M) t)) :=
  packet_positive determinant _ m

theorem reference_negative {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (T : ℚ) (r : Rows N M) (t : ℝ) (m : Index N) :
    reference K phi T r t (-frequency K m.val) = WithLp.toLp 2 (fun i =>
      Complex.I * Residual.phase (fun j => (phi j : ℝ)) (-m.val) *
        ((r m i).value (cellWidth T M) t : ℂ)) := by
  rw [reference, packet_negative determinant]
  ext i
  exact conjugate_sineAmplitude phi m.val _ i

theorem reference_real {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (t : ℝ) : IsReal (reference K phi T r t) :=
  packet_real K N _

theorem reference_meanZero {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (T : ℚ) (r : Rows N M) (t : ℝ) :
    MeanZero (reference K phi T r t) :=
  packet_meanZero determinant _

theorem reference_lattice {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (t : ℝ) :
    Lattice.Supported (Lattice.latticeOf K) (reference K phi T r t) :=
  packet_lattice K N _

theorem reference_normRho {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (T : ℚ) (r : Rows N M) (t ρ : ℝ) (L : Lengths) :
    normRho ρ L (reference K phi T r t) = 2 * ∑ m : Index N,
      weight ρ L (frequency K m.val) *
        ‖(WithLp.toLp 2 (fun i => (r m i).value (cellWidth T M) t) :
          EuclideanSpace ℝ (Fin 3))‖ := by
  rw [reference, packet_normRho determinant]
  simp only [rowAmplitude, sineAmplitude_norm]

theorem reference_derivative {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (t : ℝ) (l : Mode) :
    HasDerivAt (fun x => reference K phi T r x l) (referenceRate K phi T r t l) t :=
  packet_hasDerivAt (rowAmplitude_derivative phi (cellWidth T M) r t) l

theorem referenceRate_continuous {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (l : Mode) : Continuous (fun t => referenceRate K phi T r t l) :=
  continuous_packet (rowRate_continuous phi (cellWidth T M) r) l

theorem reference_pathIn {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) (T : ℚ)
    (r : Rows N M) (ρ : ℝ) (L : Lengths) : Mild.PathIn ρ L (T : ℝ) (reference K phi T r) := by
  apply packet_pathIn
  intro m i
  exact continuous_iff_continuousAt.mpr fun t =>
    (rowAmplitude_derivative phi (cellWidth T M) r t m i).continuousAt

/-- The global signed packet uses the original cell polynomial and physical
rate on each closed cell. At a shared endpoint both adjacent formulas apply. -/
theorem reference_on_cell {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) {c : ℕ} (inside : c < M)
    {t : ℝ} (time : t ∈ Icc ((c : ℝ) * cellWidth T M) ((c + 1 : ℕ) * cellWidth T M)) :
    reference K phi T r t = packet K N (fun m => sineAmplitude phi m.val
        (fun i => ((r m i).cell (cellWidth T M) c).eval t)) ∧
      referenceRate K phi T r t = packet K N (fun m => sineAmplitude phi m.val
        (fun i => ((r m i).cell (cellWidth T M) c).rate t)) := by
  constructor
  · apply congrArg (packet K N)
    funext m i
    unfold rowAmplitude sineAmplitude
    dsimp only
    rw [((r m i).on_cell (cellWidth_pos horizon cells) inside time).1]
  · apply congrArg (packet K N)
    funext m i
    unfold rowRate sineAmplitude
    dsimp only
    rw [((r m i).on_cell (cellWidth_pos horizon cells) inside time).2]

/-- Recovery uses the original shared node and physical-slope words, including
the terminal node. It is valid for every positive original duration. -/
theorem reference_at_node {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (n : Fin (M + 1)) (m : Index N) :
    reference K phi T r ((n : ℕ) * cellWidth T M) (frequency K m.val) =
        WithLp.toLp 2 (sineAmplitude phi m.val (fun i => ((r m i).nodes n : ℝ))) ∧
      referenceRate K phi T r ((n : ℕ) * cellWidth T M) (frequency K m.val) =
        WithLp.toLp 2 (sineAmplitude phi m.val (fun i => ((r m i).slopes n : ℝ))) := by
  constructor
  · rw [reference, packet_positive determinant]
    ext i
    change -Complex.I * Residual.phase (fun j => (phi j : ℝ)) m.val *
      ((r m i).value (cellWidth T M) ((n : ℕ) * cellWidth T M) : ℂ) = _
    rw [((r m i).at_node cells (cellWidth_pos horizon cells) n).1]
    rfl
  · rw [referenceRate, packet_positive determinant]
    ext i
    change -Complex.I * Residual.phase (fun j => (phi j : ℝ)) m.val *
      ((r m i).derivative (cellWidth T M) ((n : ℕ) * cellWidth T M) : ℂ) = _
    rw [((r m i).at_node cells (cellWidth_pos horizon cells) n).2]
    rfl

/-- Original nodal admission supplies both signed fields on each closed cell. -/
theorem reference_solenoidal_on_cell {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) {c : ℕ} (inside : c < M) {t : ℝ}
    (time : t ∈ Icc ((c : ℝ) * cellWidth T M) ((c + 1 : ℕ) * cellWidth T M)) :
    Solenoidal (rationalLengths lengths positive) (reference K phi T r t) ∧
      Solenoidal (rationalLengths lengths positive) (referenceRate K phi T r t) := by
  obtain ⟨value, rate⟩ := reference_on_cell K phi horizon cells r inside time
  constructor
  · rw [value]
    apply packet_solenoidal
    intro m
    exact sineAmplitude_projected_zero phi m.val
      (nodalSolenoidal_cell lengths positive r admitted inside (cellWidth T M) t m).1
  · rw [rate]
    apply packet_solenoidal
    intro m
    exact sineAmplitude_projected_zero phi m.val
      (nodalSolenoidal_cell lengths positive r admitted inside (cellWidth T M) t m).2

/-- Closed-cell coverage includes the original initial and terminal times. -/
theorem reference_solenoidal_on_horizon {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    Solenoidal (rationalLengths lengths positive) (reference K phi T r t) ∧
      Solenoidal (rationalLengths lengths positive) (referenceRate K phi T r t) := by
  have covered : t ∈ Icc 0 ((M : ℝ) * cellWidth T M) := by
    rw [cellWidth_horizon T cells]
    exact time
  obtain ⟨c, cellTime⟩ := Hermite.exists_cell cells (cellWidth_pos horizon cells) covered
  exact reference_solenoidal_on_cell phi lengths positive horizon cells r admitted c.isLt cellTime

theorem reference_solenoidal {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    Solenoidal (rationalLengths lengths positive) (reference K phi T r t) :=
  (reference_solenoidal_on_horizon phi lengths positive horizon cells r admitted time).1

theorem referenceRate_solenoidal {K : IntMatrix} {N M : ℕ} (phi : Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (admitted : NodalSolenoidal K lengths r) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    Solenoidal (rationalLengths lengths positive) (referenceRate K phi T r t) :=
  (reference_solenoidal_on_horizon phi lengths positive horizon cells r admitted time).2

/-- The three original raw unit indices used by the initial-node admission. -/
def unit (j : Fin 3) : Mode := fun i => if i = j then 1 else 0

theorem unit_injective : Function.Injective unit := by
  intro i j equal
  by_contra different
  have coordinate := congrFun equal i
  simp [unit, different] at coordinate

theorem unit_positive (j : Fin 3) : Positive (unit j) := by
  fin_cases j <;> decide

theorem unit_indexNorm (j : Fin 3) : indexNorm (unit j) = 1 := by
  fin_cases j <;> decide

def unitIndex {N : ℕ} (order : 1 ≤ N) (j : Fin 3) : Index N :=
  ⟨unit j, mem_rawModes.mpr ⟨unit_positive j, by
    rw [unit_indexNorm]
    exact_mod_cast order⟩⟩

theorem unitIndex_injective {N : ℕ} (order : 1 ≤ N) :
    Function.Injective (unitIndex order) := by
  intro i j equal
  exact unit_injective (congrArg Subtype.val equal)

theorem frequency_unit (K : IntMatrix) (j : Fin 3) :
    frequency K (unit j) = fun i => K i j := by
  funext i
  change (∑ a, K i a * (if a = j then 1 else 0)) = K i j
  simp [mul_ite]

theorem phase_unit (phi : Fin 3 → ℚ) (j : Fin 3) :
    Residual.phase (fun i => (phi i : ℝ)) (unit j) =
      Complex.exp (((2 * Real.pi * (phi j : ℝ) : ℝ) : ℂ) * Complex.I) := by
  simp [Residual.phase, Residual.phaseAngle, unit, ite_mul]

/-- The original three sine velocities, columns and phases, independent of rows. -/
noncomputable def initialField (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) : Coeff :=
  let a : Fin 3 → Fin 3 → ℂ := fun j i =>
    -Complex.I * Complex.exp (((2 * Real.pi * (phi j : ℝ) : ℝ) : ℂ) * Complex.I) *
      (((A j i / 2 : ℚ) : ℝ) : ℂ)
  fun l => WithLp.toLp 2 fun i => ∑ j : Fin 3,
    ((if l = (fun k => K k j) then a j i else 0) +
      (if l = -(fun k => K k j) then starRingEnd ℂ (a j i) else 0))

theorem initialField_apply (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (l : Mode) (i : Fin 3) :
    initialField K phi A l i = ∑ j : Fin 3,
      pairScalar K (unit j)
        (sineAmplitude phi (unit j) (fun k => ((A j k / 2 : ℚ) : ℝ))) l i := by
  simp only [initialField, pairScalar, frequency_unit, sineAmplitude, phase_unit]

theorem initialField_onCarrier {N : ℕ} (order : 1 ≤ N) (K : IntMatrix)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) :
    OnCarrier (carrier K N) (initialField K phi A) := by
  classical
  intro l outside
  ext i
  rw [initialField_apply]
  change (∑ j : Fin 3, pairScalar K (unit j)
    (sineAmplitude phi (unit j) (fun k => ((A j k / 2 : ℚ) : ℝ))) l i) = 0
  apply Finset.sum_eq_zero
  intro j _
  have positive : l ≠ frequency K (unit j) := by
    intro equal
    apply outside
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨unitIndex order j, Finset.mem_univ _, equal.symm⟩)
  have negative : l ≠ -frequency K (unit j) := by
    intro equal
    apply outside
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨unitIndex order j, Finset.mem_univ _, equal.symm⟩)
  simp [pairScalar, positive, negative]

/-- `node0` is `A_j/2` on `e_j` and zero on every other original raw row. -/
def InitialNodes {N M : ℕ} (A : Fin 3 → Fin 3 → ℚ) (r : Rows N M) : Prop :=
  ∀ (m : Index N) (i : Fin 3),
    (∀ j, m.val = unit j → (r m i).nodes 0 = A j i / 2) ∧
      ((∀ j, m.val ≠ unit j) → (r m i).nodes 0 = 0)

theorem initial_packet {N M : ℕ} (order : 1 ≤ N) (K : IntMatrix)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (r : Rows N M)
    (admitted : InitialNodes A r) :
    packet K N (fun m => sineAmplitude phi m.val (fun i => ((r m i).nodes 0 : ℝ))) =
      initialField K phi A := by
  classical
  funext l
  ext i
  rw [initialField_apply]
  let f : Index N → ℂ := fun m =>
    pairScalar K m.val (sineAmplitude phi m.val (fun k => ((r m k).nodes 0 : ℝ))) l i
  let units : Finset (Index N) := Finset.univ.image (unitIndex order)
  change (∑ m : Index N, f m) = ∑ j : Fin 3,
    pairScalar K (unit j)
      (sineAmplitude phi (unit j) (fun k => ((A j k / 2 : ℚ) : ℝ))) l i
  calc
    _ = ∑ m ∈ units, f m := by
      symm
      apply Finset.sum_subset (Finset.subset_univ units)
      intro m _ outside
      have off : ∀ j, m.val ≠ unit j := by
        intro j equal
        apply outside
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_univ j, (show m = unitIndex order j from Subtype.ext equal).symm⟩
      simp [f, pairScalar, sineAmplitude, (admitted m i).2 off]
    _ = ∑ j : Fin 3, f (unitIndex order j) := by
      dsimp only [units]
      rw [Finset.sum_image (fun j _ k _ equal => unitIndex_injective order equal)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have words : (fun k => ((r (unitIndex order j) k).nodes 0 : ℝ)) =
          fun k => ((A j k / 2 : ℚ) : ℝ) := by
        funext k
        rw [(admitted (unitIndex order j) k).1 j rfl]
      change pairScalar K (unit j)
        (sineAmplitude phi (unit j) (fun k => ((r (unitIndex order j) k).nodes 0 : ℝ))) l i = _
      rw [words]

/-- Initial recovery follows from the original node words, without a determinant. -/
theorem reference_initial {N M : ℕ} (order : 1 ≤ N) (K : IntMatrix)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (admitted : InitialNodes A r) :
    reference K phi T r 0 = initialField K phi A := by
  calc
    _ = packet K N (fun m => sineAmplitude phi m.val (fun i => ((r m i).nodes 0 : ℝ))) := by
      apply congrArg (packet K N)
      funext m i
      unfold rowAmplitude sineAmplitude
      dsimp only
      have node : (r m i).value (cellWidth T M) 0 = ((r m i).nodes 0 : ℝ) := by
        simpa only [Fin.val_zero, Nat.cast_zero, zero_mul] using
          ((r m i).at_node cells (cellWidth_pos horizon cells) (0 : Fin (M + 1))).1
      rw [node]
    _ = _ := initial_packet order K phi A r admitted

/-- Real coordinate addition commutes with both signed sine coefficients. -/
theorem packet_sine_add (K : IntMatrix) (N : ℕ) (phi : Fin 3 → ℚ)
    (b c : Index N → Fin 3 → ℝ) :
    packet K N (fun m => sineAmplitude phi m.val (fun i => b m i + c m i)) =
      packet K N (fun m => sineAmplitude phi m.val (b m)) +
        packet K N (fun m => sineAmplitude phi m.val (c m)) := by
  classical
  funext l
  ext i
  simp only [Pi.add_apply, PiLp.add_apply]
  change (∑ m : Index N, pairScalar K m.val
      (sineAmplitude phi m.val (fun k => b m k + c m k)) l i) =
    (∑ m : Index N, pairScalar K m.val (sineAmplitude phi m.val (b m)) l i) +
      ∑ m : Index N, pairScalar K m.val (sineAmplitude phi m.val (c m)) l i
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold pairScalar
  split_ifs <;>
    simp only [sineAmplitude, Complex.ofReal_add, map_add, map_mul, Complex.conj_ofReal,
      zero_add, add_zero] <;> ring

theorem packet_sine_real_smul (K : IntMatrix) (N : ℕ) (phi : Fin 3 → ℚ)
    (s : ℝ) (b : Index N → Fin 3 → ℝ) :
    packet K N (fun m => sineAmplitude phi m.val (fun i => s * b m i)) =
      s • packet K N (fun m => sineAmplitude phi m.val (b m)) := by
  classical
  funext l
  ext i
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
  change (∑ m : Index N, pairScalar K m.val
      (sineAmplitude phi m.val (fun k => s * b m k)) l i) =
    (s : ℂ) * ∑ m : Index N, pairScalar K m.val (sineAmplitude phi m.val (b m)) l i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold pairScalar
  split_ifs <;> simp only [sineAmplitude, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
    zero_add, add_zero, mul_zero] <;> ring

/-- The four Hermite table entries read the original adjacent node and slope words. -/
noncomputable def cellScalarCoefficients {M : ℕ} (h : ℝ) (r : Hermite.Row M)
    (c : Fin M) : Fin 4 → ℝ :=
  let left : Fin (M + 1) := ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
  let right : Fin (M + 1) := ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩
  let p := Hermite.«local» h (r.nodes left) (r.nodes right) (r.slopes left) (r.slopes right)
  ![p.c0, p.c1, p.c2, p.c3]

/-- Every table coefficient is a complete signed packet at the physical modes. -/
noncomputable def cellCoefficients {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (h : ℝ) (r : Rows N M) (c : Fin M) : Fin 4 → Coeff :=
  fun j => packet K N (fun m => sineAmplitude phi m.val
    (fun i => cellScalarCoefficients h (r m i) c j))

theorem cellCoefficients_onCarrier {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (h : ℝ) (r : Rows N M) (c : Fin M) (j : Fin 4) :
    OnCarrier (carrier K N) (cellCoefficients K phi h r c j) :=
  packet_onCarrier K N _

/-- The rate uses the physical factor `2/h`, directly at both closed endpoints. -/
theorem cellScalar_expansion {M : ℕ} (h : ℝ) (r : Hermite.Row M) (c : Fin M) (t : ℝ) :
    let s := Residual.cellCoordinate ((c : ℕ) * h) h t
    ((r.cell h c.val).eval t =
        cellScalarCoefficients h r c 0 + s * cellScalarCoefficients h r c 1 +
          s ^ 2 * cellScalarCoefficients h r c 2 + s ^ 3 * cellScalarCoefficients h r c 3) ∧
      ((r.cell h c.val).rate t = (2 / h) *
        (cellScalarCoefficients h r c 1 + (2 * s) * cellScalarCoefficients h r c 2 +
          (3 * s ^ 2) * cellScalarCoefficients h r c 3)) := by
  dsimp only
  have coordinate : 2 * (t - (c : ℕ) * h) / h - 1 =
      Residual.cellCoordinate ((c : ℕ) * h) h t := by
    unfold Residual.cellCoordinate
    ring
  constructor
  · rw [Hermite.Row.cell, Hermite.physical_eval, coordinate]
    dsimp only [cellScalarCoefficients]
    simp only [Hermite.Row.nodeAt, Hermite.Row.slopeAt,
      Nat.min_eq_left (Nat.le_of_lt c.isLt), Nat.min_eq_left (Nat.succ_le_of_lt c.isLt)]
    simp only [Hermite.Cubic.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Hermite.«local»]
    ring
  · rw [Hermite.Row.cell, Hermite.physical_rate, coordinate]
    dsimp only [cellScalarCoefficients]
    simp only [Hermite.Row.nodeAt, Hermite.Row.slopeAt,
      Nat.min_eq_left (Nat.le_of_lt c.isLt), Nat.min_eq_left (Nat.succ_le_of_lt c.isLt)]
    simp only [Hermite.Cubic.rate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Hermite.«local»]
    ring

theorem cell_packet_cubic {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (h : ℝ) (r : Rows N M) (c : Fin M) (t : ℝ) :
    packet K N (fun m => sineAmplitude phi m.val (fun i => ((r m i).cell h c.val).eval t)) =
        Residual.cubicPath ((c : ℕ) * h) h (cellCoefficients K phi h r c) t ∧
      packet K N (fun m => sineAmplitude phi m.val (fun i => ((r m i).cell h c.val).rate t)) =
        Residual.cubicRate ((c : ℕ) * h) h (cellCoefficients K phi h r c) t := by
  let s := Residual.cellCoordinate ((c : ℕ) * h) h t
  constructor
  · calc
      _ = packet K N (fun m => sineAmplitude phi m.val (fun i =>
          cellScalarCoefficients h (r m i) c 0 + s * cellScalarCoefficients h (r m i) c 1 +
            s ^ 2 * cellScalarCoefficients h (r m i) c 2 +
              s ^ 3 * cellScalarCoefficients h (r m i) c 3)) := by
        apply congrArg (packet K N)
        funext m i
        unfold sineAmplitude
        dsimp only
        rw [(cellScalar_expansion h (r m i) c t).1]
      _ = _ := by
        rw [Residual.cubicPath, Residual.polynomial_four]
        simp only [s, cellCoefficients, packet_sine_add, packet_sine_real_smul]
  · calc
      _ = packet K N (fun m => sineAmplitude phi m.val (fun i => (2 / h) *
          (cellScalarCoefficients h (r m i) c 1 + (2 * s) * cellScalarCoefficients h (r m i) c 2 +
            (3 * s ^ 2) * cellScalarCoefficients h (r m i) c 3))) := by
        apply congrArg (packet K N)
        funext m i
        unfold sineAmplitude
        dsimp only
        rw [(cellScalar_expansion h (r m i) c t).2]
      _ = _ := by
        rw [Residual.cubicRate, Residual.physicalDerivative]
        simp only [s, cellCoefficients, packet_sine_add, packet_sine_real_smul]

/-- The actual global reference and physical rate equal this cell's cubic packets. -/
theorem reference_cubic_on_cell {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M) {t : ℝ}
    (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    reference K phi T r t = Residual.cubicPath ((c : ℕ) * cellWidth T M) (cellWidth T M)
        (cellCoefficients K phi (cellWidth T M) r c) t ∧
      referenceRate K phi T r t = Residual.cubicRate ((c : ℕ) * cellWidth T M) (cellWidth T M)
        (cellCoefficients K phi (cellWidth T M) r c) t := by
  obtain ⟨value, rate⟩ := reference_on_cell K phi horizon cells r c.isLt time
  obtain ⟨cubic, cubicRate⟩ := cell_packet_cubic K phi (cellWidth T M) r c t
  exact ⟨value.trans cubic, rate.trans cubicRate⟩

/-- All seven residual coefficients apply to the actual reference and original `U`. -/
theorem reference_residual_on_cell {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M) {t : ℝ}
    (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r) t =
      Residual.polynomial
        (Residual.residualCoefficients nu L (cellWidth T M) (initialField K phi A)
          (cellCoefficients K phi (cellWidth T M) r c))
        (Residual.cellCoordinate ((c : ℕ) * cellWidth T M) (cellWidth T M) t) := by
  obtain ⟨value, rate⟩ := reference_cubic_on_cell K phi horizon cells r c time
  calc
    _ = Residual.actual nu L (initialField K phi A)
        (Residual.cubicPath ((c : ℕ) * cellWidth T M) (cellWidth T M)
          (cellCoefficients K phi (cellWidth T M) r c))
        (Residual.cubicRate ((c : ℕ) * cellWidth T M) (cellWidth T M)
          (cellCoefficients K phi (cellWidth T M) r c)) t := by
      simp only [Residual.actual, value, rate]
    _ = _ := Residual.cell_residual_expansion
      (cellCoefficients_onCarrier K phi (cellWidth T M) r c)
      nu L ((c : ℕ) * cellWidth T M) (cellWidth T M) (initialField K phi A) t

theorem reference_residual_majorant {N M : ℕ} (order : 1 ≤ N) (K : IntMatrix)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu ρ : ℝ) (L : Lengths) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M) {t : ℝ}
    (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    normRho ρ L
        (Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r) t) ≤
      Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)) ρ L 0
        (Residual.residualCoefficients nu L (cellWidth T M) (initialField K phi A)
          (cellCoefficients K phi (cellWidth T M) r c)) := by
  obtain ⟨value, rate⟩ := reference_cubic_on_cell K phi horizon cells r c time
  have endpoint : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M =
      (c : ℕ) * cellWidth T M + cellWidth T M := by
    push_cast
    ring
  have closed : t ∈ Icc ((c : ℕ) * cellWidth T M)
      ((c : ℕ) * cellWidth T M + cellWidth T M) := by
    exact ⟨time.1, by simpa only [endpoint] using time.2⟩
  have bound := Residual.cell_residual_majorant (initialField_onCarrier order K phi A)
    (cellCoefficients_onCarrier K phi (cellWidth T M) r c) nu ρ L
    (cellWidth_pos horizon cells) closed
  simpa only [Residual.actual, value, rate] using bound

/-- The full norm and first two physical moments follow from finite cell sums. -/
theorem reference_cell_bounds {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (ρ : ℝ) (L : Lengths) {T : ℚ} (horizon : 0 < T) (cells : 0 < M)
    (r : Rows N M) (c : Fin M) {t : ℝ}
    (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    normRho ρ L (reference K phi T r t) ≤
        Residual.majorant (carrier K N) ρ L 0 (cellCoefficients K phi (cellWidth T M) r c) ∧
      H ρ L (reference K phi T r t) ≤
        Residual.majorant (carrier K N) ρ L 1 (cellCoefficients K phi (cellWidth T M) r c) ∧
      Q ρ L (reference K phi T r t) ≤
        Residual.majorant (carrier K N) ρ L 2 (cellCoefficients K phi (cellWidth T M) r c) := by
  have value := (reference_cubic_on_cell K phi horizon cells r c time).1
  have endpoint : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M =
      (c : ℕ) * cellWidth T M + cellWidth T M := by
    push_cast
    ring
  have closed : t ∈ Icc ((c : ℕ) * cellWidth T M)
      ((c : ℕ) * cellWidth T M + cellWidth T M) :=
    ⟨time.1, by simpa only [endpoint] using time.2⟩
  have inside := Residual.cellCoordinate_inside (cellWidth_pos horizon cells) closed
  have finite := cellCoefficients_onCarrier K phi (cellWidth T M) r c
  constructor
  · simpa only [value, Residual.cubicPath] using
      Residual.polynomial_normRho_le finite ρ L inside
  constructor
  · simpa only [value, Residual.cubicPath] using Residual.polynomial_H_le finite ρ L inside
  · simpa only [value, Residual.cubicPath] using Residual.polynomial_Q_le finite ρ L inside

theorem reference_residual_onCarrier {N M : ℕ} (order : 1 ≤ N) (K : IntMatrix)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths)
    (T : ℚ) (r : Rows N M) (t : ℝ) :
    OnCarrier (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
      (Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r) t) :=
  Residual.actual_onCarrier (initialField_onCarrier order K phi A)
    (packet_onCarrier K N _) (packet_onCarrier K N _) nu L

theorem reference_residual_continuousOn_cell {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M) (l : Mode) :
    ContinuousOn (fun t => Residual.actual nu L (initialField K phi A)
      (reference K phi T r) (referenceRate K phi T r) t l)
        (Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) := by
  apply (Residual.cell_residual_continuous (cellCoefficients_onCarrier K phi (cellWidth T M) r c)
    nu L ((c : ℕ) * cellWidth T M) (cellWidth T M) (initialField K phi A) l).continuousOn.congr
  intro t time
  obtain ⟨value, rate⟩ := reference_cubic_on_cell K phi horizon cells r c time
  simp only [Residual.actual, value, rate]

/-- The integrating factor uses the defined global residual and physical rate. -/
theorem reference_duhamel {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M)
    (s t : ℝ) (l : Mode) :
    reference K phi T r t l = (Mild.heat nu (t - s) L l : ℂ) • reference K phi T r s l +
      ∫ τ in s..t, (Mild.heat nu (t - τ) L l : ℂ) •
        (Residual.forcing nu L (initialField K phi A) τ l -
          Bilinear.B L (reference K phi T r τ) (reference K phi T r τ) l +
            Residual.actual nu L (initialField K phi A)
              (reference K phi T r) (referenceRate K phi T r) τ l) :=
  Residual.duhamel_of_derivative nu L (initialField K phi A)
    (reference K phi T r) (referenceRate K phi T r)
    (reference_derivative K phi T r) (referenceRate_continuous K phi T r) s t l

/-- Every substep inside an original cell has finite integrated dissipation. -/
theorem reference_dissipation_bound {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (ρ : ℝ) (L : Lengths) {T : ℚ} (horizon : 0 < T) (cells : 0 < M)
    (r : Rows N M) (c : Fin M) {s t : ℝ}
    (substep : Icc s t ⊆ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    (∫⁻ x in Ioc s t, Dissipation.dissipation ρ L (reference K phi T r x)) ≤
        ENNReal.ofReal
          (Residual.majorant (carrier K N) ρ L 2 (cellCoefficients K phi (cellWidth T M) r c)) *
            volume (Ioc s t) ∧
      (∫⁻ x in Ioc s t, Dissipation.dissipation ρ L (reference K phi T r x)) ≠ ∞ := by
  have endpoint : ((c.val + 1 : ℕ) : ℝ) * cellWidth T M =
      (c : ℕ) * cellWidth T M + cellWidth T M := by
    push_cast
    ring
  apply Residual.cell_dissipation_bound_of_on_cell
    (cellCoefficients_onCarrier K phi (cellWidth T M) r c) ρ L (cellWidth_pos horizon cells)
    (by simpa only [endpoint] using substep)
  intro x time
  exact (reference_cubic_on_cell K phi horizon cells r c
    ⟨time.1, by simpa only [endpoint] using time.2⟩).1

theorem cell_subset_horizon {T : ℚ} {M : ℕ} (horizon : 0 < T) (cells : 0 < M)
    (c : Fin M) :
    Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M) ⊆ Icc 0 (T : ℝ) := by
  apply Icc_subset_Icc
  · exact mul_nonneg (Nat.cast_nonneg c.val) (cellWidth_pos horizon cells).le
  · rw [← cellWidth_horizon T cells]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt c.isLt) (cellWidth_pos horizon cells).le

theorem initialField_properties {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r) :
    IsReal (initialField K phi A) ∧ MeanZero (initialField K phi A) ∧
      Solenoidal (rationalLengths lengths positive) (initialField K phi A) := by
  rw [← reference_initial order K phi A horizon cells r initial]
  exact ⟨reference_real K phi T r 0, reference_meanZero determinant phi T r 0,
    reference_solenoidal phi lengths positive horizon cells r nodal
      ⟨le_rfl, by exact_mod_cast horizon.le⟩⟩

/-- A finite scalar sum supplies the bound for the original constant forcing. -/
theorem original_forcingPath {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r) (nu ρ G : ℝ)
    (source : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖Residual.diagonal nu (rationalLengths lengths positive) (initialField K phi A) l‖) ≤ G) :
    Local.ForcingPath ρ (rationalLengths lengths positive) (T : ℝ) G
      (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) := by
  let L := rationalLengths lengths positive
  have properties := initialField_properties order determinant phi A lengths positive
    horizon cells r nodal initial
  have finite := Residual.diagonal_onCarrier (initialField_onCarrier order K phi A) nu L
  refine ⟨FinitePath.pathIn (fun _ _ => finite) (fun _ _ => continuousOn_const),
    (fun _ _ => Residual.diagonal_real properties.1 nu L), ?_, ?_, ?_⟩
  · intro t time
    change Residual.diagonal nu L (initialField K phi A) 0 = 0
    simp only [Residual.diagonal, show initialField K phi A 0 = 0 from properties.2.1, smul_zero]
  · intro t time l
    change (∑ i, ((kappa L l i : ℝ) : ℂ) *
      (((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) * initialField K phi A l i)) = 0
    calc
      _ = ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) *
          ∑ i, ((kappa L l i : ℝ) : ℂ) * initialField K phi A l i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [properties.2.2 l, mul_zero]
  · intro t time
    change normRho ρ L (Residual.diagonal nu L (initialField K phi A)) ≤ G
    rw [FinitePath.normRho_eq_sum finite]
    exact source

/-- A unit-factor substep consumes finite coefficient comparisons for the actual rows. -/
theorem reference_error_barrier {nu : ℚ} (contract : Continuation.SubstepContract nu)
    {N M : ℕ} (order : 1 ≤ N) (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (ρ : ℝ) (radius : 0 ≤ ρ) (c : Fin M) (a : ℝ)
    (lower : (c : ℕ) * cellWidth T M ≤ a)
    (upper : a + contract.h ≤ (c.val + 1 : ℕ) * cellWidth T M)
    (velocity : Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 0
      (cellCoefficients K phi (cellWidth T M) r c) ≤ contract.V)
    (damping : Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 1
      (cellCoefficients K phi (cellWidth T M) r c) ≤ contract.D)
    (residual : Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
      ρ (rationalLengths lengths positive) 0
      (Residual.residualCoefficients nu (rationalLengths lengths positive) (cellWidth T M)
        (initialField K phi A) (cellCoefficients K phi (cellWidth T M) r c)) ≤ contract.ε)
    {u : ℝ → Coeff} (pu : Mild.PathIn ρ (rationalLengths lengths positive) (T : ℝ) u)
    (su : ∀ t ∈ Icc 0 (T : ℝ), Solenoidal (rationalLengths lengths positive) (u t))
    (eu : ∀ t ∈ Icc 0 (T : ℝ), u t = Local.mild nu (rationalLengths lengths positive)
      (initialField K phi A) (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) u t)
    (finite_u : (∫⁻ t in Ioc a (a + contract.h),
      Dissipation.dissipation ρ (rationalLengths lengths positive) (u t)) ≠ ∞)
    (initial_error : normRho ρ (rationalLengths lengths positive)
      (u a - reference K phi T r a) ≤ contract.r₀) :
    (∀ t ∈ Icc a (a + contract.h), normRho ρ (rationalLengths lengths positive)
        (u t - reference K phi T r t) ≤ contract.b) ∧
      normRho ρ (rationalLengths lengths positive)
        (u (a + contract.h) - reference K phi T r (a + contract.h)) ≤ contract.r₁ := by
  let L := rationalLengths lengths positive
  have substep : Icc a (a + contract.h) ⊆
      Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M) :=
    Icc_subset_Icc lower upper
  have span := substep.trans (cell_subset_horizon horizon cells c)
  have duration : (0 : ℝ) ≤ contract.h := by exact_mod_cast contract.step_nonneg
  have a0 : 0 ≤ a := (span ⟨le_rfl, le_add_of_nonneg_right duration⟩).1
  have bT : a + contract.h ≤ (T : ℝ) := (span ⟨le_add_of_nonneg_right duration, le_rfl⟩).2
  exact Error.error_barrier
    (u0 := initialField K phi A) (g := Residual.forcing nu L (initialField K phi A))
    (u := u) (v := reference K phi T r)
    (d := Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r))
    (ρ := ρ) (T := (T : ℝ)) (t₀ := a) (L := L)
    contract radius a0 bT pu (reference_pathIn K phi T r ρ L) su
    (fun t ht => reference_solenoidal phi lengths positive horizon cells r nodal ht)
    (fun _ => continuousOn_const) eu
    (fun l => (reference_residual_continuousOn_cell K phi A nu L horizon cells r c l).mono substep)
    (fun t _ => FinitePath.inX (reference_residual_onCarrier order K phi A nu L T r t) ρ L)
    (fun l s _ t _ _ => reference_duhamel K phi A nu L T r s t l)
    (fun t ht => ((reference_cell_bounds K phi ρ L horizon cells r c (substep ht)).1).trans velocity)
    (fun t _ => FinitePath.inH (packet_onCarrier K N _) ρ L)
    (fun t ht => ((reference_cell_bounds K phi ρ L horizon cells r c (substep ht)).2.1).trans damping)
    (fun t ht => (reference_residual_majorant order K phi A nu ρ L horizon cells r c (substep ht)).trans residual)
    finite_u (reference_dissipation_bound K phi ρ L horizon cells r c substep).2 initial_error

/-- A unit-factor chain gets its reference Dini input from original finite rows. -/
theorem reference_dini_of_chain {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r) (nu ρ G : ℝ)
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (chain : Continuation.Chain nu m)
    (start : chain.time 0 = 0) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤
      ((cell i).val + 1 : ℕ) * cellWidth T M)
    (source : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖Residual.diagonal nu (rationalLengths lengths positive) (initialField K phi A) l‖) ≤ G)
    (velocity : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V)
    (damping : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D)
    (residual : ∀ i < m,
      Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
        ρ (rationalLengths lengths positive) 0
        (Residual.residualCoefficients nu (rationalLengths lengths positive) (cellWidth T M)
          (initialField K phi A) (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε)
    {T' B : ℝ} {u : ℝ → Coeff} (time_order : T' ≤ (T : ℝ))
    (sol : Gluing.Solves nu ρ (rationalLengths lengths positive) B (initialField K phi A)
      (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) T' u) :
    ContinuousOn (fun x => normRho ρ (rationalLengths lengths positive)
        (u x - reference K phi T r x)) (Icc 0 T') ∧
      ∀ i < m, ∀ x ∈ Ico (chain.time i) (chain.time i + (chain.step i).h), x < T' → ∀ q,
        Continuation.polynomial nu (chain.step i).D (chain.step i).V (chain.step i).ε
          (normRho ρ (rationalLengths lengths positive) (u x - reference K phi T r x)) < q →
            ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ (rationalLengths lengths positive)
              (u y - reference K phi T r y)) x z < q := by
  let L := rationalLengths lengths positive
  have placement (i : ℕ) (inside : i < m) :
      Icc (chain.time i) (chain.time i + (chain.step i).h) ⊆
        Icc ((cell i : ℕ) * cellWidth T M) (((cell i).val + 1 : ℕ) * cellWidth T M) :=
    Icc_subset_Icc (lower i inside) (upper i inside)
  have forcing := original_forcingPath order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ G source
  exact Error.dini_of_reference
    (u0 := initialField K phi A) (g := Residual.forcing nu L (initialField K phi A))
    (u := u) (v := reference K phi T r)
    (d := fun _ => Residual.actual nu L (initialField K phi A)
      (reference K phi T r) (referenceRate K phi T r))
    chain viscous radius start forcing (reference_pathIn K phi T r ρ L)
    (fun t ht => reference_solenoidal phi lengths positive horizon cells r nodal ht)
    (fun i hi l => (reference_residual_continuousOn_cell K phi A nu L horizon cells r (cell i) l).mono (placement i hi))
    (fun _ _ t _ => FinitePath.inX (reference_residual_onCarrier order K phi A nu L T r t) ρ L)
    (fun _ _ l s _ t _ _ => reference_duhamel K phi A nu L T r s t l)
    (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
      (placement i hi ht)).1).trans (velocity i hi))
    (fun _ _ t _ => FinitePath.inH (packet_onCarrier K N _) ρ L)
    (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
      (placement i hi ht)).2.1).trans (damping i hi))
    (fun i hi t ht => (reference_residual_majorant order K phi A nu ρ L horizon cells r (cell i)
      (placement i hi ht)).trans (residual i hi))
    (fun i hi => (reference_dissipation_bound K phi ρ L horizon cells r (cell i) (placement i hi)).2)
    time_order sol

/-- Finite row and scalar admissions give a unique solution and the chain's terminal error bound. -/
theorem exists_through_original_rows {K : IntMatrix} {N M m : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (lengths : Fin 3 → ℚ) (positive : ∀ i, 0 < lengths i) {T : ℚ}
    (horizon : 0 < T) (cells : 0 < M) (r : Rows N M)
    (nodal : NodalSolenoidal K lengths r) (initial : InitialNodes A r)
    (nu ρ δ B G K0 Jd : ℝ) (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ)
    (chain : Continuation.Chain nu m)
    (start : chain.time 0 = 0) (finish : chain.time m = (T : ℝ)) (cell : ℕ → Fin M)
    (lower : ∀ i < m, (cell i : ℕ) * cellWidth T M ≤ chain.time i)
    (upper : ∀ i < m, chain.time i + (chain.step i).h ≤
      ((cell i).val + 1 : ℕ) * cellWidth T M)
    (initial_bound : (∑ l ∈ carrier K N,
      weight ρ (rationalLengths lengths positive) l * ‖initialField K phi A l‖) ≤ K0)
    (source : (∑ l ∈ carrier K N, weight ρ (rationalLengths lengths positive) l *
      ‖Residual.diagonal nu (rationalLengths lengths positive) (initialField K phi A) l‖) ≤ G)
    (velocity : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 0
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).V)
    (damping : ∀ i < m, Residual.majorant (carrier K N) ρ (rationalLengths lengths positive) 1
      (cellCoefficients K phi (cellWidth T M) r (cell i)) ≤ (chain.step i).D)
    (residual : ∀ i < m,
      Residual.majorant (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N))
        ρ (rationalLengths lengths positive) 0
        (Residual.residualCoefficients nu (rationalLengths lengths positive) (cellWidth T M)
          (initialField K phi A) (cellCoefficients K phi (cellWidth T M) r (cell i))) ≤ (chain.step i).ε)
    (ceiling : ∀ i < m, (chain.step i).V + (chain.step i).b ≤ K0)
    (kernel : Mild.J nu δ ≤ Jd) (selfMap : K0 + δ * G + Jd * B ^ 2 ≤ B)
    (contraction : 2 * B * Jd < 1) :
    ∃ u, Gluing.Solves nu ρ (rationalLengths lengths positive) B (initialField K phi A)
        (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) (T : ℝ) u ∧
      normRho ρ (rationalLengths lengths positive) (u (T : ℝ) - reference K phi T r (T : ℝ)) ≤
        (chain.step m).r ∧
      ∀ w, Mild.PathIn ρ (rationalLengths lengths positive) (T : ℝ) w →
        (∀ t ∈ Icc 0 (T : ℝ), Solenoidal (rationalLengths lengths positive) (w t)) →
        (∀ t ∈ Icc 0 (T : ℝ), w t = Local.mild nu (rationalLengths lengths positive)
          (initialField K phi A)
          (Residual.forcing nu (rationalLengths lengths positive) (initialField K phi A)) w t) →
            ∀ t ∈ Icc 0 (T : ℝ), w t = u t := by
  let L := rationalLengths lengths positive
  have properties := initialField_properties order determinant phi A lengths positive
    horizon cells r nodal initial
  have forcing := original_forcingPath order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ G source
  have initialNorm : normRho ρ L (initialField K phi A) ≤ K0 := by
    rw [FinitePath.normRho_eq_sum (initialField_onCarrier order K phi A)]
    exact initial_bound
  have positiveT : (0 : ℝ) < T := by exact_mod_cast horizon
  have steps : 0 < m := by
    by_contra absent
    have zero : m = 0 := by omega
    subst m
    rw [start] at finish
    linarith
  have initialError : normRho ρ L (initialField K phi A - reference K phi T r 0) ≤
      (chain.step 0).r := by
    rw [reference_initial order K phi A horizon cells r initial]
    simpa [normRho] using (chain.admitted 0 steps).2.2.2.2
  obtain ⟨u, sol, unique⟩ := RestartMesh.exists_through_of_restart_bound viscous radius length positiveT
    (FinitePath.inX (initialField_onCarrier order K phi A) ρ L)
    properties.1 properties.2.1 properties.2.2 initialNorm forcing kernel selfMap contraction (by
      intro a positive_a below u sol
      obtain ⟨continuous, slopeBound⟩ := reference_dini_of_chain order determinant phi A lengths positive
        horizon cells r nodal initial nu ρ G viscous radius chain start cell lower upper
        source velocity damping residual below.le sol
      have at_zero : u 0 = initialField K phi A :=
        ((sol.2 0 ⟨le_rfl, positive_a.le⟩).2.2.2.2).trans (Gluing.mild_zero _ _ _ _ _)
      refine Gluing.restart_from_chain chain
        (R := fun t => normRho ρ L (u t - reference K phi T r t)) viscous (fun _ => rfl)
        (by simpa only [start] using positive_a) (by simpa only [finish] using below.le)
        (by simpa only [start] using continuous) slopeBound
        (by simpa only [start, at_zero] using initialError) (sol.1.inX ⟨positive_a.le, le_rfl⟩)
        (fun _ _ t _ => FinitePath.inX (packet_onCarrier K N _) ρ L)
        (fun i hi t ht => ((reference_cell_bounds K phi ρ L horizon cells r (cell i)
          (Icc_subset_Icc (lower i hi) (upper i hi) ht)).1).trans (velocity i hi)) ceiling)
  refine ⟨u, sol, ?_, unique⟩
  obtain ⟨continuous, slopeBound⟩ := reference_dini_of_chain order determinant phi A lengths positive
    horizon cells r nodal initial nu ρ G viscous radius chain start cell lower upper
    source velocity damping residual le_rfl sol
  have at_zero : u 0 = initialField K phi A :=
    ((sol.2 0 ⟨le_rfl, positiveT.le⟩).2.2.2.2).trans (Gluing.mild_zero _ _ _ _ _)
  rw [← finish]
  refine chain.terminal (R := fun t => normRho ρ L (u t - reference K phi T r t)) viscous ?_ ?_ ?_
  · simpa only [start, finish] using continuous
  · intro i hi x inside q below
    have next : chain.time (i + 1) = chain.time i + (chain.step i).h := chain.consecutive i hi
    have endpoint : chain.time i + (chain.step i).h ≤ (T : ℝ) := by
      rw [← next, ← finish]
      exact chain.time_mono (Nat.succ_le_of_lt hi) le_rfl
    exact slopeBound i hi x inside (inside.2.trans_le endpoint) q below
  · simpa only [start, at_zero] using initialError

theorem indexNorm_neg (m : Mode) : indexNorm (-m) = indexNorm m := by
  simp [indexNorm]

theorem indexNorm_add_le (m n : Mode) : indexNorm (m + n) ≤ indexNorm m + indexNorm n := by
  have a := abs_add_le (m 0) (n 0)
  have b := abs_add_le (m 1) (n 1)
  have c := abs_add_le (m 2) (n 2)
  simp only [indexNorm, Pi.add_apply]
  omega

theorem positive_or_neg {m : Mode} (nonzero : m ≠ 0) : Positive m ∨ Positive (-m) := by
  have some : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
    by_contra none
    apply nonzero
    funext i
    fin_cases i <;> simp_all
  simp only [Positive, Pi.neg_apply]
  omega

theorem carrier_raw {K : IntMatrix} {N : ℕ} {l : Mode} (inside : l ∈ carrier K N) :
    ∃ m : Mode, frequency K m = l ∧ indexNorm m ≤ (N : ℤ) := by
  rcases Finset.mem_union.mp inside with positive | negative
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp positive
    exact ⟨m.val, equal, (mem_rawModes.mp m.property).2⟩
  · obtain ⟨m, _, equal⟩ := Finset.mem_image.mp negative
    exact ⟨-m.val, (frequency_neg K m.val).trans equal,
      by simpa only [indexNorm_neg] using (mem_rawModes.mp m.property).2⟩

/-- A nonzero physical output chooses a positive representative of its raw index. -/
theorem frequency_mem_carrier_of_bound (K : IntMatrix) {N : ℕ} (m : Mode)
    (nonzero : frequency K m ≠ 0) (bound : indexNorm m ≤ (N : ℤ)) :
    frequency K m ∈ carrier K N := by
  classical
  have raw_nonzero : m ≠ 0 := by
    intro zero
    apply nonzero
    subst m
    simp [frequency]
  rcases positive_or_neg raw_nonzero with positive | negative
  · let n : Index N := ⟨m, mem_rawModes.mpr ⟨positive, bound⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩)
  · let n : Index N := ⟨-m, mem_rawModes.mpr
      ⟨negative, by simpa only [indexNorm_neg] using bound⟩⟩
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨n, Finset.mem_univ n, ?_⟩
    change -frequency K (-m) = frequency K m
    rw [frequency_neg, neg_neg]

theorem residual_carrier_raw {K : IntMatrix} {N : ℕ} {l : Mode}
    (inside : l ∈ carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)) :
    ∃ m : Mode, frequency K m = l ∧ indexNorm m ≤ ((2 * N : ℕ) : ℤ) := by
  rcases Finset.mem_union.mp inside with linear | quadratic
  · obtain ⟨m, equal, bound⟩ := carrier_raw linear
    exact ⟨m, equal, bound.trans (by exact_mod_cast (by omega : N ≤ 2 * N))⟩
  · obtain ⟨pair, members, equal⟩ := Finset.mem_image.mp quadratic
    obtain ⟨p, hp, np⟩ := carrier_raw (Finset.mem_product.mp members).1
    obtain ⟨q, hq, nq⟩ := carrier_raw (Finset.mem_product.mp members).2
    refine ⟨p + q, ?_, ?_⟩
    · rw [frequency_add, hp, hq]
      exact equal
    · calc
        indexNorm (p + q) ≤ indexNorm p + indexNorm q := indexNorm_add_le p q
        _ ≤ (N : ℤ) + (N : ℤ) := add_le_add np nq
        _ = ((2 * N : ℕ) : ℤ) := by push_cast; ring

/-- Native admission separately caps `2*N` at 16; this analytic inclusion has no cap. -/
theorem residual_carrier_subset (K : IntMatrix) (N : ℕ) :
    (carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)).erase 0 ⊆ carrier K (2 * N) := by
  classical
  intro l inside
  obtain ⟨nonzero, member⟩ := Finset.mem_erase.mp inside
  obtain ⟨m, equal, bound⟩ := residual_carrier_raw member
  have frequency_nonzero : frequency K m ≠ 0 := fun zero => nonzero (equal.symm.trans zero)
  simpa only [equal] using frequency_mem_carrier_of_bound K m frequency_nonzero bound

theorem onCarrier_erase_zero {S : Finset Mode} {z : Coeff}
    (finite : OnCarrier S z) (mean : MeanZero z) : OnCarrier (S.erase 0) z := by
  classical
  intro l outside
  by_cases zero : l = 0
  · rw [zero]
    exact mean
  · exact finite l (fun member => outside (Finset.mem_erase.mpr ⟨zero, member⟩))

theorem reference_residual_meanZero {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths)
    (T : ℚ) (r : Rows N M) (t : ℝ) :
    MeanZero (Residual.actual nu L (initialField K phi A)
      (reference K phi T r) (referenceRate K phi T r) t) := by
  have rate : referenceRate K phi T r t 0 = 0 := packet_meanZero determinant _
  have diagonal : Residual.diagonal nu L (reference K phi T r t - initialField K phi A) 0 = 0 := by
    simp [Residual.diagonal, kappa_zero]
  have convection : Bilinear.B L (reference K phi T r t) (reference K phi T r t) 0 = 0 :=
    Bilinear.B_meanZero L _ _
  change referenceRate K phi T r t 0 +
    Residual.diagonal nu L (reference K phi T r t - initialField K phi A) 0 +
      Bilinear.B L (reference K phi T r t) (reference K phi T r t) 0 = 0
  simp only [rate, diagonal, convection, add_zero]

theorem cell_residual_coefficients_meanZero {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths)
    (h : ℝ) (r : Rows N M) (c : Fin M) (j : Fin 7) :
    MeanZero (Residual.residualCoefficients nu L h (initialField K phi A)
      (cellCoefficients K phi h r c) j) := by
  have coefficients : ∀ k, cellCoefficients K phi h r c k 0 = 0 := fun _ =>
    packet_meanZero determinant _
  have convection : ∀ p q : Fin 4,
      Bilinear.B L (cellCoefficients K phi h r c p) (cellCoefficients K phi h r c q) 0 = 0 :=
    fun _ _ => Bilinear.B_meanZero L _ _
  fin_cases j <;>
    simp [MeanZero, Residual.residualCoefficients, Residual.linearCoefficients,
      Residual.convectionCoefficients, Residual.diagonal, coefficients, convection,
      kappa_zero]

theorem reference_residual_catalogue {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M) (t : ℝ) :
    OnCarrier (carrier K (2 * N)) (Residual.actual nu L (initialField K phi A)
      (reference K phi T r) (referenceRate K phi T r) t) :=
  (onCarrier_erase_zero (reference_residual_onCarrier order K phi A nu L T r t)
    (reference_residual_meanZero determinant phi A nu L T r t)).mono (residual_carrier_subset K N)

theorem cell_residual_coefficients_catalogue {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (nu : ℝ) (L : Lengths) (h : ℝ) (r : Rows N M) (c : Fin M) (j : Fin 7) :
    OnCarrier (carrier K (2 * N)) (Residual.residualCoefficients nu L h (initialField K phi A)
      (cellCoefficients K phi h r c) j) :=
  (onCarrier_erase_zero
    (Residual.residual_coefficients_onCarrier (initialField_onCarrier order K phi A)
      (cellCoefficients_onCarrier K phi h r c) nu L h j)
    (cell_residual_coefficients_meanZero determinant phi A nu L h r c j)).mono
      (residual_carrier_subset K N)

/-- Unit-factor replay chains retain their original steps and terminal data. -/
def unitFactorChain {nu : ℝ} {m : ℕ} (chain : Continuation.ChainC nu m)
    (unit : ∀ i < m, chain.C i = 1) : Continuation.Chain nu m where
  step := chain.step
  admitted := chain.admitted
  consecutive := chain.consecutive
  barrier i hi := by
    have bound := chain.barrier i hi
    rw [Continuation.Substep.boundC, unit i hi, Continuation.rateC_one] at bound
    exact bound
  handoff i hi := by
    have bound := chain.handoff i hi
    rw [Continuation.Substep.boundC, unit i hi, Continuation.rateC_one] at bound
    exact bound

theorem unitFactorChain_step {nu : ℝ} {m : ℕ} (chain : Continuation.ChainC nu m)
    (unit : ∀ i < m, chain.C i = 1) : (unitFactorChain chain unit).step = chain.step := rfl

theorem unitFactorChain_time {nu : ℝ} {m : ℕ} (chain : Continuation.ChainC nu m)
    (unit : ∀ i < m, chain.C i = 1) (i : ℕ) :
    (unitFactorChain chain unit).time i = chain.time i := rfl

example {nu : ℝ} {m : ℕ} (chain : Continuation.ChainC nu m)
    (unit : ∀ i < m, chain.C i = 1) :
    ((unitFactorChain chain unit).step m).r = (chain.step m).r := rfl

namespace TwoModeRegression

open Residual.TwoMode

private def amplitude (m : Mode) : Fin 3 → ℚ :=
  if m = p then ![0, 1 / 400, 1 / 400] else if m = q then ![1 / 400, 0, 0] else 0

/-- These node values and physical slopes give the cell polynomial `8*s^3`
times each amplitude. At physical time `3/4`, the normalized coordinate is `1/2`. -/
private def rows : Rows 1 1 := fun m i =>
  { nodes := ![-8 * amplitude m.val i, 8 * amplitude m.val i]
    slopes := fun _ => 48 * amplitude m.val i }

private def velocities (j i : Fin 3) : ℚ := -16 * amplitude (unit j) i

private theorem sample_in_cell :
    (3 / 4 : ℝ) ∈ Icc (((0 : Fin 1) : ℕ) * cellWidth 1 1)
      (((0 : Fin 1).val + 1 : ℕ) * cellWidth 1 1) := by norm_num [cellWidth]

private theorem sample_coordinate :
    Residual.cellCoordinate (((0 : Fin 1) : ℕ) * cellWidth 1 1)
      (cellWidth 1 1) (3 / 4) = 1 / 2 := by norm_num [Residual.cellCoordinate, cellWidth]

private theorem row_value (m : Index 1) (i : Fin 3) :
    (rows m i).value (cellWidth 1 1) (3 / 4) = (amplitude m.val i : ℝ) := by
  have width : cellWidth 1 1 = 1 := by norm_num [cellWidth]
  have time : (3 / 4 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * 1) ((0 + 1 : ℕ) * (1 : ℝ)) := by norm_num
  rw [width, ((rows m i).on_cell zero_lt_one Nat.zero_lt_one time).1,
    Hermite.Row.cell, Hermite.physical_eval]
  norm_num [Hermite.Row.nodeAt, Hermite.Row.slopeAt, rows, Hermite.«local», Hermite.Cubic.eval]
  ring

private theorem reference_at (m : Index 1) :
    reference (1 : IntMatrix) originalTurns 1 rows (3 / 4) m.val =
      (-Complex.I * Residual.phase (fun i => (originalTurns i : ℝ)) m.val) •
        Residual.complexVector (fun i => (amplitude m.val i : ℝ)) := by
  have at_m := reference_positive (K := (1 : IntMatrix)) (by simp) originalTurns 1 rows (3 / 4) m
  simp only [frequency, Matrix.one_mulVec] at at_m
  rw [at_m]
  ext i
  simp [sineAmplitude, Residual.complexVector, row_value, PiLp.smul_apply, smul_eq_mul]

private theorem reference_on_pair :
    OnCarrier Residual.TwoMode.carrier (reference (1 : IntMatrix) originalTurns 1 rows (3 / 4)) := by
  classical
  intro l outside
  simp only [Residual.TwoMode.carrier, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
  ext i
  change (∑ m : Index 1, pairScalar (1 : IntMatrix) m.val
    (rowAmplitude originalTurns (cellWidth 1 1) rows (3 / 4) m) l i) = 0
  apply Finset.sum_eq_zero
  intro m _
  simp only [pairScalar, frequency, Matrix.one_mulVec]
  by_cases hp : m.val = p
  · simp [hp, outside.1, outside.2.2.1]
  by_cases hq : m.val = q
  · simp [hq, outside.2.1, outside.2.2.2]
  · simp [rowAmplitude, sineAmplitude, row_value, amplitude, hp, hq]

/-- At an interior point of the original cell, the signed order-one reference
produces a nonzero transverse residual at the omitted mode `e1+e2`. -/
theorem assembled_residual :
    let v := reference (1 : IntMatrix) originalTurns 1 rows
    let vt := referenceRate (1 : IntMatrix) originalTurns 1 rows
    let U := initialField (1 : IntMatrix) originalTurns velocities
    let c := cellCoefficients (1 : IntMatrix) originalTurns (cellWidth 1 1) rows 0
    let d := Residual.residualCoefficients 1 unitLengths (cellWidth 1 1) U c
    let z := (-Complex.I * Complex.exp (((2 * Real.pi * (23 / 63) : ℝ) : ℂ) * Complex.I)) *
      ((Real.pi / 80000 : ℝ) : ℂ)
    output ∉ Supplier.carrier (1 : IntMatrix) 1 ∧
      Residual.actual 1 unitLengths U v vt (3 / 4) output = WithLp.toLp 2 ![0, 0, z] ∧
      Residual.polynomial d (1 / 2) output = WithLp.toLp 2 ![0, 0, z] ∧ z ≠ 0 := by
  dsimp only
  have bp : (fun i => (amplitude p i : ℝ)) = ![0, 1 / 400, 1 / 400] := by
    funext i
    fin_cases i <;> norm_num [amplitude]
  have bq : (fun i => (amplitude q i : ℝ)) = ![1 / 400, 0, 0] := by
    have different : q ≠ p := by decide
    funext i
    fin_cases i <;> norm_num [amplitude, different]
  have at_p := reference_at ⟨p, mem_rawModes.mpr (by decide)⟩
  have at_q := reference_at ⟨q, mem_rawModes.mpr (by decide)⟩
  change _ = _ • Residual.complexVector (fun i => (amplitude p i : ℝ)) at at_p
  change _ = _ • Residual.complexVector (fun i => (amplitude q i : ℝ)) at at_q
  rw [bp] at at_p
  rw [bq] at at_q
  obtain ⟨_, _, projected, nonzero, _, _⟩ :=
    original_turn_regression reference_on_pair at_p at_q
  have omitted : output ∉ Supplier.carrier (1 : IntMatrix) 1 := by
    intro inside
    obtain ⟨m, equal, bound⟩ := carrier_raw inside
    have raw : m = output := by simpa [frequency] using equal
    subst m
    exact (by decide : ¬ indexNorm output ≤ 1) bound
  have value := packet_onCarrier (1 : IntMatrix) 1
    (rowAmplitude originalTurns (cellWidth 1 1) rows (3 / 4)) output omitted
  have rate := packet_onCarrier (1 : IntMatrix) 1
    (rowRate originalTurns (cellWidth 1 1) rows (3 / 4)) output omitted
  have initial := initialField_onCarrier le_rfl (1 : IntMatrix) originalTurns velocities output omitted
  have actual : Residual.actual 1 unitLengths (initialField (1 : IntMatrix) originalTurns velocities)
      (reference (1 : IntMatrix) originalTurns 1 rows)
      (referenceRate (1 : IntMatrix) originalTurns 1 rows) (3 / 4) output =
    Bilinear.B unitLengths (reference (1 : IntMatrix) originalTurns 1 rows (3 / 4))
      (reference (1 : IntMatrix) originalTurns 1 rows (3 / 4)) output := by
    simp only [Residual.actual, Residual.diagonal, Pi.add_apply, Pi.sub_apply, reference,
      referenceRate, value, rate, initial, sub_zero, smul_zero, zero_add]
  have assembled := congrFun (reference_residual_on_cell (1 : IntMatrix) originalTurns velocities
    1 unitLengths (T := 1) zero_lt_one Nat.zero_lt_one rows 0 sample_in_cell) output
  rw [sample_coordinate] at assembled
  exact ⟨omitted, actual.trans projected, assembled.symm.trans (actual.trans projected), nonzero⟩

/-- At the retained mode `e1`, the physical derivative contributes `12` and
viscosity contributes `36*pi^2` times the original phased row amplitude. -/
theorem assembled_retained_residual :
    let v := reference (1 : IntMatrix) originalTurns 1 rows
    let vt := referenceRate (1 : IntMatrix) originalTurns 1 rows
    let U := initialField (1 : IntMatrix) originalTurns velocities
    let c := cellCoefficients (1 : IntMatrix) originalTurns (cellWidth 1 1) rows 0
    let d := Residual.residualCoefficients 1 unitLengths (cellWidth 1 1) U c
    let z := (-Complex.I * Complex.exp (((2 * Real.pi * (1 / 7) : ℝ) : ℂ) * Complex.I)) *
      (((12 + 36 * Real.pi ^ 2) / 400 : ℝ) : ℂ)
    Residual.actual 1 unitLengths U v vt (3 / 4) p 1 = z ∧
      Residual.polynomial d (1 / 2) p 1 = z := by
  dsimp only
  let m : Index 1 := ⟨p, mem_rawModes.mpr (by decide)⟩
  have axis : p = unit 0 := by decide
  have phase_p : Residual.phase (fun i => (originalTurns i : ℝ)) p =
      Complex.exp (((2 * Real.pi * (1 / 7) : ℝ) : ℂ) * Complex.I) := by
    rw [axis, phase_unit]
    norm_num [originalTurns]
  have word : amplitude p 1 = 1 / 400 := by simp [amplitude]
  have value := congrArg (fun w : Vector => w 1) (reference_at m)
  change reference (1 : IntMatrix) originalTurns 1 rows (3 / 4) p 1 =
    -Complex.I * Residual.phase (fun i => (originalTurns i : ℝ)) p * (((amplitude p 1 : ℚ) : ℝ) : ℂ) at value
  rw [phase_p, word, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at value
  have rate_row : (rows m 1).derivative (cellWidth 1 1) (3 / 4) = 12 / 400 := by
    rw [((rows m 1).on_cell (cellWidth_pos zero_lt_one Nat.zero_lt_one)
      Nat.zero_lt_one sample_in_cell).2, Hermite.Row.cell, Hermite.physical_rate]
    norm_num [m, cellWidth, Hermite.Row.nodeAt, Hermite.Row.slopeAt, rows, amplitude,
      Hermite.«local», Hermite.Cubic.rate]
  have rate_packet := packet_positive (K := (1 : IntMatrix)) (by simp)
    (rowRate originalTurns (cellWidth 1 1) rows (3 / 4)) m
  have rate := congrArg (fun w : Vector => w 1) rate_packet
  simp only [frequency, Matrix.one_mulVec, rowRate, sineAmplitude, rate_row] at rate
  change referenceRate (1 : IntMatrix) originalTurns 1 rows (3 / 4) p 1 =
    -Complex.I * Residual.phase (fun i => (originalTurns i : ℝ)) p * ((12 / 400 : ℝ) : ℂ) at rate
  rw [phase_p] at rate
  have distinct (j : Fin 3) : p ≠ -unit j := by fin_cases j <;> decide
  have initial : initialField (1 : IntMatrix) originalTurns velocities p 1 =
      -Complex.I * Complex.exp (((2 * Real.pi * (1 / 7) : ℝ) : ℂ) * Complex.I) *
        ((-8 / 400 : ℝ) : ℂ) := by
    rw [initialField_apply, Finset.sum_eq_single (0 : Fin 3)]
    · have word0 : velocities 0 1 / 2 = -8 / 400 := by norm_num [velocities, ← axis, word]
      rw [pairScalar, frequency, Matrix.one_mulVec, if_pos axis, if_neg (distinct 0), add_zero,
        sineAmplitude, ← axis, phase_p, word0]
      norm_cast
    · intro j _ hj
      have other : p ≠ unit j := fun equal => hj (unit_injective (equal.symm.trans axis))
      simp only [pairScalar, frequency, Matrix.one_mulVec, if_neg other, if_neg (distinct j), add_zero]
    · simp
  have wave : ‖kappa unitLengths p‖ ^ 2 = 4 * Real.pi ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [unitLengths, kappa_apply, Fin.sum_univ_three, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      show p 0 = 1 by decide, show p 1 = 0 by decide, show p 2 = 0 by decide]
    ring
  have convection : Bilinear.B unitLengths
      (reference (1 : IntMatrix) originalTurns 1 rows (3 / 4))
      (reference (1 : IntMatrix) originalTurns 1 rows (3 / 4)) p = 0 := by
    rw [Bilinear.B, Residual.convolve_eq_sum reference_on_pair]
    have no_pair (k : Mode) (member : k ∈ Residual.TwoMode.carrier) :
        p - k ∉ Residual.TwoMode.carrier := by
      simp only [Residual.TwoMode.carrier, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    rw [Finset.sum_eq_zero fun k hk => by
      simp [Bilinear.term, reference_on_pair (p - k) (no_pair k hk), Bilinear.dot]]
    simp [Bilinear.leray]
  have assembled := congrArg (fun w : Vector => w 1)
    (congrFun (reference_residual_on_cell (1 : IntMatrix) originalTurns velocities
      1 unitLengths (T := 1) zero_lt_one Nat.zero_lt_one rows 0 sample_in_cell) p)
  rw [sample_coordinate] at assembled
  rw [← assembled, and_self]
  simp only [Residual.actual, Residual.diagonal, Pi.add_apply, Pi.sub_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul, wave, value, rate, initial,
    convection, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  push_cast
  ring

end TwoModeRegression

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.TwoModeRegression.assembled_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.TwoModeRegression.assembled_residual

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.TwoModeRegression.assembled_retained_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.TwoModeRegression.assembled_retained_residual

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.unitFactorChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.unitFactorChain

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.exists_through_original_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.exists_through_original_rows

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.reference_error_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.reference_error_barrier

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.reference_residual_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.reference_residual_majorant

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.reference_residual_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.reference_residual_catalogue

/-- info: 'Navier.Stokes3Analytic.Reference.Supplier.cell_residual_coefficients_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Supplier.cell_residual_coefficients_catalogue

end Navier.Stokes3Analytic.Reference.Supplier
