import Navier.Stokes3Analytic.Reference.Supplier

/-! The original Fourier phases multiply residual and pressure coefficients by a unit scalar. -/

namespace Navier.Stokes3Analytic.Reference.PhaseTransfer

open Bilinear Supplier

/-- The additive character of the raw indices, evaluated at the physical modes `K m`. -/
def HasPhase (K : IntMatrix) (phi : Fin 3 → ℝ) (plain phased : Coeff) : Prop :=
  ∀ m, phased (frequency K m) = Residual.phase phi m • plain (frequency K m)

namespace HasPhase

variable {K : IntMatrix} {phi : Fin 3 → ℝ} {a a' b b' : Coeff}

theorem zero : HasPhase K phi 0 0 := by intro m; simp

theorem add (ha : HasPhase K phi a a') (hb : HasPhase K phi b b') :
    HasPhase K phi (a + b) (a' + b') := by
  intro m
  simp only [Pi.add_apply, ha m, hb m, smul_add]

theorem sub (ha : HasPhase K phi a a') (hb : HasPhase K phi b b') :
    HasPhase K phi (a - b) (a' - b') := by
  intro m
  simp only [Pi.sub_apply, ha m, hb m, smul_sub]

theorem smul (ha : HasPhase K phi a a') (s : ℝ) : HasPhase K phi (s • a) (s • a') := by
  intro m
  simp only [Pi.smul_apply, ha m]
  exact smul_comm s (Residual.phase phi m) (a (frequency K m))

theorem diagonal (ha : HasPhase K phi a a') (nu : ℝ) (L : Lengths) :
    HasPhase K phi (Residual.diagonal nu L a) (Residual.diagonal nu L a') := by
  intro m
  simp only [Residual.diagonal, ha m, smul_smul, mul_comm]

/-- Both input phases multiply to the output phase. Off-lattice second inputs are zero,
so the equality applies term by term to the full convolution. -/
theorem convection (ha : HasPhase K phi a a') (hb : HasPhase K phi b b')
    (base : Lattice.Supported (Lattice.latticeOf K) b)
    (phased : Lattice.Supported (Lattice.latticeOf K) b') (L : Lengths) :
    HasPhase K phi (B L a b) (B L a' b') := by
  intro m
  have terms (l : Mode) : term L a' b' (frequency K m) l =
      Residual.phase phi m • term L a b (frequency K m) l := by
    by_cases inside : l ∈ Lattice.latticeOf K
    · obtain ⟨q, rfl⟩ := Lattice.mem_latticeOf.mp inside
      change term L a' b' (frequency K m) (frequency K q) =
        Residual.phase phi m • term L a b (frequency K m) (frequency K q)
      have shift : frequency K m - frequency K q = frequency K (m - q) := by
        simp only [sub_eq_add_neg, frequency_add, frequency_neg]
      have phase := Residual.phase_add phi (m - q) q
      rw [sub_add_cancel] at phase
      simp only [term, shift, ha (m - q), hb q, Residual.dot_complex_smul, smul_smul]
      rw [phase]
      congr 1
      ring
    · simp [term, base l inside, phased l inside]
  unfold B convolve
  simp only [terms, tsum_const_smul'', Residual.leray_complex_smul]

/-- The exact pressure sum carries the output character through its common real divisor.
The second input's lattice support suffices for both sums. -/
theorem pressure (ha : HasPhase K phi a a') (hb : HasPhase K phi b b')
    (base : Lattice.Supported (Lattice.latticeOf K) b)
    (phased : Lattice.Supported (Lattice.latticeOf K) b') (L : Lengths) (m : Mode) :
    Pressure.pressure L a' b' (frequency K m) =
      Residual.phase phi m * Pressure.pressure L a b (frequency K m) := by
  have terms (l : Mode) : Pressure.pair L a' b' (frequency K m) l =
      Residual.phase phi m * Pressure.pair L a b (frequency K m) l := by
    by_cases inside : l ∈ Lattice.latticeOf K
    · obtain ⟨q, rfl⟩ := Lattice.mem_latticeOf.mp inside
      change Pressure.pair L a' b' (frequency K m) (frequency K q) =
        Residual.phase phi m * Pressure.pair L a b (frequency K m) (frequency K q)
      have shift : frequency K m - frequency K q = frequency K (m - q) := by
        simp only [sub_eq_add_neg, frequency_add, frequency_neg]
      have phase := Residual.phase_add phi (m - q) q
      rw [sub_add_cancel] at phase
      simp only [Pressure.pair, shift, ha (m - q), hb q, Residual.dot_complex_smul, phase]
      ring
    · simp [Pressure.pair, base l inside, phased l inside, dot]
  simp only [Pressure.pressure, terms, tsum_mul_left, ← mul_neg, mul_div_assoc]

end HasPhase

private theorem sine_apply (phi : Fin 3 → ℚ) (m : Mode) (b : Fin 3 → ℝ) (i : Fin 3) :
    sineAmplitude phi m b i =
      Residual.phase (fun j => (phi j : ℝ)) m * sineAmplitude 0 m b i := by
  have one : Residual.phase (fun _ : Fin 3 => (0 : ℝ)) m = 1 := by
    simp [Residual.phase, Residual.phaseAngle]
  simp only [sineAmplitude, Pi.zero_apply, Rat.cast_zero, one, mul_one]
  ring

private theorem pair_apply {K : IntMatrix} (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ)
    (n m : Mode) (b : Fin 3 → ℝ) (i : Fin 3) :
    pairScalar K n (sineAmplitude phi n b) (frequency K m) i =
      Residual.phase (fun j => (phi j : ℝ)) m *
        pairScalar K n (sineAmplitude 0 n b) (frequency K m) i := by
  classical
  have injective := frequency_injective determinant
  have positive : frequency K m = frequency K n ↔ m = n := injective.eq_iff
  have negative : frequency K m = -frequency K n ↔ m = -n := by
    rw [← frequency_neg, injective.eq_iff]
  simp only [pairScalar, positive, negative, mul_add]
  congr 1
  · by_cases equal : m = n
    · subst m
      simpa only [if_true] using sine_apply phi n b i
    · simp [equal]
  · by_cases equal : m = -n
    · subst m
      simp only [if_true, Residual.phase_neg]
      simpa only [map_mul] using congrArg (starRingEnd ℂ) (sine_apply phi n b i)
    · simp [equal]

private theorem packet_hasPhase {K : IntMatrix} (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ)
    (N : ℕ) (b : Index N → Fin 3 → ℝ) :
    HasPhase K (fun j => (phi j : ℝ))
      (packet K N fun n => sineAmplitude 0 n.val (b n))
      (packet K N fun n => sineAmplitude phi n.val (b n)) := by
  intro m
  ext i
  change (∑ n : Index N, pairScalar K n.val (sineAmplitude phi n.val (b n)) (frequency K m) i) =
    Residual.phase (fun j => (phi j : ℝ)) m *
      ∑ n : Index N, pairScalar K n.val (sineAmplitude 0 n.val (b n)) (frequency K m) i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => pair_apply determinant phi n.val m (b n) i

/-- The original sine pairs carry the output character at each signed mode. -/
theorem initial_hasPhase {K : IntMatrix} (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) :
    HasPhase K (fun j => (phi j : ℝ)) (initialField K 0 A) (initialField K phi A) := by
  intro m
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, initialField_apply, initialField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pair_apply determinant phi (unit j) m _ i

/-- The exact linear and ordered convection terms carry one character per output. -/
theorem residual_hasPhase {K : IntMatrix} {phi : Fin 3 → ℝ} {U U' : Coeff}
    {c c' : Fin 4 → Coeff} (initial : HasPhase K phi U U')
    (cell : ∀ j, HasPhase K phi (c j) (c' j))
    (base : ∀ j, Lattice.Supported (Lattice.latticeOf K) (c j))
    (phased : ∀ j, Lattice.Supported (Lattice.latticeOf K) (c' j))
    (nu h : ℝ) (L : Lengths) (j : Fin 7) :
    HasPhase K phi (Residual.residualCoefficients nu L h U c j)
      (Residual.residualCoefficients nu L h U' c' j) := by
  have pair := fun p q : Fin 4 => (cell p).convection (cell q) (base q) (phased q) L
  unfold Residual.residualCoefficients
  apply HasPhase.add
  · fin_cases j
    · exact ((cell 1).smul _).add (((cell 0).sub initial).diagonal nu L)
    · exact ((cell 2).smul _).add ((cell 1).diagonal nu L)
    · exact ((cell 3).smul _).add ((cell 2).diagonal nu L)
    · exact (cell 3).diagonal nu L
    · exact HasPhase.zero
    · exact HasPhase.zero
    · exact HasPhase.zero
  · fin_cases j
    · exact pair 0 0
    · exact (pair 0 1).add (pair 1 0)
    · exact ((pair 0 2).add (pair 1 1)).add (pair 2 0)
    · exact (((pair 0 3).add (pair 1 2)).add (pair 2 1)).add (pair 3 0)
    · exact ((pair 1 3).add (pair 2 2)).add (pair 3 1)
    · exact (pair 2 3).add (pair 3 2)
    · exact pair 3 3

/-- Each coefficient from the original Hermite words has the output mode's common phase,
including at omitted output modes. -/
theorem cell_residual_hasPhase {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (h : ℝ)
    (r : Rows N M) (c : Fin M) (j : Fin 7) :
    HasPhase K (fun k => (phi k : ℝ))
      (Residual.residualCoefficients nu L h (initialField K 0 A) (cellCoefficients K 0 h r c) j)
      (Residual.residualCoefficients nu L h (initialField K phi A) (cellCoefficients K phi h r c) j) :=
  residual_hasPhase (initial_hasPhase determinant phi A)
    (fun k => packet_hasPhase determinant phi N fun m i => cellScalarCoefficients h (r m i) c k)
    (fun _ => packet_lattice K N _) (fun _ => packet_lattice K N _) nu h L j

/-- The exact coefficient norms used in the residual majorant are independent of the phases. -/
theorem cell_residual_norm_eq_zero_phases {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (h : ℝ)
    (r : Rows N M) (c : Fin M) (j : Fin 7) (m : Mode) :
    ‖Residual.residualCoefficients nu L h (initialField K phi A) (cellCoefficients K phi h r c)
        j (frequency K m)‖ =
      ‖Residual.residualCoefficients nu L h (initialField K 0 A) (cellCoefficients K 0 h r c)
        j (frequency K m)‖ := by
  rw [cell_residual_hasPhase determinant phi A nu L h r c j m, norm_smul, Residual.norm_phase, one_mul]

end Navier.Stokes3Analytic.Reference.PhaseTransfer

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.HasPhase.convection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.HasPhase.convection

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.HasPhase.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.HasPhase.pressure

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.initial_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.initial_hasPhase

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.residual_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.residual_hasPhase

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.cell_residual_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.cell_residual_hasPhase

/-- info: 'Navier.Stokes3Analytic.Reference.PhaseTransfer.cell_residual_norm_eq_zero_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhaseTransfer.cell_residual_norm_eq_zero_phases
