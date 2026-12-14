import Navier.ObservationCertificates.ResidualMemory
import Mathlib.LinearAlgebra.Prod

/-!
# Signed orbit certificates at the limiting variance budget

A finite generated cone traps the reached endpoint at block boundaries. The
sign checks on each residue cover the transitions between those boundaries.
The homogeneous coordinate carries the stationary endpoint threshold.
-/

open scoped BigOperators

namespace Navier.ObservationCertificates.ResidualOrbit

open ProjectedRate ResidualMemory StationaryKernel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {I : Type*} [Fintype I]

/-- Columns combined with the supplied real coefficients. -/
def combination (g : I → V) (a : I → ℝ) : V := ∑ i, a i • g i

/-- Finite entry, closure and signed output checks for a block orbit. The
coefficient function for image i is the i-th column of the block action. -/
structure BlockOrbitWitness (T : Module.End ℝ V) (output : V →ₗ[ℝ] ℝ)
    (seed : V) (entryTime period : ℕ) (I : Type*) [Fintype I] where
  generators : I → V
  entryCoefficients : I → ℝ
  blockCoefficients : I → I → ℝ
  entry_nonneg : ∀ i, 0 ≤ entryCoefficients i
  block_nonneg : ∀ i j, 0 ≤ blockCoefficients i j
  entry_eq : (T ^ entryTime) seed = combination generators entryCoefficients
  block_eq : ∀ i, (T ^ period) (generators i) = combination generators (blockCoefficients i)
  residue_safe : ∀ (j : Fin period) i, output ((T ^ (j : ℕ)) (generators i)) ≤ 0

/-- Propagate a linear combination using the supplied images of its columns. -/
theorem map_combination (T : Module.End ℝ V) (g : I → V)
    (a : I → ℝ) (H : I → I → ℝ) (image : ∀ i, T (g i) = combination g (H i)) :
    T (combination g a) = combination g (fun j => ∑ i, a i * H i j) := by
  simp only [combination, map_sum, map_smul, image, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- A block witness establishes the signed output at every horizon starting
at its entry. All residues appear in the hypothesis. -/
theorem BlockOrbitWitness.output_nonpos {T : Module.End ℝ V} {output : V →ₗ[ℝ] ℝ}
    {seed : V} {entryTime period : ℕ}
    (witness : BlockOrbitWitness T output seed entryTime period I)
    (period_pos : 0 < period) {n : ℕ} (after_entry : entryTime ≤ n) :
    output ((T ^ n) seed) ≤ 0 := by
  have at_blocks (k : ℕ) : ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧
      (T ^ (entryTime + k * period)) seed = combination witness.generators a := by
    induction k with
    | zero =>
      refine ⟨witness.entryCoefficients, witness.entry_nonneg, ?_⟩
      simpa only [Nat.zero_mul, Nat.add_zero] using witness.entry_eq
    | succ k ih =>
      obtain ⟨a, nonneg, at_block⟩ := ih
      refine ⟨fun j => ∑ i, a i * witness.blockCoefficients i j, fun j =>
        Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (witness.block_nonneg i j), ?_⟩
      rw [show entryTime + (k + 1) * period = period + (entryTime + k * period) by
        rw [Nat.succ_mul]
        omega, pow_add, Module.End.mul_apply, at_block]
      exact map_combination _ _ _ _ witness.block_eq
  let m := n - entryTime
  let j : Fin period := ⟨m % period, Nat.mod_lt _ period_pos⟩
  have index : n = (j : ℕ) + (entryTime + m / period * period) := by
    have split := Nat.mod_add_div m period
    rw [Nat.mul_comm period (m / period)] at split
    change n = m % period + (entryTime + m / period * period)
    dsimp [m] at *
    omega
  obtain ⟨a, nonneg, at_block⟩ := at_blocks (m / period)
  rw [index, pow_add, Module.End.mul_apply, at_block]
  simp only [combination, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (nonneg i) (witness.residue_safe j i)

/-- The linear action used to transport a signed affine endpoint. -/
def augment (T : Module.End ℝ V) : Module.End ℝ (V × ℝ) := T.prodMap LinearMap.id

theorem augment_pow_apply (T : Module.End ℝ V) (n : ℕ) (x : V) (t : ℝ) :
    ((augment T) ^ n) (x, t) = ((T ^ n) x, t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    rfl

variable {S : Type*} [Fintype S] (K : StationaryKernel S)

/-- The original kernel action as a linear endomorphism of source readouts. -/
def sourceAction : Module.End ℝ (S → ℝ) where
  toFun := action K
  map_add' f g := by
    funext i
    simp only [action, rowMean, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [action, rowMean, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm]

theorem sourceAction_pow_apply (n : ℕ) (x : S → ℝ) :
    ((sourceAction K) ^ n) x = power K n x := by
  rw [Module.End.pow_apply]
  exact (power_intertwines K id (sourceAction K) (fun _ => rfl) n x).symm

theorem source_power_add (m n : ℕ) (x : S → ℝ) :
    power K m (power K n x) = power K (m + n) x := by
  simp only [← sourceAction_pow_apply, pow_add, Module.End.mul_apply]

private def pairingMap (v : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun := pairing K v
  map_add' f g := by
    simp only [pairing, average, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [pairing, average, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm]

/-- The signed endpoint at the slice t = 1 is the stationary pairing
minus the initial threshold. -/
def signedOutput (Q : V →ₗ[ℝ] (S → ℝ)) (v : S → ℝ) (C : ℝ) : V × ℝ →ₗ[ℝ] ℝ :=
  ((pairingMap K v).comp Q).comp (LinearMap.fst ℝ V ℝ) - C • LinearMap.snd ℝ V ℝ

@[simp] theorem signedOutput_apply (Q : V →ₗ[ℝ] (S → ℝ)) (v : S → ℝ) (C : ℝ)
    (x : V) (t : ℝ) :
    signedOutput K Q v C (x, t) = pairing K v (Q x) - C * t := rfl

/-- At a positive horizon the signed endpoint comparison is exactly the
comparison with the limiting squared budget. -/
theorem variance_le_rate_iff {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    {n : ℕ} (hn : 0 < n) :
    normalizedVariance K r n ≤ K.varianceRate w ↔
      pairing K v (power K n (action K w)) ≤ pairing K v (action K w) := by
  have positive : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [dual_endpoint K A hw hv hn, add_le_iff_nonpos_right, div_le_iff₀ positive, zero_mul]
  constructor <;> intro h <;> linarith only [h]

/-- The block certificate is checked on the same endpoint as the source
Poisson theorem. Full action equality propagates from the actual forward seed. -/
theorem budget_of_block_orbit {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    (Q : V →ₗ[ℝ] (S → ℝ)) (T : Module.End ℝ V) (z : V)
    (closure : ∀ x, action K (Q x) = Q (T x)) (initial : action K w = Q z)
    {entryTime period : ℕ} (period_pos : 0 < period)
    (early : ∀ n, 0 < n → n < entryTime →
      pairing K v (power K n (action K w)) ≤ pairing K v (action K w))
    (witness : BlockOrbitWitness (augment T) (signedOutput K Q v (pairing K v (action K w)))
      (z, 1) entryTime period I) :
    ∀ n, 0 < n → normalizedVariance K r n ≤ K.varianceRate w := by
  intro n positive
  apply (variance_le_rate_iff K A hw hv positive).2
  rcases lt_or_ge n entryTime with before | after
  · exact early n positive before
  · have safe := witness.output_nonpos period_pos after
    rw [augment_pow_apply, signedOutput_apply, mul_one, sub_nonpos] at safe
    calc
      _ = pairing K v (Q ((T ^ n) z)) := by
        rw [initial, power_intertwines K Q T closure, ← Module.End.pow_apply]
      _ ≤ _ := safe

/-- One full vector return is a one-generator block witness. The explicitly
checked residues cover one full period after the entry. -/
theorem budget_of_exact_return {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v)
    {entryTime period : ℕ} (period_pos : 0 < period)
    (entry_returns : power K (entryTime + period) (action K w) =
      power K entryTime (action K w))
    (early : ∀ n, 0 < n → n < entryTime →
      pairing K v (power K n (action K w)) ≤ pairing K v (action K w))
    (phases : ∀ j : Fin period, pairing K v (power K (entryTime + j) (action K w)) ≤
      pairing K v (action K w)) :
    ∀ n, 0 < n → normalizedVariance K r n ≤ K.varianceRate w := by
  let seed := action K w
  apply budget_of_block_orbit (I := Unit) K A hw hv LinearMap.id (sourceAction K) seed
    (fun _ => rfl) rfl period_pos early
  refine {
    generators := fun _ : Unit => (power K entryTime seed, 1)
    entryCoefficients := fun _ => 1
    blockCoefficients := fun _ _ => 1
    entry_nonneg := fun _ => zero_le_one
    block_nonneg := fun _ _ => zero_le_one
    entry_eq := ?_
    block_eq := ?_
    residue_safe := ?_ }
  · simp [augment_pow_apply, sourceAction_pow_apply, combination]
  · intro _
    simp [augment_pow_apply, combination, sourceAction_pow_apply, source_power_add,
      Nat.add_comm period entryTime, seed, entry_returns]
  · intro j _
    simpa only [augment_pow_apply, signedOutput_apply, LinearMap.id_apply, mul_one, sub_nonpos,
      sourceAction_pow_apply, source_power_add, Nat.add_comm (j : ℕ) entryTime, seed] using phases j

/-- Finite memory is the special case in which the returned vector is zero. -/
theorem budget_of_finite_memory {r w v : S → ℝ} (A : StationaryAdjoint K)
    (hw : K.IsPoissonWitness r w) (hv : A.backward.IsPoissonWitness r v) {entryTime : ℕ}
    (vanished : power K entryTime (action K w) = 0)
    (threshold_nonneg : 0 ≤ pairing K v (action K w))
    (early : ∀ n, 0 < n → n < entryTime →
      pairing K v (power K n (action K w)) ≤ pairing K v (action K w)) :
    ∀ n, 0 < n → normalizedVariance K r n ≤ K.varianceRate w := by
  refine budget_of_exact_return K A hw hv (period := 1) Nat.one_pos ?_ early ?_
  · change action K (power K entryTime (action K w)) = power K entryTime (action K w)
    rw [vanished]
    exact map_zero (sourceAction K)
  · intro j
    have hj : (j : ℕ) = 0 := Fin.val_eq_zero j
    rw [hj, Nat.add_zero, vanished]
    simpa [pairing, average] using threshold_nonneg

end Navier.ObservationCertificates.ResidualOrbit
