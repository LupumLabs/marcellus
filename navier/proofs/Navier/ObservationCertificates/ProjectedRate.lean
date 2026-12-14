import Navier.ObservationCertificates.ProjectedInnovation
import Mathlib.Analysis.Real.Sqrt

/-!
# Projected Poisson variance rates

All pairings use the stationary weights of the process whose readout is
being evaluated. A supplied source Poisson solution and its coarse
counterpart determine an actual correction potential, without an inverse
operator on the full function space.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates.ProjectedRate

open StationaryKernel

variable {S L : Type*} [Fintype S] [Fintype L]

/-- The stationary real pairing. Weights may vanish. -/
def pairing (K : StationaryKernel S) (f g : S → ℝ) : ℝ :=
  K.average fun i => f i * g i

/-- The stationary L² seminorm. -/
noncomputable def stationaryNorm (K : StationaryKernel S) (f : S → ℝ) : ℝ :=
  Real.sqrt (pairing K f f)

private theorem pairing_comm (K : StationaryKernel S) (f g : S → ℝ) :
    pairing K f g = pairing K g f := by
  unfold pairing
  congr 1
  funext i
  exact mul_comm _ _

private theorem pairing_sub_left (K : StationaryKernel S) (a b c : S → ℝ) :
    pairing K (a - b) c = pairing K a c - pairing K b c := by
  simp only [pairing, average, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sub_right (K : StationaryKernel S) (a b c : S → ℝ) :
    pairing K a (b - c) = pairing K a b - pairing K a c := by
  simp only [pairing, average, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_add_left (K : StationaryKernel S) (a b c : S → ℝ) :
    pairing K (a + b) c = pairing K a c + pairing K b c := by
  simp only [pairing, average, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

private theorem pairing_self_nonneg (K : StationaryKernel S) (f : S → ℝ) :
    0 ≤ pairing K f f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (K.weight_nonneg i) (mul_self_nonneg _)

private theorem pairing_sq_le (K : StationaryKernel S) (f g : S → ℝ) :
    (pairing K f g)^2 ≤ pairing K f f * pairing K g g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (K.weight_nonneg i) (mul_self_nonneg _)
  · exact fun i _ => mul_nonneg (K.weight_nonneg i) (mul_self_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem abs_pairing_le (K : StationaryKernel S) (f g : S → ℝ) :
    |pairing K f g| ≤ stationaryNorm K f * stationaryNorm K g := by
  unfold stationaryNorm
  rw [← Real.sqrt_mul (pairing_self_nonneg K f)]
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using pairing_sq_le K f g

/-- The Poisson pairing formula for the same rate that occurs in the
stationary path-variance limit. -/
theorem varianceRate_eq_pairing {K : StationaryKernel S} {f W : S → ℝ}
    (hW : K.IsPoissonWitness f W) :
    K.varianceRate W = 2 * pairing K f W - pairing K f f := by
  rw [K.varianceRate_eq]
  simp only [pairing, average, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hW i]
  ring

/-- A backward kernel certified as the adjoint under the forward law's
stationary pairing. This also records the stationary weights used for both
directions. -/
structure StationaryAdjoint (K : StationaryKernel S) where
  backward : StationaryKernel S
  weight_eq : backward.weight = K.weight
  rowMean_adjoint : ∀ f g : S → ℝ,
    pairing K (fun i => backward.rowMean i f) g = pairing K f (fun i => K.rowMean i g)

/-- Equality of the forward and backward stationary edge fluxes verifies
the adjoint condition, including at zero-weight states. -/
def adjointOfFlux (K B : StationaryKernel S) (hweight : B.weight = K.weight)
    (hflux : ∀ i j, K.weight i * K.transition i j = K.weight j * B.transition j i) :
    StationaryAdjoint K where
  backward := B
  weight_eq := hweight
  rowMean_adjoint f g := by
    unfold pairing average rowMean
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      K.weight j * (B.transition j i * f i * g j) =
          (K.weight j * B.transition j i) * f i * g j := by ring
      _ = _ := by rw [← hflux i j]; ring

/-- Testing against two single-state indicators recovers each edge flux
from the abstract stationary adjoint relation. -/
theorem StationaryAdjoint.flux {K : StationaryKernel S} (B : StationaryAdjoint K) (i j : S) :
    K.weight i * K.transition i j = K.weight j * B.backward.transition j i := by
  classical
  have h := B.rowMean_adjoint (fun x => if x = i then (1 : ℝ) else 0)
    (fun x => if x = j then (1 : ℝ) else 0)
  simpa [pairing, average, rowMean, mul_ite, ite_mul] using h.symm

/-- A positive stationary mass determines its backward row uniquely. -/
theorem StationaryAdjoint.transition_eq {K : StationaryKernel S} (B : StationaryAdjoint K)
    (i j : S) (hi : 0 < K.weight i) :
    B.backward.transition i j = K.weight j * K.transition j i / K.weight i := by
  apply (eq_div_iff hi.ne').2
  rw [mul_comm, B.flux j i]

/-- Self-adjointness of the source row operator in its stationary
pairing, as required by the reversible specialization. -/
def IsSelfAdjoint (K : StationaryKernel S) : Prop :=
  ∀ f g : S → ℝ,
    pairing K (fun i => K.rowMean i f) g = pairing K f (fun i => K.rowMean i g)

theorem selfAdjoint_of_detailedBalance {K : StationaryKernel S}
    (h : ∀ i j, K.weight i * K.transition i j = K.weight j * K.transition j i) :
    IsSelfAdjoint K :=
  (adjointOfFlux K K rfl h).rowMean_adjoint

theorem selfAdjoint_iff_detailedBalance {K : StationaryKernel S} :
    IsSelfAdjoint K ↔ ∀ i j, K.weight i * K.transition i j = K.weight j * K.transition j i :=
  ⟨fun hK => (StationaryAdjoint.mk K rfl hK).flux, selfAdjoint_of_detailedBalance⟩

variable {K : StationaryKernel S} {P : StationaryKernel L} {label : S → L}

private theorem rowMean_sub_apply (x : S) (v w : S → ℝ) :
    K.rowMean x (v - w) = K.rowMean x v - K.rowMean x w := by
  simp only [rowMean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem rowMean_sub_const (i : S) (v : S → ℝ) (c : ℝ) :
    K.rowMean i (fun j => v j - c) = K.rowMean i v - c := by
  simp only [rowMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K.row_sum, one_mul]

private theorem average_sub_const (v : S → ℝ) (c : ℝ) :
    K.average (fun j => v j - c) = K.average v - c := by
  simp only [average, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K.weight_sum, one_mul]

/-- Subtracting the lifted model potential from a true source potential
solves the source Poisson equation for the forward projection residual. -/
theorem correction_isPoissonWitness {g u : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u) :
    K.IsPoissonWitness (K.potentialDiscrepancy P label u) (W - u ∘ label) := by
  intro i
  have hsource : g (label i) = W i - K.rowMean i W := hW i
  have hcoarse := hu (label i)
  rw [potentialDiscrepancy, rowMean_sub_apply, Pi.sub_apply, Function.comp_apply]
  linarith

section Projection

variable [DecidableEq L] (proj : K.IsStationaryProjection P label)

include proj

private theorem projected_pairing (f g : L → ℝ) :
    pairing K (f ∘ label) (g ∘ label) = pairing P f g :=
  proj.average_comp fun i => f i * g i

private theorem projected_row_pairing (u v : L → ℝ) :
    pairing K (fun i => K.rowMean i (u ∘ label)) (v ∘ label) =
      pairing P (fun a => P.rowMean a u) v := by
  have h : pairing K
      ((fun i => K.rowMean i (u ∘ label)) - (fun a => P.rowMean a u) ∘ label)
      (v ∘ label) = 0 := proj.potentialDiscrepancy_orthogonal u v
  rw [pairing_sub_left, projected_pairing proj] at h
  exact sub_eq_zero.mp h

/-- Projecting the stationary backward source gives the backward model.
Reversing both stationary edge fluxes exchanges the two label fibers. -/
theorem backward_projection (sourceBack : StationaryAdjoint K) (modelBack : StationaryAdjoint P) :
    sourceBack.backward.IsStationaryProjection modelBack.backward label := by
  constructor
  · intro a
    rw [sourceBack.weight_eq, modelBack.weight_eq]
    exact proj.pushforward a
  · intro a b
    rw [sourceBack.weight_eq, modelBack.weight_eq]
    simp only [projectedRow, Finset.mul_sum]
    simp_rw [← sourceBack.flux]
    rw [Finset.sum_comm]
    have h := proj.conditionalFrequency b a
    simp only [projectedRow, Finset.mul_sum] at h
    exact h.trans (modelBack.flux b a)

/-- A stationary conditional projection preserves self-adjointness in the
model's own stationary pairing. -/
theorem projected_selfAdjoint (hK : IsSelfAdjoint K) : IsSelfAdjoint P := by
  intro u v
  calc
    _ = pairing K (fun i => K.rowMean i (u ∘ label)) (v ∘ label) :=
      (projected_row_pairing proj u v).symm
    _ = _ := hK (u ∘ label) (v ∘ label)
    _ = pairing K (fun i => K.rowMean i (v ∘ label)) (u ∘ label) := pairing_comm _ _ _
    _ = pairing P (fun i => P.rowMean i v) u := projected_row_pairing proj v u
    _ = _ := pairing_comm _ _ _

/-- The actual stationary rates differ by the pairing of the backward
prediction residual with the forward residual's Poisson solution. -/
theorem rate_sub_eq_residual_product (sourceBack : StationaryAdjoint K)
    (modelBack : StationaryAdjoint P) {g u uStar : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u)
    (huStar : modelBack.backward.IsPoissonWitness g uStar) :
    K.varianceRate W - P.varianceRate u =
      2 * pairing K (sourceBack.backward.potentialDiscrepancy modelBack.backward label uStar)
        (W - u ∘ label) := by
  let z := W - u ∘ label
  let e := K.potentialDiscrepancy P label u
  let UStar := uStar ∘ label
  let eStar := sourceBack.backward.potentialDiscrepancy modelBack.backward label uStar
  have orthogonal : pairing K UStar e = 0 :=
    (pairing_comm K UStar e).trans (proj.potentialDiscrepancy_orthogonal u uStar)
  have forward : e = z - (fun i => K.rowMean i z) :=
    funext (correction_isPoissonWitness hW hu)
  have backward : g ∘ label = UStar - (fun i => sourceBack.backward.rowMean i UStar) + eStar := by
    funext i
    change g (label i) = (uStar (label i) - sourceBack.backward.rowMean i UStar) +
      (sourceBack.backward.rowMean i UStar - modelBack.backward.rowMean (label i) uStar)
    rw [huStar (label i)]
    ring
  have duality : pairing K (g ∘ label) z = pairing K eStar z := by
    rw [backward, pairing_add_left, pairing_sub_left, sourceBack.rowMean_adjoint,
      ← pairing_sub_right, ← forward, orthogonal, zero_add]
  calc
    _ = 2 * pairing K (g ∘ label) z := by
      rw [varianceRate_eq_pairing hW, varianceRate_eq_pairing hu,
        ← projected_pairing proj g u, ← projected_pairing proj g g]
      dsimp only [z]
      rw [pairing_sub_right]
      ring
    _ = _ := congrArg (2 * ·) duality

/-- A supplied amplification bound need only hold for the actual correction
potential. Its two error factors are measured in the source stationary law. -/
theorem abs_rate_sub_le_residual_product (sourceBack : StationaryAdjoint K)
    (modelBack : StationaryAdjoint P) {g u uStar : L → ℝ} {W : S → ℝ} {H : ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u)
    (huStar : modelBack.backward.IsPoissonWitness g uStar)
    (hH : stationaryNorm K (W - u ∘ label) ≤
      H * stationaryNorm K (K.potentialDiscrepancy P label u)) :
    |K.varianceRate W - P.varianceRate u| ≤
      2 * H * stationaryNorm K (sourceBack.backward.potentialDiscrepancy modelBack.backward
        label uStar) * stationaryNorm K (K.potentialDiscrepancy P label u) := by
  let eStar := sourceBack.backward.potentialDiscrepancy modelBack.backward label uStar
  rw [rate_sub_eq_residual_product proj sourceBack modelBack hW hu huStar, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (stationaryNorm K eStar * stationaryNorm K (W - u ∘ label)) :=
      mul_le_mul_of_nonneg_left (abs_pairing_le K _ _) (by norm_num)
    _ ≤ 2 * (stationaryNorm K eStar * (H * stationaryNorm K (K.potentialDiscrepancy P label u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by dsimp only [eStar]; ring

/-- For a self-adjoint source, the excess over the coarse rate is exactly
the residual's stationary square plus its own stationary variance rate. -/
theorem reversible_rate_correction (hK : IsSelfAdjoint K) {g u : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u) :
    K.varianceRate W - P.varianceRate u =
      pairing K (K.potentialDiscrepancy P label u) (K.potentialDiscrepancy P label u) +
        K.varianceRate (W - u ∘ label) := by
  have product := rate_sub_eq_residual_product proj ⟨K, rfl, hK⟩
    ⟨P, rfl, projected_selfAdjoint proj hK⟩ hW hu hu
  rw [varianceRate_eq_pairing (correction_isPoissonWitness hW hu)]
  dsimp only at product
  linarith

/-- No spectral-gap premise is needed for the lower endpoint, even when
the source has period two. -/
theorem reversible_residual_sq_le_rate_sub (hK : IsSelfAdjoint K)
    {g u : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u) :
    pairing K (K.potentialDiscrepancy P label u) (K.potentialDiscrepancy P label u) ≤
      K.varianceRate W - P.varianceRate u := by
  rw [reversible_rate_correction proj hK hW hu]
  exact le_add_of_nonneg_right (K.varianceRate_nonneg _)

theorem reversible_rate_le (hK : IsSelfAdjoint K) {g u : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u) :
    P.varianceRate u ≤ K.varianceRate W :=
  sub_nonneg.mp ((pairing_self_nonneg K _).trans (reversible_residual_sq_le_rate_sub proj hK hW hu))

/-- The right-gap energy inequality on this correction alone yields the
quadratic upper endpoint. Here `e = (I-K)z` follows from the two witnesses. -/
theorem reversible_rate_sub_le_of_coercivity (hK : IsSelfAdjoint K)
    {g u : L → ℝ} {W : S → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u)
    (gap : γ * pairing K (W - u ∘ label) (W - u ∘ label) ≤
      pairing K (K.potentialDiscrepancy P label u) (W - u ∘ label)) :
    K.varianceRate W - P.varianceRate u ≤
      2 * pairing K (K.potentialDiscrepancy P label u) (K.potentialDiscrepancy P label u) / γ := by
  let z := W - u ∘ label
  let e := K.potentialDiscrepancy P label u
  have hg : γ * pairing K z z ≤ pairing K e z := gap
  have upper : γ * pairing K e z ≤ pairing K e e := by
    have cs := pairing_sq_le K e z
    by_cases hz : pairing K e z ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hγ.le hz).trans (pairing_self_nonneg K e)
    · have hm := mul_le_mul_of_nonneg_right hg (pairing_self_nonneg K e)
      have hc := mul_le_mul_of_nonneg_left cs hγ.le
      exact le_of_mul_le_mul_right (a := pairing K e z) (by nlinarith only [hm, hc]) (lt_of_not_ge hz)
  have product := rate_sub_eq_residual_product proj ⟨K, rfl, hK⟩
    ⟨P, rfl, projected_selfAdjoint proj hK⟩ hW hu hu
  change K.varianceRate W - P.varianceRate u = 2 * pairing K e z at product
  rw [product, le_div_iff₀ hγ]
  change 2 * pairing K e z * γ ≤ 2 * pairing K e e
  linarith

/-- A right gap on the centered source space gives the full quadratic
interval for any representatives of the two Poisson potentials. -/
theorem reversible_rate_interval_of_centered_gap (hK : IsSelfAdjoint K)
    {γ : ℝ} (hγ : 0 < γ) (gap : ∀ v : S → ℝ, K.average v = 0 →
      γ * pairing K v v ≤ pairing K (v - fun i => K.rowMean i v) v)
    {g u : L → ℝ} {W : S → ℝ}
    (hW : K.IsPoissonWitness (g ∘ label) W) (hu : P.IsPoissonWitness g u) :
    let e := K.potentialDiscrepancy P label u
    P.varianceRate u + pairing K e e ≤ K.varianceRate W ∧
      K.varianceRate W ≤ P.varianceRate u + 2 * pairing K e e / γ := by
  dsimp only
  let c := K.average (W - u ∘ label)
  let W₀ : S → ℝ := fun i => W i - c
  have hW₀ : K.IsPoissonWitness (g ∘ label) W₀ := by
    intro i
    dsimp only [W₀]
    rw [rowMean_sub_const]
    linarith only [hW i]
  have shift : W₀ - u ∘ label = fun i => (W - u ∘ label) i - c := by
    funext i
    dsimp only [W₀, Pi.sub_apply]
    ring
  have centered : K.average (W₀ - u ∘ label) = 0 := by
    rw [shift, average_sub_const]
    exact sub_self _
  have he : K.potentialDiscrepancy P label u =
      (W₀ - u ∘ label) - fun i => K.rowMean i (W₀ - u ∘ label) :=
    funext (correction_isPoissonWitness hW₀ hu)
  have hgap := gap (W₀ - u ∘ label) centered
  rw [← he] at hgap
  have upper := reversible_rate_sub_le_of_coercivity proj hK hγ hW₀ hu hgap
  have lower := reversible_residual_sq_le_rate_sub proj hK hW hu
  have hr : K.varianceRate W₀ = K.varianceRate W :=
    tendsto_nhds_unique (K.tendsto_readoutVariance_div hW₀) (K.tendsto_readoutVariance_div hW)
  rw [hr] at upper
  constructor <;> linarith only [lower, upper]

end Projection

/-! ## Four-state nonreversible projected readout -/

namespace WalshCounterexample

private def signQ (b : Bool) : ℚ := if b then 1 else -1

private def walshData (orientation : ℚ) : RationalPoissonData (Bool × Bool) where
  weight _ := 1 / 4
  transition i j :=
    let x := signQ i.1
    let z := signQ i.2
    let x' := signQ j.1
    let z' := signQ j.2
    (1 + x * x' / 3 + z * z' / 4 + orientation * (x * z' - z * x') / 10) / 4
  readout i := signQ i.1
  potential i := 25 / 17 * signQ i.1 - orientation * (10 / 51) * signQ i.2

private def coarseData : RationalPoissonData Bool where
  weight _ := 1 / 2
  transition i j := if i = j then 2 / 3 else 1 / 3
  readout := signQ
  potential i := 3 / 2 * signQ i

private theorem forward_valid : (walshData 1).Valid := by decide +kernel
private theorem backward_valid : (walshData (-1)).Valid := by decide +kernel
private theorem coarse_valid : coarseData.Valid := by decide +kernel

/-- The four-state source, its stationary time reversal and the observed
two-label conditional model. `false` represents the sign `−1`. -/
noncomputable def source := (walshData 1).toKernel forward_valid
noncomputable def reverseSource := (walshData (-1)).toKernel backward_valid
noncomputable def model := coarseData.toKernel coarse_valid

def readout (a : Bool) : ℝ := (signQ a : ℝ)
def sourcePotential (i : Bool × Bool) : ℝ := ((walshData 1).potential i : ℝ)
def modelPotential (a : Bool) : ℝ := (coarseData.potential a : ℝ)

theorem uniform_weights :
    (∀ i, source.weight i = 1 / 4) ∧ (∀ a, model.weight a = 1 / 2) := by
  constructor <;> intro i <;>
    norm_num [source, model, RationalPoissonData.toKernel, walshData, coarseData]

theorem source_transition (i j : Bool × Bool) :
    source.transition i j =
      (1 + readout i.1 * readout j.1 / 3 + readout i.2 * readout j.2 / 4 +
        (readout i.1 * readout j.2 - readout i.2 * readout j.1) / 10) / 4 := by
  simp [source, RationalPoissonData.toKernel, walshData, readout]

theorem potentials (i : Bool × Bool) :
    sourcePotential i = 25 / 17 * readout i.1 - 10 / 51 * readout i.2 ∧
      modelPotential i.1 = 3 / 2 * readout i.1 := by
  simp [sourcePotential, modelPotential, walshData, coarseData, readout]

theorem weights_and_transitions_positive :
    (∀ i, 0 < source.weight i) ∧ (∀ i j, 0 < source.transition i j) := by
  have h : (∀ i, 0 < (walshData 1).weight i) ∧
      (∀ i j, 0 < (walshData 1).transition i j) := by decide +kernel
  constructor
  · intro i
    change 0 < ((walshData 1).weight i : ℝ)
    exact_mod_cast h.1 i
  · intro i j
    change 0 < ((walshData 1).transition i j : ℝ)
    exact_mod_cast h.2 i j

theorem stationaryProjection : source.IsStationaryProjection model Prod.fst := by
  constructor
  · intro a
    have h : ∀ b : Bool, (∑ x ∈ Finset.univ with x.1 = b, (walshData 1).weight x) =
        coarseData.weight b := by decide +kernel
    change (∑ x ∈ Finset.univ with x.1 = a, ((walshData 1).weight x : ℝ)) =
      (coarseData.weight a : ℝ)
    exact_mod_cast h a
  · intro a b
    have h : ∀ c d : Bool, (∑ x ∈ Finset.univ with x.1 = c, (walshData 1).weight x *
        ∑ y ∈ Finset.univ with y.1 = d, (walshData 1).transition x y) =
          coarseData.weight c * coarseData.transition c d := by decide +kernel
    change (∑ x ∈ Finset.univ with x.1 = a, ((walshData 1).weight x : ℝ) *
        ∑ y ∈ Finset.univ with y.1 = b, ((walshData 1).transition x y : ℝ)) =
          (coarseData.weight a : ℝ) * (coarseData.transition a b : ℝ)
    exact_mod_cast h a b

theorem source_poisson : source.IsPoissonWitness (readout ∘ Prod.fst) sourcePotential := by
  intro i
  change ((walshData 1).readout i : ℝ) = ((walshData 1).potential i : ℝ) -
    ∑ j, ((walshData 1).transition i j : ℝ) * ((walshData 1).potential j : ℝ)
  exact_mod_cast forward_valid.2.2.2.2.2 i

theorem model_poisson : model.IsPoissonWitness readout modelPotential := by
  intro i
  change (coarseData.readout i : ℝ) = (coarseData.potential i : ℝ) -
    ∑ j, (coarseData.transition i j : ℝ) * (coarseData.potential j : ℝ)
  exact_mod_cast coarse_valid.2.2.2.2.2 i

noncomputable def sourceAdjoint : StationaryAdjoint source :=
  adjointOfFlux source reverseSource rfl fun i j => by
    have h : ∀ a b, (walshData 1).weight a * (walshData 1).transition a b =
        (walshData 1).weight b * (walshData (-1)).transition b a := by decide +kernel
    change ((walshData 1).weight i : ℝ) * ((walshData 1).transition i j : ℝ) =
      ((walshData 1).weight j : ℝ) * ((walshData (-1)).transition j i : ℝ)
    exact_mod_cast h i j

noncomputable def modelAdjoint : StationaryAdjoint model :=
  adjointOfFlux model model rfl fun i j => by
    have h : ∀ a b, coarseData.weight a * coarseData.transition a b =
        coarseData.weight b * coarseData.transition b a := by decide +kernel
    change (coarseData.weight i : ℝ) * (coarseData.transition i j : ℝ) =
      (coarseData.weight j : ℝ) * (coarseData.transition j i : ℝ)
    exact_mod_cast h i j

theorem model_selfAdjoint : IsSelfAdjoint model := modelAdjoint.rowMean_adjoint

/-- The opposed residual signs are visible in the hidden coordinate. -/
theorem residuals (i : Bool × Bool) :
    source.potentialDiscrepancy model Prod.fst modelPotential i = -3 / 20 * readout i.2 ∧
    reverseSource.potentialDiscrepancy model Prod.fst modelPotential i = 3 / 20 * readout i.2 := by
  have h : ∀ (o : ℚ), o = 1 ∨ o = -1 → ∀ x : Bool × Bool,
      (∑ y, (walshData o).transition x y * coarseData.potential y.1) -
        (∑ b, coarseData.transition x.1 b * coarseData.potential b) =
          -o * (3 / 20) * signQ x.2 := by
    intro o ho
    rcases ho with rfl | rfl <;> decide +kernel
  constructor
  · change (∑ y, ((walshData 1).transition i y : ℝ) * (coarseData.potential y.1 : ℝ)) -
      (∑ b, (coarseData.transition i.1 b : ℝ) * (coarseData.potential b : ℝ)) =
        -3 / 20 * (signQ i.2 : ℝ)
    have hf := congrArg (fun t : ℚ => (t : ℝ)) (h 1 (Or.inl rfl) i)
    push_cast at hf
    linarith only [hf]
  · change (∑ y, ((walshData (-1)).transition i y : ℝ) * (coarseData.potential y.1 : ℝ)) -
      (∑ b, (coarseData.transition i.1 b : ℝ) * (coarseData.potential b : ℝ)) =
        3 / 20 * (signQ i.2 : ℝ)
    have hb := congrArg (fun t : ℚ => (t : ℝ)) (h (-1) (Or.inr rfl) i)
    push_cast at hb
    linarith only [hb]

theorem source_rate : source.varianceRate sourcePotential = 33 / 17 := by
  rw [varianceRate_eq_pairing source_poisson]
  have h : 2 * (∑ i, (walshData 1).weight i * ((walshData 1).readout i * (walshData 1).potential i)) -
    (∑ i, (walshData 1).weight i * ((walshData 1).readout i * (walshData 1).readout i)) =
      33 / 17 := by decide +kernel
  change 2 * (∑ i, ((walshData 1).weight i : ℝ) *
      (((walshData 1).readout i : ℝ) * ((walshData 1).potential i : ℝ))) -
    (∑ i, ((walshData 1).weight i : ℝ) *
      (((walshData 1).readout i : ℝ) * ((walshData 1).readout i : ℝ))) = 33 / 17
  have hr := congrArg (fun t : ℚ => (t : ℝ)) h
  push_cast at hr
  exact hr

theorem model_rate : model.varianceRate modelPotential = 2 := by
  rw [varianceRate_eq_pairing model_poisson]
  have h : 2 * (∑ i, coarseData.weight i * (coarseData.readout i * coarseData.potential i)) -
    (∑ i, coarseData.weight i * (coarseData.readout i * coarseData.readout i)) = 2 := by
    decide +kernel
  change 2 * (∑ i, (coarseData.weight i : ℝ) *
      ((coarseData.readout i : ℝ) * (coarseData.potential i : ℝ))) -
    (∑ i, (coarseData.weight i : ℝ) *
      ((coarseData.readout i : ℝ) * (coarseData.readout i : ℝ))) = 2
  exact_mod_cast h

/-- The residual product equals the negative signed gap in the true rates. -/
theorem signed_residual_product :
    2 * pairing source (reverseSource.potentialDiscrepancy model Prod.fst modelPotential)
      (sourcePotential - modelPotential ∘ Prod.fst) = -1 / 17 := by
  have h := rate_sub_eq_residual_product stationaryProjection sourceAdjoint modelAdjoint
    source_poisson model_poisson model_poisson
  rw [source_rate, model_rate] at h
  change 33 / 17 - 2 = 2 * pairing source
    (reverseSource.potentialDiscrepancy model Prod.fst modelPotential)
    (sourcePotential - modelPotential ∘ Prod.fst) at h
  rw [← h]
  norm_num

theorem source_not_selfAdjoint : ¬ IsSelfAdjoint source := by
  let i := (false, false)
  let j := (false, true)
  have asymmetry : (walshData 1).weight i * (walshData 1).transition i j ≠
      (walshData 1).weight j * (walshData 1).transition j i := by decide +kernel
  intro h
  apply asymmetry
  have balance := selfAdjoint_iff_detailedBalance.mp h i j
  change ((walshData 1).weight i : ℝ) * ((walshData 1).transition i j : ℝ) =
    ((walshData 1).weight j : ℝ) * ((walshData 1).transition j i : ℝ) at balance
  exact_mod_cast balance

/-- The two stationary path-variance limits themselves are strictly ordered
in the opposite direction from the reversible inequality. -/
theorem path_variance_rates :
    Tendsto (fun n : ℕ => source.readoutVariance (readout ∘ Prod.fst) n / (n : ℝ)) atTop (𝓝 (33 / 17)) ∧
    Tendsto (fun n : ℕ => model.readoutVariance readout n / (n : ℝ)) atTop (𝓝 2) ∧
    source.varianceRate sourcePotential < model.varianceRate modelPotential := by
  constructor
  · simpa only [source_rate] using source.tendsto_readoutVariance_div source_poisson
  constructor
  · simpa only [model_rate] using model.tendsto_readoutVariance_div model_poisson
  · rw [source_rate, model_rate]
    norm_num

end WalshCounterexample

end Navier.ObservationCertificates.ProjectedRate
