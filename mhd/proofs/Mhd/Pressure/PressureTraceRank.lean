import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-field lower bounds on local voltage-trace enrichment

In scaled potential coordinates `φ = s ψ`, the local Neumann and weighted
zero-extension energies are sums of fixed base squares and `s²` times voltage
squares. The theorem takes represented rows, including their physical weights.
The columns of a witness cancel every selected interior voltage row. Two
small Gram comparisons give a finite field threshold and a lower bound on
the number of selected local directions, before global dependency removal.

The middle slab of an explicit periodic nine-by-odd planar MAC family has
full transverse trace rank and loses one divergence direction to a local
potential constant. On this family any globally cancelling replacement has
zero divergence, which bounds the rank of a linear divergence repair.

The rank obstruction applies to any linear measurements whose unmeasured
space is to satisfy the threshold. In exact diagonal coordinates this counts
the generalized eigenvalues below the strict cutoff, with multiplicity.
-/

namespace Mhd.PressureTraceRank

open Matrix
open scoped MatrixOrder

variable {X A B N C D : Type*}

/-- Base and voltage factors of the two local energies. The extension rows
already include the local partition weights and zero extension. -/
structure Patch (X A B N C : Type*) where
  interiorBase : Matrix A X ℝ
  extendedBase : Matrix B X ℝ
  interiorVoltage : Matrix N X ℝ
  extendedVoltage : Matrix C X ℝ

variable [Fintype X] [Fintype A] [Fintype B] [Fintype N] [Fintype C] [Fintype D]

/-- The stacked rank diagnostic computed by exact elimination on the two
voltage maps is the rank of the cut map restricted to interior cancellations. -/
theorem stacked_rank {V I J : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup I] [Module ℝ I] [AddCommGroup J] [Module ℝ J]
    (interior : V →ₗ[ℝ] I) (cut : V →ₗ[ℝ] J) :
    Module.finrank ℝ (LinearMap.range interior) +
        Module.finrank ℝ (LinearMap.range (cut.domRestrict interior.ker)) =
      Module.finrank ℝ (LinearMap.range (interior.prod cut)) := by
  let kernels : (cut.domRestrict interior.ker).ker ≃ₗ[ℝ] (interior.prod cut).ker :=
    { toFun := fun q ↦ ⟨q.val.val, Prod.ext q.val.property q.property⟩
      invFun := fun q ↦ ⟨⟨q.val, congrArg Prod.fst (LinearMap.mem_ker.mp q.property)⟩,
        congrArg Prod.snd (LinearMap.mem_ker.mp q.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hr := interior.finrank_range_add_finrank_ker
  have hc := (cut.domRestrict interior.ker).finrank_range_add_finrank_ker
  have hs := (interior.prod cut).finrank_range_add_finrank_ker
  have hk := kernels.finrank_eq
  omega

/-- An exact factor identity for a shifted Gram matrix proves its Loewner
comparison. With a triangular LDL factor `L`, pass `R=Lᵀ` in the chosen ordering. -/
theorem le_of_represented_shift {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {S T : Matrix J J ℝ} (R : Matrix I J ℝ) (p : I → ℝ)
    (pivots : ∀ i, 0 ≤ p i) (represented : T - S = Rᵀ * diagonal p * R) : S ≤ T := by
  apply Matrix.le_iff.mpr
  rw [represented]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_diagonal_iff.mpr pivots).conjTranspose_mul_mul_same R

/-- Strictly positive pivots and an injective represented change of coordinates
certify the metric used for the two comparisons. -/
theorem posDef_of_represented_metric {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {H : Matrix J J ℝ} (R : Matrix I J ℝ) (p : I → ℝ)
    (independent : Function.Injective R.mulVec) (pivots : ∀ i, 0 < p i)
    (represented : H = Rᵀ * diagonal p * R) : H.PosDef := by
  rw [represented]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posDef_diagonal_iff.mpr pivots).conjTranspose_mul_mul_same independent

/-- Squared Euclidean norm of a represented row factor applied to `x`. -/
def rowEnergy {I J : Type*} [Fintype I] [Fintype J] (F : Matrix I J ℝ) (x : J → ℝ) : ℝ :=
  (F *ᵥ x) ⬝ᵥ (F *ᵥ x)

def Patch.neumann (P : Patch X A B N C) (s : ℝ) (x : X → ℝ) : ℝ :=
  rowEnergy P.interiorBase x + s ^ 2 * rowEnergy P.interiorVoltage x

def Patch.extended (P : Patch X A B N C) (s : ℝ) (x : X → ℝ) : ℝ :=
  rowEnergy P.extendedBase x + s ^ 2 * rowEnergy P.extendedVoltage x

def gram {I J : Type*} [Fintype I] (F : Matrix I J ℝ) : Matrix J J ℝ := Fᵀ * F

private theorem gram_work {I J : Type*} [Fintype I] [Fintype J]
    (F : Matrix I J ℝ) (v : J → ℝ) : v ⬝ᵥ (gram F *ᵥ v) = rowEnergy F v := by
  rw [gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, rowEnergy]

private theorem work_mono {J : Type*} [Fintype J] {S T : Matrix J J ℝ}
    (h : S ≤ T) (v : J → ℝ) : v ⬝ᵥ (S *ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v) := by
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

private theorem rowEnergy_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (F : Matrix I J ℝ) (v : J → ℝ) : 0 ≤ rowEnergy F v := by
  simpa only [rowEnergy, star_trivial] using dotProduct_star_self_nonneg (F *ᵥ v)

/-- `H` is any positive definite metric on witness coefficients. Choosing
the actual cut Gram as `H` often avoids a poorly conditioned coordinate bound. -/
structure Witness (P : Patch X A B N C) (W : Matrix X D ℝ) (H : Matrix D D ℝ)
    (α β : ℝ) : Prop where
  metric : H.PosDef
  cancel : P.interiorVoltage * W = 0
  baseUpper : gram (P.interiorBase * W) ≤ α • H
  cutLower : β • H ≤ gram (P.extendedVoltage * W)

variable {P : Patch X A B N C} {W : Matrix X D ℝ} {H : Matrix D D ℝ} {α β s τ : ℝ}

omit [Fintype B] in
private theorem Witness.neumann_le (w : Witness P W H α β) (v : D → ℝ) :
    P.neumann s (W *ᵥ v) ≤ α * (v ⬝ᵥ (H *ᵥ v)) := by
  have upper := work_mono w.baseUpper v
  simpa only [Patch.neumann, gram_work, rowEnergy, mulVec_mulVec, w.cancel,
    zero_mulVec, zero_dotProduct, mul_zero, add_zero, smul_mulVec, dotProduct_smul,
    smul_eq_mul] using upper

omit [Fintype N] in
private theorem Witness.le_extended (w : Witness P W H α β) (v : D → ℝ) :
    (s ^ 2 * β) * (v ⬝ᵥ (H *ᵥ v)) ≤ P.extended s (W *ᵥ v) := by
  have lower := work_mono w.cutLower v
  simp only [gram_work, rowEnergy, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec] at lower
  have h := mul_le_mul_of_nonneg_left lower (sq_nonneg s)
  rw [mul_assoc]
  exact h.trans (le_add_of_nonneg_left (rowEnergy_nonneg _ _))

omit [Fintype N] in
theorem Witness.extended_pos (w : Witness P W H α β) (hs : s ≠ 0) (hβ : 0 < β)
    {v : D → ℝ} (hv : v ≠ 0) : 0 < P.extended s (W *ᵥ v) := by
  have hm : 0 < v ⬝ᵥ (H *ᵥ v) := by simpa only [star_trivial] using w.metric.dotProduct_mulVec_pos hv
  exact (mul_pos (mul_pos (sq_pos_of_ne_zero hs) hβ) hm).trans_le (w.le_extended v)

/-- Every nonzero coefficient vector gives a positive denominator and a finite
Rayleigh quotient bounded by the ratio of the two certified Gram constants. -/
theorem Witness.rayleigh_le (w : Witness P W H α β) (hs : s ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 < β) {v : D → ℝ} (hv : v ≠ 0) :
    P.neumann s (W *ᵥ v) / P.extended s (W *ᵥ v) ≤ α / (s ^ 2 * β) := by
  have hden := mul_pos (sq_pos_of_ne_zero hs) hβ
  apply (div_le_iff₀ (w.extended_pos hs hβ hv)).mpr
  calc
    P.neumann s (W *ᵥ v) ≤ α * (v ⬝ᵥ (H *ᵥ v)) := w.neumann_le v
    _ = α / (s ^ 2 * β) * ((s ^ 2 * β) * (v ⬝ᵥ (H *ᵥ v))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (w.le_extended v) (div_nonneg hα hden.le)

/-- Any measurements of rank below the witness dimension miss a nonzero
witness whose Rayleigh quotient violates the requested complement threshold. -/
theorem Witness.exists_missed_mode {R : Type*} [Fintype R]
    (w : Witness P W H α β) (hs : s ≠ 0) (hα : 0 ≤ α) (hβ : 0 < β)
    (cutoff : α / (s ^ 2 * β) < τ)
    (measure : (X → ℝ) →ₗ[ℝ] (R → ℝ))
    (budget : Module.finrank ℝ (LinearMap.range measure) < Fintype.card D) :
    ∃ v : D → ℝ, v ≠ 0 ∧ measure (W *ᵥ v) = 0 ∧
      0 < P.extended s (W *ᵥ v) ∧ P.neumann s (W *ᵥ v) < τ * P.extended s (W *ᵥ v) := by
  classical
  let f := measure.rangeRestrict.comp W.toLin'
  have small : Module.finrank ℝ (LinearMap.range measure) < Module.finrank ℝ (D → ℝ) := by
    simpa only [Module.finrank_pi] using budget
  obtain ⟨v, hk, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) small)
  have hzero := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
  have hpos := w.extended_pos hs hβ hv
  exact ⟨v, hv, hzero, hpos, (div_lt_iff₀ hpos).mp ((w.rayleigh_le hs hα hβ hv).trans_lt cutoff)⟩

/-- The represented shifted pencil. Its negative index counts strict small
directions and can be certified directly by a congruent LDL factorization. -/
noncomputable def Patch.shiftedForm (P : Patch X A B N C) (s τ : ℝ) :
    QuadraticForm ℝ (X → ℝ) := by
  classical
  exact ((gram P.interiorBase + s ^ 2 • gram P.interiorVoltage) -
    τ • (gram P.extendedBase + s ^ 2 • gram P.extendedVoltage)).toQuadraticForm'

theorem Patch.shiftedForm_apply (P : Patch X A B N C) (s τ : ℝ) (x : X → ℝ) :
    P.shiftedForm s τ x = P.neumann s x - τ * P.extended s x := by
  classical
  simp only [Patch.shiftedForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, gram_work, Patch.neumann, Patch.extended]

/-- A represented congruent diagonal form certifies the full strict count
of negative directions. Positive, zero and negative pivots are all permitted. -/
theorem Patch.inertia_of_diagonal {I : Type*} [Fintype I] (P : Patch X A B N C) (s τ : ℝ)
    (coordinates : (X → ℝ) ≃ₗ[ℝ] (I → ℝ)) (p : I → ℝ)
    (represented : ∀ x, P.neumann s x - τ * P.extended s x = ∑ i, p i * (coordinates x i) ^ 2) :
    sigNeg (P.shiftedForm s τ) = Nat.card {i // p i < 0} := by
  have eqv : QuadraticMap.Equivalent (P.shiftedForm s τ) (QuadraticMap.weightedSumSquares ℝ p) := by
    refine ⟨{ toLinearEquiv := coordinates, map_app' := ?_ }⟩
    intro x
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, ← sq, Patch.shiftedForm_apply]
    exact (represented x).symm
  exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares eqv

omit [Fintype N] in
/-- A positive cut Gram certifies the independence of the represented witnesses. -/
theorem Witness.injective (w : Witness P W H α β) (hβ : 0 < β) :
    Function.Injective (W *ᵥ ·) := by
  classical
  change Function.Injective W.toLin'
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro v hz
  by_contra hv
  have pos := w.extended_pos (s := 1) one_ne_zero hβ hv
  change W *ᵥ v = 0 at hz
  simp only [hz, Patch.extended, rowEnergy, mulVec_zero, zero_dotProduct, mul_zero, add_zero,
    lt_self_iff_false] at pos

/-- Unconditional lower bound on the negative index of the finite shifted pencil.
No proposed eigenvectors, diagonalizing coordinates or approximate factors are needed. -/
theorem Witness.negative_inertia (w : Witness P W H α β) (hs : s ≠ 0)
    (hα : 0 ≤ α) (hβ : 0 < β) (cutoff : α / (s ^ 2 * β) < τ) :
    Fintype.card D ≤ sigNeg (P.shiftedForm s τ) := by
  classical
  let V := LinearMap.range W.toLin'
  have negative : ((-(P.shiftedForm s τ)).restrict V).PosDef := by
    rintro ⟨x, hx⟩ hn
    obtain ⟨v, rfl⟩ := hx
    have hv : v ≠ 0 := by
      rintro rfl
      exact hn (Subtype.ext (map_zero _))
    change 0 < -(P.shiftedForm s τ (W *ᵥ v))
    rw [Patch.shiftedForm_apply, neg_pos, sub_neg]
    exact (div_lt_iff₀ (w.extended_pos hs hβ hv)).mp
      ((w.rayleigh_le hs hα hβ hv).trans_lt cutoff)
  have rank : Module.finrank ℝ V = Fintype.card D := by
    dsimp only [V]
    rw [LinearMap.finrank_range_of_inj (f := W.toLin') (w.injective hβ), Module.finrank_pi]
  exact rank ▸ le_sigNeg_of_negDef _ negative

/-- In exact energy-diagonalizing coordinates, the number of local generalized
eigenvalues below the threshold, with multiplicity, is at least the witness dimension.
This also holds for coordinates and diagonal entries certified by a separate checker. -/
theorem Witness.spectral_count {I : Type*} [Fintype I]
    (w : Witness P W H α β) (hs : s ≠ 0) (hα : 0 ≤ α) (hβ : 0 < β)
    (cutoff : α / (s ^ 2 * β) < τ)
    (coordinates : (X → ℝ) ≃ₗ[ℝ] (I → ℝ)) (μ : I → ℝ)
    (hN : ∀ x, P.neumann s x = ∑ i, μ i * (coordinates x i) ^ 2)
    (hT : ∀ x, P.extended s x = ∑ i, (coordinates x i) ^ 2) :
    Fintype.card D ≤ Nat.card {i // μ i < τ} := by
  have count := P.inertia_of_diagonal s τ coordinates (fun i ↦ μ i - τ) (fun x ↦ by
    rw [hN, hT, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ (sub_mul _ _ _).symm))
  simp only [sub_neg] at count
  exact (w.negative_inertia hs hα hβ cutoff).trans_eq count

/-- With the same rank-one cut, scaling its only row can postpone selection
beyond any prescribed field. Here the base energy is one on both sides. -/
theorem arbitrarily_weak_injective_cut (s : ℝ) (hs : 0 ≤ s) :
    ∃ ε : ℝ, 0 < ε ∧ Function.Injective (fun x : ℝ ↦ ε * x) ∧
      (1 : ℝ) / 2 < 1 / (1 + s ^ 2 * ε ^ 2) := by
  let ε := (1 + s)⁻¹
  have hden : 0 < 1 + s := by linarith
  have he : 0 < ε := inv_pos.mpr hden
  refine ⟨ε, he, fun _ _ h ↦ mul_left_cancel₀ he.ne' h, ?_⟩
  have hx : s * ε < 1 := by
    change s * (1 + s)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hden]
    linarith
  have hsquare : s ^ 2 * ε ^ 2 < 1 := by
    nlinarith [mul_nonneg hs he.le, mul_pos (sub_pos.mpr hx) (show 0 < 1 + s * ε by positivity)]
  apply (lt_div_iff₀ (show 0 < 1 + s ^ 2 * ε ^ 2 by positivity)).mpr
  linarith

noncomputable section PlanarMAC

abbrev Plane (nx ny : ℕ) := ZMod nx → ZMod ny → ℝ

variable {nx ny : ℕ}

/-- Oriented x voltage for the four-slot MAC gather with unit axial field. -/
def voltageX (hx : ℝ) (uy ψ : Plane nx ny) (x : ZMod nx) (y : ZMod ny) : ℝ :=
  hx / 4 * (uy x y + uy x (y - 1) + uy (x + 1) y + uy (x + 1) (y - 1)) +
    (ψ x y - ψ (x + 1) y)

/-- Oriented y voltage; the four slots use the two adjacent x faces in each cell. -/
def voltageY (hy : ℝ) (ux ψ : Plane nx ny) (x : ZMod nx) (y : ZMod ny) : ℝ :=
  -hy / 4 * (ux x y + ux (x - 1) y + ux x (y + 1) + ux (x - 1) (y + 1)) +
    (ψ x y - ψ x (y + 1))

def divergence (hx hy : ℝ) (ux uy : Plane nx ny) (x : ZMod nx) (y : ZMod ny) : ℝ :=
  (ux x y - ux (x - 1) y) / hx + (uy x y - uy x (y - 1)) / hy

/-- The discrete curl eliminates the potential and gives the divergence averaged
over four cells, including both copies when a periodic direction is short. -/
theorem curl_voltage (hx hy : ℝ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0)
    (ux uy ψ : Plane nx ny) (x : ZMod nx) (y : ZMod ny) :
    4 * ((voltageX hx uy ψ x (y + 1) - voltageX hx uy ψ x y) -
      (voltageY hy ux ψ (x + 1) y - voltageY hy ux ψ x y)) =
    hx * hy * ((divergence hx hy ux uy x y + divergence hx hy ux uy x (y + 1)) +
      (divergence hx hy ux uy (x + 1) y + divergence hx hy ux uy (x + 1) (y + 1))) := by
  simp only [voltageX, voltageY, divergence, add_sub_cancel_right]
  field_simp
  ring

/-- An odd cyclic line admits no nonzero vector alternating in sign. -/
theorem odd_average_kernel {n : ℕ} (hn : Odd n) (f : ZMod n → ℝ)
    (h : ∀ i, f i + f (i + 1) = 0) (i : ZMod n) : f i = 0 := by
  have flip (j : ZMod n) : f (j + 1) = -f j := by linarith [h j]
  have iter (k : ℕ) : f (i + k) = (-1 : ℝ) ^ k * f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, flip, ih, pow_succ]
      ring
  have wrap := iter n
  rw [ZMod.natCast_self, add_zero, hn.neg_one_pow, neg_one_mul] at wrap
  linarith

/-- In a periodic odd-by-odd plane with one z cell, any globally cancelling
velocity has zero MAC divergence. The field-parallel z faces have zero z difference. -/
theorem divergence_zero_of_cancellation (hnx : Odd nx) (hny : Odd ny)
    (hx hy : ℝ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0) (ux uy ψ : Plane nx ny)
    (hX : ∀ x y, voltageX hx uy ψ x y = 0) (hY : ∀ x y, voltageY hy ux ψ x y = 0)
    (x : ZMod nx) (y : ZMod ny) : divergence hx hy ux uy x y = 0 := by
  let g := divergence hx hy ux uy
  have sums (a : ZMod nx) (b : ZMod ny) :
      (g a b + g a (b + 1)) + (g (a + 1) b + g (a + 1) (b + 1)) = 0 := by
    have h := curl_voltage hx hy hx0 hy0 ux uy ψ a b
    simpa only [hX, hY, sub_self, mul_zero, mul_eq_zero, hx0, hy0, false_or, g] using h.symm
  exact odd_average_kernel hny (g x) (fun b ↦
    odd_average_kernel hnx (fun a ↦ g a b + g a (b + 1)) (fun a ↦ sums a b) x) y

/-- The middle slab of three periodic three-column cores with one column of
overlap on each side. Its support is columns 2 through 6. -/
def slabMask (x : ZMod 9) : ℝ := if 2 ≤ x.val ∧ x.val ≤ 6 then 1 else 0

/-- The reciprocal overlap multiplicity after injecting the middle slab. -/
def slabWeight (x : ZMod 9) : ℝ := if x = 4 then 1 else slabMask x / 2

/-- An arbitrary transverse parameter `q` yields a velocity and potential
constant along x in the interior. `a` supplies the desired x weighting. -/
def slabVelocity (a : ZMod 9 → ℝ) (hy : ℝ) (q : ZMod ny → ℝ) : Plane 9 ny :=
  fun x y ↦ a x * ((q y - q (y + 1)) / hy)

def slabPotential (a : ZMod 9 → ℝ) (q : ZMod ny → ℝ) : Plane 9 ny :=
  fun x y ↦ a x * ((q y + q (y + 1)) / 2)

/-- All contained x rows vanish. The y velocities are zero. -/
theorem slab_interior_x (hx : ℝ) (q : ZMod ny → ℝ) (x : ZMod 9) (y : ZMod ny)
    (here : slabMask x = 1) (next : slabMask (x + 1) = 1) :
    voltageX hx 0 (slabPotential slabMask q) x y = 0 := by
  simp [voltageX, slabPotential, here, next]

/-- All contained y rows vanish. Their velocity stencil uses columns x and x−1. -/
theorem slab_interior_y (hy : ℝ) (hy0 : hy ≠ 0) (q : ZMod ny → ℝ) (x : ZMod 9) (y : ZMod ny)
    (here : slabMask x = 1) (prev : slabMask (x - 1) = 1) :
    voltageY hy (slabVelocity slabMask hy q) (slabPotential slabMask q) x y = 0 := by
  simp only [voltageY, slabVelocity, slabPotential, here, prev, one_mul]
  field_simp
  ring

/-- The injected x voltage read on the left boundary, in the transverse parameter. -/
def boundaryTrace (n : ℕ) : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun q y := -(q y + q (y + 1)) / 4
  map_add' p q := by funext y; simp only [Pi.add_apply]; ring
  map_smul' r q := by funext y; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem slab_weight_one : slabWeight 1 = 0 := by
  have h : ¬(2 ≤ (1 : ZMod 9).val ∧ (1 : ZMod 9).val ≤ 6) := by decide
  norm_num [slabWeight, slabMask, h, show (1 : ZMod 9) ≠ 4 by decide]
private theorem slab_weight_two : slabWeight 2 = 1 / 2 := by
  have h : 2 ≤ (2 : ZMod 9).val ∧ (2 : ZMod 9).val ≤ 6 := by decide
  norm_num [slabWeight, slabMask, h, show (2 : ZMod 9) ≠ 4 by decide]

theorem slab_boundary_voltage (hx : ℝ) (q : ZMod ny → ℝ) (y : ZMod ny) :
    voltageX hx 0 (slabPotential slabWeight q) 1 y = boundaryTrace ny q y := by
  norm_num [voltageX, slabPotential, one_add_one_eq_two, slab_weight_one, slab_weight_two,
    boundaryTrace]
  ring

private theorem slab_trace_injective (hny : Odd ny) : Function.Injective (boundaryTrace ny) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro q hq
  funext i
  apply odd_average_kernel hny q _ i
  intro j
  have hj := congrFun hq j
  change -(q j + q (j + 1)) / 4 = 0 at hj
  linarith

/-- The single exposed row on each transverse line already sees `ny`
independent traces. The pin is outside the slab. -/
theorem slab_trace_rank (hny : Odd ny) [NeZero ny] :
    Module.finrank ℝ (LinearMap.range (boundaryTrace ny)) = ny := by
  have rank := (boundaryTrace ny).finrank_range_add_finrank_ker
  have hk : (boundaryTrace ny).ker = ⊥ := LinearMap.ker_eq_bot.mpr (slab_trace_injective hny)
  rw [hk, finrank_bot, add_zero, Module.finrank_pi, ZMod.card] at rank
  exact rank

/-- Integrated divergence on the first weighted slab column, in the same parameter. -/
def boundaryDivergence (n : ℕ) : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun q y := (q y - q (y + 1)) / 2
  map_add' p q := by funext y; simp only [Pi.add_apply]; ring
  map_smul' r q := by funext y; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem slab_boundary_divergence (hx hy : ℝ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0)
    (q : ZMod ny → ℝ) (y : ZMod ny) :
    (hx * hy) * divergence hx hy (slabVelocity slabWeight hy q) 0 2 y =
      boundaryDivergence ny q y := by
  have prev : (2 : ZMod 9) - 1 = 1 := by decide
  simp only [divergence, slabVelocity, prev, slab_weight_one, slab_weight_two, Pi.zero_apply,
    sub_self, zero_div, zero_mul, sub_zero, add_zero, boundaryDivergence, LinearMap.coe_mk,
    AddHom.coe_mk]
  field_simp

private theorem divergence_kernel_const [NeZero ny] (q : ZMod ny → ℝ)
    (hq : boundaryDivergence ny q = 0) (i : ZMod ny) : q i = q 0 := by
  have step (j : ZMod ny) : q (j + 1) = q j := by
    have hj := congrFun hq j
    change (q j - q (j + 1)) / 2 = 0 at hj
    linarith
  have iter (k : ℕ) : q (k : ZMod ny) = q 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, step, ih]
  simpa only [ZMod.natCast_zmod_val] using iter i.val

/-- The only unobserved parameter of the boundary divergence is one constant.
It represents the local potential gauge and contributes no velocity. -/
private def divergenceKernelEquiv (n : ℕ) [NeZero n] :
    (boundaryDivergence n).ker ≃ₗ[ℝ] ℝ where
  toFun q := q.val 0
  invFun c := ⟨fun _ ↦ c, by
    apply LinearMap.mem_ker.mpr
    funext i
    change (c - c) / 2 = 0
    ring⟩
  left_inv q := by
    apply Subtype.ext
    funext i
    exact (divergence_kernel_const q.val (LinearMap.mem_ker.mp q.property) i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank of the integrated divergence already on the first column of the
weighted injection. A secondary gauge on the local constant removes no image. -/
theorem slab_divergence_rank (n : ℕ) [NeZero n] :
    Module.finrank ℝ (LinearMap.range (boundaryDivergence n)) + 1 = n := by
  have hk := (divergenceKernelEquiv n).finrank_eq
  rw [Module.finrank_self] at hk
  simpa only [hk, Module.finrank_pi, ZMod.card] using (boundaryDivergence n).finrank_range_add_finrank_ker

/-- Evaluating the unweighted local potential at transverse cell zero removes
the constant gauge. The other transverse values remain free. -/
def localPotentialPin (n : ℕ) : (ZMod n → ℝ) →ₗ[ℝ] ℝ where
  toFun q := (q 0 + q 1) / 2
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' r q := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- After pinning a local potential value, both the boundary-voltage map and
the boundary-divergence map retain exactly `n−1` independent directions. -/
theorem slab_pinned_ranks (n : ℕ) [NeZero n] (hn : Odd n) :
    Module.finrank ℝ (LinearMap.range ((boundaryTrace n).domRestrict (localPotentialPin n).ker)) +
      1 = n ∧
    Module.finrank ℝ (LinearMap.range ((boundaryDivergence n).domRestrict
      (localPotentialPin n).ker)) + 1 = n := by
  let K := (localPotentialPin n).ker
  have onto : Function.Surjective (localPotentialPin n) := by
    intro c
    refine ⟨fun _ ↦ c, ?_⟩
    change (c + c) / 2 = c
    ring
  have dim : 1 + Module.finrank ℝ K = n := by
    have hr : (localPotentialPin n).range = ⊤ := LinearMap.range_eq_top.mpr onto
    have rank := (localPotentialPin n).finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_pi, ZMod.card] at rank
    exact rank
  have traceInj : Function.Injective ((boundaryTrace n).domRestrict K) :=
    (slab_trace_injective hn).comp Subtype.val_injective
  have divInj : Function.Injective ((boundaryDivergence n).domRestrict K) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro q hz
    have hq := divergence_kernel_const q.val hz
    have pin := LinearMap.mem_ker.mp q.property
    change (q.val 0 + q.val 1) / 2 = 0 at pin
    have atZero : q.val 0 = 0 := by linarith [hq 1]
    exact Subtype.ext (funext fun y ↦ (hq y).trans atZero)
  change Module.finrank ℝ (LinearMap.range ((boundaryTrace n).domRestrict K)) + 1 = n ∧
    Module.finrank ℝ (LinearMap.range ((boundaryDivergence n).domRestrict K)) + 1 = n
  rw [LinearMap.finrank_range_of_inj traceInj, LinearMap.finrank_range_of_inj divInj]
  omega

/-- Restoring the divergence of these particular extensions after imposing
global voltage cancellation requires at least `ny−1` independent repair images.
The coefficients and globally cancelling replacements can be chosen separately
for every input. This is a statement about a specified extension contract. -/
theorem slab_repair_budget {R : Type*} [Fintype R] [NeZero ny] (hny : Odd ny)
    (hx hy : ℝ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0)
    (repair : (R → ℝ) →ₗ[ℝ] (ZMod ny → ℝ))
    (restore : ∀ q : ZMod ny → ℝ, ∃ (ux uy ψ : Plane 9 ny) (r : R → ℝ),
      (∀ x y, voltageX hx uy ψ x y = 0) ∧ (∀ x y, voltageY hy ux ψ x y = 0) ∧
      ∀ y, boundaryDivergence ny q y = (hx * hy) * divergence hx hy ux uy 2 y + repair r y) :
    ny - 1 ≤ Module.finrank ℝ (LinearMap.range repair) := by
  have inc : LinearMap.range (boundaryDivergence ny) ≤ LinearMap.range repair := by
    rintro z ⟨q, rfl⟩
    obtain ⟨ux, uy, ψ, r, hX, hY, agreement⟩ := restore q
    refine ⟨r, funext fun y ↦ ?_⟩
    have hd := divergence_zero_of_cancellation (show Odd 9 from ⟨4, rfl⟩)
      hny hx hy hx0 hy0 ux uy ψ hX hY 2 y
    simpa only [hd, mul_zero, zero_add] using (agreement y).symm
  have h := Submodule.finrank_mono inc
  have rank := slab_divergence_rank ny
  omega

end PlanarMAC

/--
info: 'Mhd.PressureTraceRank.stacked_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stacked_rank

/--
info: 'Mhd.PressureTraceRank.le_of_represented_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_of_represented_shift

/--
info: 'Mhd.PressureTraceRank.Witness.rayleigh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.rayleigh_le

/--
info: 'Mhd.PressureTraceRank.Witness.exists_missed_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.exists_missed_mode

/--
info: 'Mhd.PressureTraceRank.Witness.spectral_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.spectral_count

/--
info: 'Mhd.PressureTraceRank.Witness.negative_inertia' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Witness.negative_inertia

/--
info: 'Mhd.PressureTraceRank.Patch.inertia_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Patch.inertia_of_diagonal

/--
info: 'Mhd.PressureTraceRank.arbitrarily_weak_injective_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arbitrarily_weak_injective_cut

/--
info: 'Mhd.PressureTraceRank.divergence_zero_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergence_zero_of_cancellation

/--
info: 'Mhd.PressureTraceRank.slab_trace_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slab_trace_rank

/--
info: 'Mhd.PressureTraceRank.slab_pinned_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slab_pinned_ranks

/--
info: 'Mhd.PressureTraceRank.slab_repair_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slab_repair_budget

end Mhd.PressureTraceRank
