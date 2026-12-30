import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayPrice

/-! # Two-thirds exponent with gain in the second derivative

For a distinct active nonneutral integer array bounded by 2^h, h ≥ n,
count all regular roots where the second derivative as a map from
displacements to operators has relative gain 2⁻ᴷ. The bound is
2^(2⌈n/3⌉ + 6K + ⌈log₂ h⌉ + 4⌈log₂ n⌉ + O(1)). It does not require
a lower bound on the first derivative or a condition on the leading
quadratic on the unit sphere. The constant is absolute.

This improves the earlier three-quarter exponent for this population
when K and log h are sublinear. The known height bound on general
maximizers does not guarantee that regime. The remaining loss is
exponential even there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayRate

open Electrostatics Conditioned LiftInteger BranchSpectrum BranchCuspBounds
open BranchFlatRay BranchFlatRayPrice Finset

set_option autoImplicit false
noncomputable section

variable {n h K M L : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ}
variable {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {C : ℝ}
variable {T : Finset Space} {S : Set Space}

omit [NeZero n] in
theorem strong (live : ∃ i, q i ≠ 0) (yes : SlopeResolved p q L x) :
    ¬ Flat p q x (L+2) := by
  let e : Space := EuclideanSpace.single 0 1
  have unit : ‖e‖ = 1 := by simp [e]
  let A := fderiv ℝ (field p q) x
  have bound := (yes.gain e).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm e) (by positivity))
  rw [unit,mul_one,mul_one] at bound
  intro bad
  change (2:ℝ)^(L+2) * ‖A‖ ≤ 2 * slope p q x at bad
  rw [pow_add] at bad
  linarith only [bound,bad,slope_pos live yes.root.1]

omit [NeZero n] in
theorem tail (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges u) x)
    (no : ∀ x ∈ T, ¬ SlopeResolved (sites a) (charges u) (2^third n + 6*n + 19) x) :
    T.card ≤ h * 2^HeightCube.scale n / 2^third n := by
  have bound := HeightQuantile.unresolved data live (S := (T : Set Space)) reg no
  rw [Set.encard_coe_eq_coe_finsetCard,← Nat.cast_mul,ENat.coe_le_coe] at bound
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr bound

theorem count (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges u) x)
    (ctrl : ∀ x ∈ T, Control (sites a) (charges u) x M C)
    (scale : 4 * 2^K * C ≤ 2^M)
    (gain : ∀ x ∈ T, SecondGain (sites a) (charges u) x K) :
    T.card ≤ 2^price n h M K := by
  classical
  let keep := SlopeResolved (sites a) (charges u) (2^third n + 6*n + 19)
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  have pos := NeZero.pos n
  have hi := BranchFlatRayCover.count (T := T.filter keep) data inj all nz
    (fun x hx => reg x (mem_filter.mp hx).1)
    (fun x hx => ctrl x (mem_filter.mp hx).1) scale
    (fun x hx => gain x (mem_filter.mp hx).1)
    (fun x hx => strong (HeightFloor.active live) (mem_filter.mp hx).2)
    (many pos h M K) (pay n h M K)
  have low := tail data live (T := T.filter fun x => ¬ keep x)
    (fun x hx => reg x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := T) keep]
  exact (Nat.add_le_add hi low).trans (combine pos h M K)

theorem encard (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges u) x)
    (ctrl : ∀ x ∈ S, Control (sites a) (charges u) x M C)
    (scale : 4 * 2^K * C ≤ 2^M)
    (gain : ∀ x ∈ S, SecondGain (sites a) (charges u) x K) :
    S.encard ≤ 2^price n h M K := by
  have fin := HeightTail.finite reg
  rw [fin.encard_eq_coe_toFinset_card,← Nat.cast_ofNat (n := 2),← Nat.cast_pow,ENat.coe_le_coe]
  exact count data inj all nz (fun x hx => reg x (fin.mem_toFinset.mp hx))
    (fun x hx => ctrl x (fin.mem_toFinset.mp hx)) scale
    (fun x hx => gain x (fin.mem_toFinset.mp hx))

/-- A single additive constant in the exponent works for all arrays and thresholds. -/
theorem uniform : ∃ A : ℕ, ∀ {n h K : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ}
    {u : Fin n → ℤ} {S : Set Space}, HeightData.Data a u h →
    Function.Injective (sites a) → (∀ i, charges u i ≠ 0) → (∑ i, charges u i) ≠ 0 →
    (∀ x ∈ S, Nondegenerate (sites a) (charges u) x) →
    (∀ x ∈ S, SecondGain (sites a) (charges u) x K) →
    S.encard ≤ 2^(2*third n + 4*Nat.clog 2 n + Nat.clog 2 h + 6*K + A) := by
  obtain ⟨C,ctrl⟩ := BranchCuspBounds.uniform
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (4*C) (by norm_num : (1:ℝ) < 2)
  refine ⟨3*d + 183,?_⟩
  intro n h K _ a u S data inj all nz reg gain
  have paid : 4 * 2^K * C ≤ 2^(K+d) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_left hd.le (by positivity : (0:ℝ) ≤ 2^K)]
  have high := encard data inj all nz (S := S) reg
    (fun _ hx => ctrl ⟨0,all 0⟩ (reg _ hx).1.1 (K+d)) paid gain
  have e : price n h (K+d) K =
      2*third n + 4*Nat.clog 2 n + Nat.clog 2 h + 6*K + (3*d+183) := by unfold price; omega
  rw [e] at high
  exact high

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayRate
