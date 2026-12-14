import Max.Arithmetic.DirectedRedistributionBarrier
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Relation

/-!
# Registering a primitive directed redistribution period

Strongly connected positive support forces all integer null vectors to be
proportional to a positive period. A checked integer Bézout row makes the
coefficient integral and supplies a period registration for subsequent receipts.
-/
namespace Max.DirectedRedistribution.Network

open Finset
open scoped BigOperators

set_option autoImplicit false

variable {V : Type*}

/-- A support edge carries a strictly positive outgoing quantity. -/
def StrongSupport (G : Network V) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun i j => 0 < G.amount i j) u v

variable [Fintype V]

private theorem lap_compare (G : Network V) (f g : V → ℤ) (a b : ℤ) (v : V) :
    G.laplacian (fun u => a * f u - b * g u) v =
      a * G.laplacian f v - b * G.laplacian g v := by
  have incoming : (∑ u, (G.amount u v : ℤ) * (a * f u - b * g u)) =
      a * (∑ u, (G.amount u v : ℤ) * f u) - b * (∑ u, (G.amount u v : ℤ) * g u) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    ring
  simp only [laplacian, incoming]
  ring

/-- A zero of a nonnegative null vector propagates to every incoming neighbor. -/
private theorem predecessor_zero (G : Network V) (f : V → ℤ) (nonnegative : ∀ i, 0 ≤ f i)
    (kernel : G.laplacian f = 0) {u v : V}
    (edge : 0 < G.amount u v) (zero : f v = 0) : f u = 0 := by
  have sum_zero : (∑ i, (G.amount i v : ℤ) * f i) = 0 := by
    have h := congrFun kernel v
    simpa [laplacian, zero] using h
  have term := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (Int.natCast_nonneg (G.amount i v)) (nonnegative i))).mp sum_zero u (mem_univ _)
  exact (mul_eq_zero.mp term).resolve_left (by exact_mod_cast edge.ne')

/-- The ratios of an integer null vector to a positive null vector are constant
on strongly connected support. Cross multiplication gives the integral identity. -/
theorem kernel_cross_products (G : Network V) (strong : G.StrongSupport) (p : V → ℕ)
    (positive : ∀ i, 0 < p i) (period : G.laplacian (fun i => (p i : ℤ)) = 0)
    (z : V → ℤ) (kernel : G.laplacian z = 0) (u v : V) :
    z u * p v = z v * p u := by
  classical
  letI : Nonempty V := ⟨u⟩
  let ratio (i : V) := (z i : ℚ) / (p i : ℚ)
  obtain ⟨m, _, maximum⟩ := univ.exists_max_image ratio univ_nonempty
  let diff (i : V) : ℤ := z m * p i - (p m : ℤ) * z i
  have nonnegative (i : V) : 0 ≤ diff i := by
    have bound := maximum i (mem_univ i)
    have hpq (j : V) : (0 : ℚ) < p j := by exact_mod_cast positive j
    have cross := (div_le_div_iff₀ (hpq i) (hpq m)).mp bound
    have intCross : z i * (p m : ℤ) ≤ z m * (p i : ℤ) := by exact_mod_cast cross
    change 0 ≤ z m * p i - (p m : ℤ) * z i
    rw [mul_comm (p m : ℤ)]
    exact sub_nonneg.mpr intCross
  have diffKernel : G.laplacian diff = 0 := by
    funext i
    change G.laplacian (fun j => z m * (p j : ℤ) - (p m : ℤ) * z j) i = 0
    rw [lap_compare, congrFun period i, congrFun kernel i]
    simp
  have atMaximum : diff m = 0 := by simp [diff, mul_comm]
  have anchored (i : V) : z i * p m = z m * p i := by
    have path := strong i m
    have all_zero : diff i = 0 := by
      induction path using Relation.ReflTransGen.head_induction_on with
      | refl => exact atMaximum
      | head edge _ ih => exact predecessor_zero G diff nonnegative diffKernel edge ih
    have eq := sub_eq_zero.mp all_zero
    exact (mul_comm _ _).trans eq.symm
  apply mul_right_cancel₀ (by exact_mod_cast (positive m).ne' : (p m : ℤ) ≠ 0)
  calc
    z u * p v * p m = (z u * p m) * p v := by ring
    _ = (z v * p m) * p u := by rw [anchored u, anchored v]; ring
    _ = z v * p u * p m := by ring

/-- The Bézout combination of the null entries is their common integral
coefficient relative to the supplied primitive period. -/
theorem kernel_eq_bezout_multiple (G : Network V) (strong : G.StrongSupport)
    (p : V → ℕ) (b : V → ℤ) (positive : ∀ i, 0 < p i)
    (period : G.laplacian (fun i => (p i : ℤ)) = 0) (bezout : ∑ i, b i * (p i : ℤ) = 1)
    (z : V → ℤ) (kernel : G.laplacian z = 0) (v : V) :
    z v = (∑ i, b i * z i) * p v := by
  calc
    z v = (∑ i, b i * (p i : ℤ)) * z v := by rw [bezout, one_mul]
    _ = ∑ i, b i * (z v * p i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i, b i * (z i * p v) := by
      apply sum_congr rfl
      intro i _
      rw [G.kernel_cross_products strong p positive period z kernel v i]
    _ = (∑ i, b i * z i) * p v := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring

/-- Register a positive primitive period by its balance and integer Bézout
identity, relative to the authenticated support of this network. -/
def periodRegistrationOfBezout (G : Network V) (strong : G.StrongSupport)
    (p : V → ℕ) (b : V → ℤ) (positive : ∀ i, 0 < p i)
    (period : G.laplacian (fun i => (p i : ℤ)) = 0) (bezout : ∑ i, b i * (p i : ℤ) = 1) :
    G.PeriodRegistration where
  period := p
  positive := positive
  laplacian_zero := period
  generates := fun z kernel => ⟨∑ i, b i * z i, G.kernel_eq_bezout_multiple strong p b positive period bezout z kernel⟩

/-- Validate all numerical period evidence and return a registration bound to
the graph. Positive support connectivity is supplied by the caller. -/
def validatePeriod {n : ℕ} (G : Network (Fin n)) (strong : G.StrongSupport)
    (p : Fin n → ℕ) (b : Fin n → ℤ) : Option G.PeriodRegistration :=
  if good : (∀ v, 0 < p v) ∧ (∀ v, G.laplacian (fun i => (p i : ℤ)) v = 0) ∧
      (∑ i, b i * (p i : ℤ)) = 1 then
    some (G.periodRegistrationOfBezout strong p b good.1 (funext good.2.1) good.2.2)
  else none

theorem validatePeriod_isSome_iff {n : ℕ} (G : Network (Fin n)) (strong : G.StrongSupport)
    (p : Fin n → ℕ) (b : Fin n → ℤ) :
    (G.validatePeriod strong p b).isSome = true ↔
      (∀ v, 0 < p v) ∧ G.laplacian (fun v => (p v : ℤ)) = 0 ∧ (∑ v, b v * (p v : ℤ)) = 1 := by
  rw [validatePeriod]
  split
  · next yes => simp only [Option.isSome_some, true_iff]; exact ⟨yes.1, funext yes.2.1, yes.2.2⟩
  · next no =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun ⟨pos, kernel, bezout⟩ => no ⟨pos, fun v => congrFun kernel v, bezout⟩

theorem validatePeriod_bound {n : ℕ} (G : Network (Fin n)) (strong : G.StrongSupport)
    (p : Fin n → ℕ) (b : Fin n → ℤ) {P : G.PeriodRegistration}
    (valid : G.validatePeriod strong p b = some P) : P.period = p := by
  unfold validatePeriod at valid
  split at valid
  · cases valid
    rfl
  · contradiction

/-- Scaling every entry by a natural factor greater than one prevents any
integer Bézout row from certifying the period. -/
theorem validatePeriod_reject_scaled {n : ℕ} (G : Network (Fin n)) (strong : G.StrongSupport)
    (p : Fin n → ℕ) (b : Fin n → ℤ) (d : ℕ) (proper : 1 < d) :
    G.validatePeriod strong (fun i => d * p i) b = none := by
  unfold validatePeriod
  split
  · next good =>
      exfalso
      have divides : (d : ℤ) ∣ ∑ i, b i * ((d * p i : ℕ) : ℤ) := by
        apply dvd_sum
        intro i _
        refine ⟨b i * p i, ?_⟩
        push_cast
        ring
      rw [good.2.2] at divides
      have small := Int.le_of_dvd (by decide : (0 : ℤ) < 1) divides
      omega
  · rfl

namespace PeriodControls
open BarrierControls

private theorem spentStrong : spentNetwork.StrongSupport := by
  intro u v
  fin_cases u <;> fin_cases v <;>
    first | exact .refl | exact Relation.ReflTransGen.single (by decide +kernel)

private def registeredSpent : spentNetwork.PeriodRegistration :=
  (spentNetwork.validatePeriod spentStrong ![5, 3] ![-1, 2]).get (by decide +kernel)

/-- The computed registration feeds the negative transfer checker. Using the
all-ones vector fails the kernel equation despite its explicit Bézout identity. -/
theorem validator_feeds_barrier :
    (spentNetwork.validatePeriod spentStrong ![5, 3] ![-1, 2]).isSome = true ∧
    registeredSpent.period = ![5, 3] ∧
    spentNetwork.checkBarrier registeredSpent spentStart spentTarget spentReserve
      spentReduced spentRemainder = true ∧
    (spentNetwork.validatePeriod spentStrong ![1, 1] ![1, 0]).isNone = true ∧
    spentNetwork.checkBarrier registeredSpent 0 0 0 registeredSpent.period registeredSpent.period = false := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, spentNetwork.checkBarrier_whole_period ..⟩

/-- Doubling the period preserves positivity and balance. Every integer Bézout
row is refused. -/
theorem doubled_period_control :
    (∀ v, 0 < (![10, 6] : Fin 2 → ℕ) v) ∧
    spentNetwork.laplacian (fun v => ((![10, 6] : Fin 2 → ℕ) v : ℤ)) = 0 ∧
    ∀ b : Fin 2 → ℤ, spentNetwork.validatePeriod spentStrong ![10, 6] b = none := by
  refine ⟨by decide +kernel, by decide +kernel, fun b => ?_⟩
  have eq : (![10, 6] : Fin 2 → ℕ) = fun i => 2 * (![5, 3] : Fin 2 → ℕ) i := by decide +kernel
  rw [eq]
  exact spentNetwork.validatePeriod_reject_scaled spentStrong _ b 2 (by decide)

private def separated : Network (Fin 4) where
  amount := ![![0,1,0,0], ![1,0,0,0], ![0,0,0,1], ![0,0,1,0]]
  loopless := by decide +kernel

/-- Two disjoint directed two-cycles have positive degree everywhere and pass
the numerical tests for the all-ones vector. Their integer kernel contains
independent vectors on the two components. -/
theorem disconnected_support_control :
    (∀ v, separated.degree v = 1) ∧ separated.laplacian (fun _ => 1) = 0 ∧
    (∑ i, (![1, 0, 0, 0] : Fin 4 → ℤ) i * (1 : ℤ)) = 1 ∧
    ¬separated.StrongSupport ∧ ¬Nonempty separated.PeriodRegistration := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro connected
    have preserves : ∀ u v : Fin 4, 0 < separated.amount u v → (u.val < 2 ↔ v.val < 2) := by
      decide +kernel
    have invariant {a b : Fin 4}
        (path : Relation.ReflTransGen (fun i j => 0 < separated.amount i j) a b) :
        a.val < 2 ↔ b.val < 2 := by
      induction path with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (preserves _ _ edge)
    exact (by decide : ¬(2 : Fin 4).val < 2) ((invariant (connected 0 2)).mp (by decide))
  · rintro ⟨P⟩
    let z : Fin 4 → ℤ := ![1, 1, 0, 0]
    have zero : separated.laplacian z = 0 := by decide +kernel
    obtain ⟨k, hk⟩ := P.generates z zero
    have h0 : (1 : ℤ) = k * P.period 0 := hk 0
    have h2 : (0 : ℤ) = k * P.period 2 := hk 2
    have zk := (mul_eq_zero.mp h2.symm).resolve_right
      (show (P.period 2 : ℤ) ≠ 0 by exact_mod_cast (P.positive 2).ne')
    simp [zk] at h0

end PeriodControls

end Max.DirectedRedistribution.Network
