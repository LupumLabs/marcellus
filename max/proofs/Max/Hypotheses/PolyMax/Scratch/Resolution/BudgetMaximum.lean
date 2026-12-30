import Max.Hypotheses.PolyMax.Scratch.Resolution.Budget
import Max.Hypotheses.PolyMax.Scratch.Resolution.Precision

/-! # A weighted branching budget for the extremal count

At each positive size there is a bounded regular integer representative
attaining the exact maximum. For any such representative, separation
and the initial count give an upper bound C n (1024 n² + 1)^(2r) in
terms of its occupied rank r. All claims concern one actual array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetMaximum

open Electrostatics Challenge Component Budget Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

/-- A bounded integer array attaining the physical maximum with all roots regular. -/
structure Model (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) : Prop where
  injective : Function.Injective a
  live : ∀ i, u i ≠ 0
  mass : (∑ i, u i) ≠ 0
  regular : ∀ x, Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x →
    Nondegenerate (latticeSite ∘ a) (fun i => (u i : ℝ)) x
  small : ∀ i, (u i).natAbs ≤ Chamber.budget n
  box : ∀ i k, (a i k).natAbs ≤ Chamber.budget n
  record : {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x}.encard = maxCount n

theorem exists_model (hn : 0 < n) : ∃ u a, Model (n := n) u a := by
  obtain ⟨u,a,inj,nz,mass,reg,small,box,eq,_⟩ := Precision.bounded n hn
  exact ⟨u,a,inj,nz,mass,fun x hx => Challenge.mem_nondegenerate_iff.mp
    ⟨Challenge.mem_iff.mpr hx,reg x (Challenge.mem_iff.mpr hx)⟩,small,box,eq⟩

variable [NeZero n]

theorem live (h : Model u a) : ∃ i, (u i : ℝ) ≠ 0 :=
  ⟨0,Int.cast_ne_zero.mpr (h.live _)⟩

/-- The rank of the occupied forest at the common terminal depth. -/
def rank (h : Model u a) :=
  occupied (latticeSite ∘ a) (live h) (Precision.depth n)

theorem separated (h : Model u a) :
    InjOn (connectedComponentIn (smallField (latticeSite ∘ a)
      (fun i => (u i : ℝ)) (tau (Precision.depth n))))
      {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x} :=
  Precision.integer (NeZero.pos n) ⟨0,h.live _⟩ h.small h.box h.regular

/-- The cost of a unit of rank in bits. -/
def bits (n : ℕ) := 2 * Nat.clog 2 (Precision.depth n + 1)

/-- Every such extremizer obeys the weighted bound, with no arity estimate. -/
theorem universal :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}
      (h : Model u a), maxCount n ≤ C*n * ((Precision.depth n + 1)^2)^rank h := by
  obtain ⟨C,bd⟩ := weighted
  refine ⟨C,?_⟩
  intro n _ u a h
  have le := bd (latticeSite ∘ a) (live h) _ (Precision.depth n) (Subset.refl _) (separated h)
  rw [h.record,ENat.coe_le_coe] at le
  exact le

theorem binary :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}
      (h : Model u a), maxCount n ≤ C*n * 2^(bits n * rank h) := by
  obtain ⟨C,bd⟩ := universal
  refine ⟨C,?_⟩
  intro n _ u a h
  apply (bd h).trans
  apply Nat.mul_le_mul_left
  rw [bits,pow_mul,mul_comm 2 (Nat.clog _ _),pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl) _) _

theorem maximum :
    ∃ C : ℕ, ∀ (n : ℕ) (hn : 0 < n),
      letI : NeZero n := ⟨hn.ne'⟩
      ∃ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) (h : Model u a),
        maxCount n ≤ C*n * (1024*n^2 + 1)^(2 * rank h) := by
  obtain ⟨C,bd⟩ := universal
  refine ⟨C,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,a,h⟩ := exists_model hn
  refine ⟨u,a,h,?_⟩
  rw [pow_mul]
  exact bd h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetMaximum
