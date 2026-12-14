import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact elimination of the five trace loads after local bubble elimination.
Cells are ordered coarse, lower left, lower right, upper left, upper right. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {K : Type*} [Field K] [CharZero K]

abbrev LocalQuotients (K : Type*) := Fin 5 → Fin 4 → K

private def coordinate (i : Fin 5) (j : Fin 4) : LocalQuotients K →ₗ[K] K :=
  (LinearMap.proj j : (Fin 4 → K) →ₗ[K] K).comp (LinearMap.proj i)

/-- The coherent hanging row retains the half-length factor. Each ordinary row has its
common fine-cell length divided out. The value of `ρ` for degree `p` is `2⁻ᵖ`. -/
def traceLoads (ρ : K) : LocalQuotients K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi ![
    coordinate 0 0 + (1 / 3 : K) • coordinate 0 2 +
      (ρ / 2) • (coordinate 1 0 - (1 / 3 : K) • coordinate 1 2 +
        coordinate 3 0 - (1 / 3 : K) • coordinate 3 2),
    coordinate 1 0 + (1 / 3 : K) • coordinate 1 2 + coordinate 2 0 - (1 / 3 : K) • coordinate 2 2,
    coordinate 3 0 + (1 / 3 : K) • coordinate 3 2 + coordinate 4 0 - (1 / 3 : K) • coordinate 4 2,
    -coordinate 1 1 - (1 / 3 : K) • coordinate 1 3 - coordinate 3 1 + (1 / 3 : K) • coordinate 3 3,
    -coordinate 2 1 - (1 / 3 : K) • coordinate 2 3 - coordinate 4 1 + (1 / 3 : K) • coordinate 4 3]

private def freeSlots : Fin 15 → Fin 5 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
    (2, 1), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3), (4, 2), (4, 3)]

def freeTrace : LocalQuotients K →ₗ[K] (Fin 15 → K) :=
  LinearMap.pi fun i => coordinate (freeSlots i).1 (freeSlots i).2

/-- Solve the hanging row and the four ordinary rows for five distinct pivots. -/
def liftTrace (ρ : K) : (Fin 15 → K) →ₗ[K] LocalQuotients K :=
  let u : Fin 15 → (Fin 15 → K) →ₗ[K] K := LinearMap.proj
  LinearMap.pi ![
    LinearMap.pi ![-(1 / 3 : K) • u 1 -
      (ρ / 2) • (u 3 - (1 / 3 : K) • u 5 + u 10 - (1 / 3 : K) • u 11), u 0, u 1, u 2],
    LinearMap.pi ![u 3, u 4, u 5, u 6],
    LinearMap.pi ![-u 3 - (1 / 3 : K) • u 5 + (1 / 3 : K) • u 8, u 7, u 8, u 9],
    LinearMap.pi ![u 10, -u 4 - (1 / 3 : K) • u 6 + (1 / 3 : K) • u 12, u 11, u 12],
    LinearMap.pi ![-u 10 - (1 / 3 : K) • u 11 + (1 / 3 : K) • u 13,
      -u 7 - (1 / 3 : K) • u 9 + (1 / 3 : K) • u 14, u 13, u 14]]

theorem traceLoads_liftTrace (ρ : K) (z : Fin 15 → K) : traceLoads ρ (liftTrace ρ z) = 0 := by
  ext i
  fin_cases i <;> simp [traceLoads, liftTrace, coordinate, smul_eq_mul] <;> ring

omit [CharZero K] in
theorem freeTrace_liftTrace (ρ : K) (z : Fin 15 → K) : freeTrace (liftTrace ρ z) = z := by
  ext i
  fin_cases i <;> simp [freeTrace, freeSlots, liftTrace, coordinate]

theorem liftTrace_freeTrace (ρ : K) (x : LocalQuotients K) (h : traceLoads ρ x = 0) :
    liftTrace ρ (freeTrace x) = x := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  have h₄ := congrFun h 4
  simp [traceLoads, coordinate, smul_eq_mul] at h₀ h₁ h₂ h₃ h₄
  ext i j
  fin_cases i <;> fin_cases j <;> simp [freeTrace, freeSlots, liftTrace, coordinate, smul_eq_mul]
  · linear_combination -h₀
  · linear_combination -h₁
  · linear_combination h₃
  · linear_combination -h₂
  · linear_combination h₄

/-- The trace kernel has fifteen coordinates for every half restriction coefficient. -/
def traceKernelEquiv (ρ : K) : (traceLoads ρ).ker ≃ₗ[K] (Fin 15 → K) where
  toFun x := freeTrace (x : LocalQuotients K)
  invFun z := ⟨liftTrace ρ z, traceLoads_liftTrace ρ z⟩
  left_inv x := Subtype.ext (liftTrace_freeTrace ρ x x.property)
  right_inv := freeTrace_liftTrace ρ
  map_add' x y := (freeTrace : LocalQuotients K →ₗ[K] _).map_add x y
  map_smul' c x := (freeTrace : LocalQuotients K →ₗ[K] _).map_smul c x

theorem finrank_traceKernel (ρ : K) : Module.finrank K (traceLoads ρ).ker = 15 := by
  simpa using (traceKernelEquiv ρ).finrank_eq

/-- A trace coefficient supported on the upper half detects a sign change there,
even when the lower half contributes nothing. -/
theorem upper_half_sign_control :
    let z : Fin 15 → ℚ := fun i => if i = 10 then 1 else 0
    let x := liftTrace (1 / 4 : ℚ) z
    traceLoads (1 / 4 : ℚ) x = 0 ∧ traceLoads (-1 / 4 : ℚ) x 0 = -1 / 4 := by
  dsimp only
  refine ⟨traceLoads_liftTrace _ _, ?_⟩
  decide +kernel

section Lift

variable {X : Type*} [AddCommGroup X] [Module K X]

/-- If local representatives are a right inverse for the four quotient coordinates on each
cell, the exact constrained space splits into the zero-trace kernel and the fifteen lifts. -/
def constrainedKernelEquiv (ρ : K) (trace : X →ₗ[K] LocalQuotients K)
    (lift : LocalQuotients K →ₗ[K] X) (hlift : ∀ r, trace (lift r) = r) :
    ((traceLoads ρ).comp trace).ker ≃ₗ[K] trace.ker × (Fin 15 → K) where
  toFun x := (⟨(x : X) - lift (trace x), by simp [hlift]⟩, freeTrace (trace x))
  invFun q := ⟨(q.1 : X) + lift (liftTrace ρ q.2), by
    change traceLoads ρ (trace ((q.1 : X) + lift (liftTrace ρ q.2))) = 0
    have hzero : trace q.1 = 0 := q.1.property
    rw [map_add, hzero, hlift, zero_add, traceLoads_liftTrace]⟩
  left_inv x := by
    apply Subtype.ext
    change (x : X) - lift (trace x) + lift (liftTrace ρ (freeTrace (trace x))) = x
    rw [liftTrace_freeTrace ρ _ x.property, sub_add_cancel]
  right_inv := by
    rintro ⟨u, z⟩
    have hu : trace u = 0 := u.property
    have h : trace ((u : X) + lift (liftTrace ρ z)) = liftTrace ρ z := by
      rw [map_add, hu, hlift, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (u : X) + lift (liftTrace ρ z) - lift (trace ((u : X) + lift (liftTrace ρ z))) = u
      rw [h, add_sub_cancel_right]
    · change freeTrace (trace ((u : X) + lift (liftTrace ρ z))) = z
      rw [h, freeTrace_liftTrace]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (x : X) + (y : X) - lift (trace ((x : X) + y)) =
        ((x : X) - lift (trace x)) + ((y : X) - lift (trace y))
      simp only [map_add]
      abel
    · change freeTrace (trace ((x : X) + y)) = freeTrace (trace x) + freeTrace (trace y)
      simp
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • (x : X) - lift (trace (c • (x : X))) = c • ((x : X) - lift (trace x))
      simp [smul_sub]
    · change freeTrace (trace (c • (x : X))) = c • freeTrace (trace x)
      simp

variable {H : Type*} [AddCommGroup H] [Module K H]

/-- In physical coordinates the same decomposition gives the exact domain
for a Schur test with a fifteen-column complement. -/
theorem map_constrainedKernel_eq_sup_range (ρ : K) (trace : X →ₗ[K] LocalQuotients K)
    (lift : LocalQuotients K →ₗ[K] X) (hlift : ∀ r, trace (lift r) = r) (field : X →ₗ[K] H) :
    ((traceLoads ρ).comp trace).ker.map field =
      trace.ker.map field ⊔ (field.comp (lift.comp (liftTrace ρ))).range := by
  let J := lift.comp (liftTrace ρ)
  have hJ (z : Fin 15 → K) : trace (J z) = liftTrace ρ z := hlift _
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    let z := freeTrace (trace x)
    have htz : trace (J z) = trace x := (hJ z).trans (liftTrace_freeTrace ρ _ hx)
    refine Submodule.mem_sup.mpr ⟨field (x - J z), ⟨_, ?_, rfl⟩,
      field (J z), ⟨z, rfl⟩, ?_⟩
    · change trace (x - J z) = 0
      rw [map_sub, htz, sub_self]
    · rw [← map_add, sub_add_cancel]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change traceLoads ρ (trace x) = 0
    rw [show trace x = 0 from hx, map_zero]
  · rintro _ ⟨z, rfl⟩
    refine ⟨J z, ?_, rfl⟩
    change traceLoads ρ (trace (J z)) = 0
    rw [hJ, traceLoads_liftTrace]

end Lift

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
