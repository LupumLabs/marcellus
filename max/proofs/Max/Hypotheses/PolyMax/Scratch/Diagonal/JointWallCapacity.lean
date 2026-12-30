import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallWindow

/-! # A direct bound on distinct roots certified by the moment windows

Each root picks one center. A root fitting multiple centers is
charged only once. Centers can even have different orders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCapacity

open Electrostatics JointWallWindow RayPruneReservoirWindow RayPruneReservoirCover
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n k t N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Fin t → Space} {z : Fin k → Space}

theorem varying {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → Space}
    {a : κ → Space} {r : κ → ℕ} (active : ∃ i, q i ≠ 0) (inj : Function.Injective w)
    (reg : ∀ i, Nondegenerate p q (w i))
    (ok : ∀ i, ∃ j L η, Fits p q (a j) (w i) (r j) L η) :
    Fintype.card ι ≤ ∑ j, 2*(r j + 1)^3 := by
  choose f good using ok
  let T (j) := Finset.univ.filter fun i => f i = j
  have eq : ∑ j, (T j).card = Fintype.card ι := by
    simpa [T] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f
  rw [← eq]
  apply Finset.sum_le_sum
  intro j _
  rw [← Fintype.card_coe]
  refine single (c := a j) active (inj.comp Subtype.val_injective) (fun i => reg i.val) ?_
  intro i
  have h := good i.val
  rw [(Finset.mem_filter.mp i.property).2] at h
  exact h

theorem multiple (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i)) :
    k ≤ t * (2*(N+1)^3) := by
  simpa using varying (a := c) (r := fun _ => N) active inj reg ok

/-- K229, including a smaller bound than the proposed one. -/
theorem direct : Direct := by
  intro n k N _ p q c z active inj reg ok
  have h := multiple active inj reg ok
  rw [one_mul] at h
  apply h.trans
  calc
    _ ≤ 2^3 * (N+1)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (2*(N+1))^3 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem ratio (t N : ℕ) : 2 * (t * (2*(N+1)^3)) ≤ 3 * fee t N := by
  have h : 8*(N+1)^3 ≤ (2*N+3)*(2*N+4)*(2*N+5) + 6 := by
    rw [show (2*N+3)*(2*N+4)*(2*N+5)+6 =
      8*(N+1)^3 + 24*N^2 + 70*N + 58 by ring]
    omega
  have le := Nat.mul_le_mul_left t h
  rw [show t * (8*(N+1)^3) = 4 * (t * (2*(N+1)^3)) by ring] at le
  have := formula t N
  omega

theorem linear (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i))
    (small : 4 * fee t N ≤ 3 * n) : 8*k ≤ 9*n := by
  have := multiple active inj reg ok
  have := ratio t N
  omega

theorem finite {T : Finset Space} (active : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (ok : ∀ x ∈ T, Covered p q c N x) :
    T.card ≤ t * (2*(N+1)^3) := by
  simpa using varying (a := c) (r := fun _ => N) (w := fun x : T => x.val)
    active Subtype.val_injective (fun x => reg _ x.property) (fun x => ok _ x.property)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCapacity
