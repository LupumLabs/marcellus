import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBranch
import Max.Hypotheses.PolyMax.Scratch.Resolution.Barrier

/-! # The late tail of unresolved roots

At level j call a root crowded if another root has the same small-field
component. Count all such roots, including both ends of every collision.
At integer bit height h ≤ 2^b their population is at most 2^k whenever
j+k ≥ b+7n+38 and the elementary precision cutoff holds. In particular
the terminal level b+7n+38 has no collisions. No weight, branching rule
or downstream refinement hypothesis is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCrowd

open Electrostatics Conditioned LiftInteger BranchCount Component Set

set_option autoImplicit false
noncomputable section

variable {n h b j k L : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {p : Fin n → Space} {r : Fin n → ℝ} {x : Space}

def label (p : Fin n → Space) (r : Fin n → ℝ) (j : ℕ) :=
  connectedComponentIn (smallField p r (tau j))

def crowded (p : Fin n → Space) (r : Fin n → ℝ) (j : ℕ) :=
  {x | Equilibrium p r x ∧ ∃ y, Equilibrium p r y ∧ y ≠ x ∧ label p r j x = label p r j y}

theorem separate (cap : (crowded p r j).encard ≤ 1) :
    InjOn (label p r j) (roots p r) := by
  intro x hx y hy eq
  by_contra ne
  exact ne (encard_le_one_iff.mp cap x y ⟨hx, y, hy, Ne.symm ne, eq⟩ ⟨hy, x, hx, ne, eq.symm⟩)

theorem count (live : ∃ i, r i ≠ 0) (p : Fin n → Space) (j : ℕ) :
    (roots p r).encard ≤ (family p (roots p r) r j).encard + (crowded p r j).encard := by
  let U := roots p r \ crowded p r j
  have one : InjOn (label p r j) U := by
    intro x hx y hy eq
    by_contra ne
    exact hx.2 ⟨hx.1, y, hy.1, Ne.symm ne, eq⟩
  have map : MapsTo (label p r j) U (family p (roots p r) r j) :=
    fun x hx => ⟨x, ⟨hx.1, root_core live hx.1⟩, rfl⟩
  have sub : roots p r ⊆ U ∪ crowded p r j := by
    intro x hx
    exact (em (x ∈ crowded p r j)).elim Or.inr (fun h => .inl ⟨hx, h⟩)
  exact (encard_le_encard sub).trans ((encard_union_le ..).trans
    (add_le_add_left (encard_le_encard_of_injOn map one) _))

theorem small (live : ∃ i, r i ≠ 0) (hx : x ∈ crowded p r j)
    (fine : 2 * L + 31 ≤ 2 ^ j) :
    (2:ℝ) ^ L * |LiftProject.relative p r x| < 1 := by
  obtain ⟨root, y, other, ne, eq⟩ := hx
  by_contra! low
  have same : y ∈ label p r j x := by
    rw [eq]
    exact mem_connectedComponentIn (Barrier.root_mem live other (positive _))
  exact ne (Barrier.isolated (BarrierGain.resolved root live low) live (positive _)
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) same other)

theorem budget (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (fine : 24 * n + 168 ≤ 2 ^ j) :
    (crowded (sites a) (charges q) j).encard * (2:ℕ∞) ^ j ≤
      ((4 * HeightTail.allowance n h : ℕ) : ℕ∞) := by
  obtain ⟨low, eq⟩ := HeightBranch.fine_cost fine
  have le := HeightTail.population H live (s := crowded (sites a) (charges q) j)
    (L := 2 ^ (j - 2)) (fun x hx => reg x hx.1)
    (fun _ hx => (small (HeightFloor.active live) hx (by omega)).le)
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, eq, Nat.cast_mul, ← mul_assoc,
    mul_comm 4 (HeightTail.allowance n h), Nat.cast_mul]
  exact mul_le_mul_left le _

private theorem cancel {A : ℕ∞} {c : ℕ} (cap : A * (2:ℕ∞)^j ≤ c)
    (upper : c ≤ 2^(k+j)) : A ≤ (2:ℕ∞)^k := by
  have le := cap.trans (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add] at le
  have fin : (2:ℕ∞)^j ≠ ⊤ := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
    exact ENat.coe_ne_top _
  exact (ENat.mul_le_mul_right_iff (by positivity : (2:ℕ∞)^j ≠ 0) fin).mp le

theorem tail (H : HeightData.Data a q h) (size : h ≤ 2^b) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (fine : 24 * n + 168 ≤ 2 ^ j) (late : b + 7*n + 38 ≤ k + j) :
    (crowded (sites a) (charges q) j).encard ≤ (2:ℕ∞)^k := by
  have upper := (HeightBranch.exponent H size).trans (Nat.pow_le_pow_right (by decide) late)
  exact cancel (budget H live reg fine) upper

omit [NeZero n] in
theorem fine (le : n + 8 ≤ j) : 24 * n + 168 ≤ 2 ^ j := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) le)
  rw [pow_add]
  have := @Nat.lt_two_pow_self n
  omega

theorem terminal (H : HeightData.Data a q h) (size : h ≤ 2^b) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (late : b + 7*n + 38 ≤ j) :
    InjOn (label (sites a) (charges q) j) (roots (sites a) (charges q)) := by
  apply separate
  simpa using tail H size live reg (fine (by omega : n + 8 ≤ j)) (k := 0) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCrowd
