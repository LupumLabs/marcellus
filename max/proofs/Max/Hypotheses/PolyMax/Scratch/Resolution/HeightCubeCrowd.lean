import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCrowd

/-! # Joint crowding on the physical sign sheets

Sum the populations of all unresolved components, with one contribution
per root and per signing. A root is unresolved if any different root on
its sheet shares its component. The same root on multiple sheets still
contributes separately. Every late doubling halves the common upper bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCubeCrowd

open Electrostatics LiftInteger HeightCrowd Set

set_option autoImplicit false
noncomputable section

variable {n h b j k : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}

def Regular (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) :=
  ∀ s x, Equilibrium (sites a) (Sheet.charges (charges q) s) x →
    Nondegenerate (sites a) (Sheet.charges (charges q) s) x

def population (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (j : ℕ) :=
  ∑ s, (crowded (sites a) (Sheet.charges (charges q) s) j).encard

def pairs (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (j : ℕ) :=
  {z : HeightLabels.Label n | z.2 ∈ crowded (sites a) (Sheet.charges (charges q) z.1) j}

theorem sum (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (j : ℕ) :
    (pairs a q j).encard = population a q j := by
  let C (s) := crowded (sites a) (Sheet.charges (charges q) s) j
  let U (s) := Prod.mk s '' C s
  have eq : pairs a q j = ⋃ s, U s := by
    ext ⟨s,x⟩
    constructor
    · exact fun hx => mem_iUnion.mpr ⟨s, x, hx, rfl⟩
    intro hx
    obtain ⟨t,y,hy,he⟩ := mem_iUnion.mp hx
    cases he
    exact hy
  have disj : Pairwise fun s t => Disjoint (U s) (U t) := by
    intro s t h
    apply disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    exact h (congrArg Prod.fst e.symm)
  rw [eq, encard_iUnion_of_finite disj, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro s _
  have inj : Function.Injective (Prod.mk s : Space → HeightLabels.Label n) :=
    fun _ _ e => congrArg Prod.snd e
  exact inj.encard_image (C s)

theorem sheet (s : Sheet.Signs n) :
    (crowded (sites a) (Sheet.charges (charges q) s) j).encard ≤ population a q j :=
  Finset.single_le_sum (f := fun t =>
    (crowded (sites a) (Sheet.charges (charges q) t) j).encard)
    (fun _ _ => bot_le) (Finset.mem_univ s)

theorem budget (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0) (reg : Regular a q)
    (fine : 24 * n + 168 ≤ 2 ^ j) :
    population a q j * (2:ℕ∞)^j ≤ ((h * 2 ^ (HeightCube.scale n + 2) : ℕ) : ℕ∞) := by
  obtain ⟨low, eq⟩ := HeightBranch.fine_cost fine
  have le := HeightCube.population H live (S := pairs a q j) (L := 2^(j-2))
    (fun z hz => reg z.1 z.2 hz.1)
    (fun z hz => (small (LiftNormalizer.active live z.1) (x := z.2) (j := j)
      hz (by omega)).le)
  rw [sum] at le
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, eq, pow_add, ← mul_assoc, Nat.cast_mul,
    ← mul_assoc, Nat.cast_mul _ (2 ^ 2)]
  exact mul_le_mul_left le _

omit [NeZero n] in
theorem fine (le : Nat.clog 2 n + 8 ≤ j) : 24 * n + 168 ≤ 2 ^ j := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) le)
  rw [pow_add]
  have := Nat.le_pow_clog (by decide : 1 < 2) n
  have := Nat.two_pow_pos (Nat.clog 2 n)
  omega

theorem tail (H : HeightData.Data a q h) (size : h ≤ 2^b) (live : ∃ i, q i ≠ 0)
    (reg : Regular a q) (bits : Nat.clog 2 n + 8 ≤ j)
    (late : b + HeightCube.scale n + 2 ≤ k + j) :
    population a q j ≤ (2:ℕ∞)^k := by
  have upper : h * 2 ^ (HeightCube.scale n + 2) ≤ 2 ^ (k+j) := by
    refine (Nat.mul_le_mul_right _ size).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := (budget H live reg (fine bits)).trans (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add] at le
  have fin : (2:ℕ∞)^j ≠ ⊤ := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
    exact ENat.coe_ne_top _
  exact (ENat.mul_le_mul_right_iff (by positivity : (2:ℕ∞)^j ≠ 0) fin).mp le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCubeCrowd
