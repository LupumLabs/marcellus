import Max.Hypotheses.PolyMax.Scratch.Resolution.Barrier
import Max.Hypotheses.PolyMax.Scratch.Resolution.BarrierGain
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBudget
import Max.Hypotheses.PolyMax.Challenge.Height

/-! # Terminal scale for an actual maximizing array

For an arbitrary signed integer configuration of height ≤ 2^(2^s),
every regular equilibrium is alone among all equilibria in its component
after s + 100 n² doublings. The challenge representative therefore gives
a single array attaining the maximum with separation at depth 1024 n².
No extremum of a sum over other signings is used here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Precision

open Challenge Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

def depth (n : ℕ) : ℕ := 1024 * n ^ 2

variable {n s j : ℕ} {q : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

theorem data (small : ∀ i, (q i).natAbs ≤ 2 ^ (2 ^ s))
    (box : ∀ i k, (a i k).natAbs ≤ 2 ^ (2 ^ s)) :
    HeightData.Data a q (2 ^ (s + n)) := by
  have bd : 2 ^ (2 ^ s) ≤ 2 ^ (2 ^ (s + n)) := Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  exact ⟨by positivity, HeightBudget.labels _ _, fun i k => (box i k).trans bd,
    fun i => (small i).trans bd⟩

theorem isolated [NeZero n] (hn : 0 < n) (le : s + 100 * n ^ 2 ≤ j)
    (live : ∃ i, q i ≠ 0) (small : ∀ i, (q i).natAbs ≤ 2 ^ (2 ^ s))
    (box : ∀ i k, (a i k).natAbs ≤ 2 ^ (2 ^ s)) {x y : Space}
    (reg : Nondegenerate (latticeSite ∘ a) (fun i => (q i : ℝ)) x)
    (same : y ∈ connectedComponentIn (smallField (latticeSite ∘ a) (fun i => (q i : ℝ))
      ((2 : ℝ) ^ (2 ^ j : ℕ))⁻¹) x)
    (hy : Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) y) : y = x := by
  have fine : ((2 : ℝ) ^ (2 ^ j : ℕ))⁻¹ ≤ ((2 : ℝ) ^ (2 ^ (s + 100 * n ^ 2) : ℕ))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by decide) le))
  have active := HeightFloor.active live
  have gain := BarrierGain.resolved reg.1 active (HeightFloor.lower (data small box) live reg)
  exact Barrier.isolated gain active (by positivity) (fine.trans (HeightBudget.floor hn s)) same hy

theorem general [NeZero n] (hn : 0 < n) (le : s + 100 * n ^ 2 ≤ j)
    (live : ∃ i, q i ≠ 0) (small : ∀ i, (q i).natAbs ≤ 2 ^ (2 ^ s))
    (box : ∀ i k, (a i k).natAbs ≤ 2 ^ (2 ^ s))
    (reg : ∀ x, Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x →
      Nondegenerate (latticeSite ∘ a) (fun i => (q i : ℝ)) x) :
    InjOn (connectedComponentIn (smallField (latticeSite ∘ a) (fun i => (q i : ℝ))
      ((2 : ℝ) ^ (2 ^ j : ℕ))⁻¹)) {x | Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x} := by
  intro x hx y hy eq
  apply Eq.symm
  apply isolated hn le live small box (reg x hx) _ hy
  rw [eq]
  exact mem_connectedComponentIn (Barrier.root_mem (HeightFloor.active live) hy (by positivity))

theorem integer [NeZero n] (hn : 0 < n) (live : ∃ i, q i ≠ 0)
    (small : ∀ i, (q i).natAbs ≤ Chamber.budget n)
    (box : ∀ i k, (a i k).natAbs ≤ Chamber.budget n)
    (reg : ∀ x, Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x →
      Nondegenerate (latticeSite ∘ a) (fun i => (q i : ℝ)) x) :
    InjOn (connectedComponentIn (smallField (latticeSite ∘ a) (fun i => (q i : ℝ))
      ((2 : ℝ) ^ (2 ^ depth n : ℕ))⁻¹))
      {x | Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x} :=
  general (s := 500 * n ^ 2) hn (by unfold depth; omega) live
    (fun i => (small i).trans (Chamber.budget_quadratic hn))
    (fun i k => (box i k).trans (Chamber.budget_quadratic hn)) reg

theorem bounded (n : ℕ) (hn : 0 < n) :
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
      Function.Injective a ∧ (∀ i, u i ≠ 0) ∧ (∑ i, u i) ≠ 0 ∧
      (∀ x ∈ equilibria (fun i => (u i : ℝ)) (latticeSite ∘ a),
        HasNondegenerateHessianAt (potential (fun i => (u i : ℝ)) (latticeSite ∘ a)) x) ∧
      (∀ i, (u i).natAbs ≤ Chamber.budget n) ∧ (∀ i k, (a i k).natAbs ≤ Chamber.budget n) ∧
      {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x}.encard = maxCount n ∧
      InjOn (connectedComponentIn (smallField (latticeSite ∘ a) (fun i => (u i : ℝ))
        ((2 : ℝ) ^ (2 ^ depth n : ℕ))⁻¹))
        {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x} := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨q, a, inj, live, mass, reg, small, box, eq⟩ := Effective.maximum hn
  have all (x) (hx : Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x) :
      Nondegenerate (latticeSite ∘ a) (fun i => (q i : ℝ)) x :=
    Challenge.mem_nondegenerate_iff.mp ⟨Challenge.mem_iff.mpr hx,
      reg x (Challenge.mem_iff.mpr hx)⟩
  have same : {x | Equilibrium (latticeSite ∘ a) (fun i => (q i : ℝ)) x} =
      nondegenerateEquilibria (fun i => (q i : ℝ)) (latticeSite ∘ a) :=
    Set.ext fun x => ⟨fun hx => Challenge.mem_nondegenerate_iff.mpr (all x hx),
      fun hx => (Challenge.mem_nondegenerate_iff.mp hx).1⟩
  exact ⟨q, a, inj, live, mass, reg, small, box, by rw [same, eq],
    integer hn ⟨⟨0, hn⟩, live _⟩ small box all⟩

theorem maximum (n : ℕ) (hn : 0 < n) :
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
      Function.Injective a ∧ (∀ i, u i ≠ 0) ∧ (∑ i, u i) ≠ 0 ∧
      (∀ x ∈ equilibria (fun i => (u i : ℝ)) (latticeSite ∘ a),
        HasNondegenerateHessianAt (potential (fun i => (u i : ℝ)) (latticeSite ∘ a)) x) ∧
      {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x}.encard = maxCount n ∧
      InjOn (connectedComponentIn (smallField (latticeSite ∘ a) (fun i => (u i : ℝ))
        ((2 : ℝ) ^ (2 ^ depth n : ℕ))⁻¹))
        {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x} := by
  obtain ⟨q, a, inj, live, mass, reg, _, _, eq, sep⟩ := bounded n hn
  exact ⟨q, a, inj, live, mass, reg, eq, sep⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Precision
