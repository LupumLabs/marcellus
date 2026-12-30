import Max.Hypotheses.PolyMax.Challenge.Height.Representative

/-! # Effective height for the polynomial Maxwell challenge

R3.H2.R2 of the open-math-agents reduction by lukmon15 asks whether a
double exponential height suffices. The entire maximum is attained at
this height. A polynomial bound in the double logarithm of height would
therefore give a polynomial bound in the number of sites alone.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Effective

open Chamber Height Set

set_option autoImplicit false
noncomputable section

/-- R3.H2.R2.H1 with the inner exponent supplied as a function of n. -/
def Transfer (scale : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ i, p i ≠ 0) →
    ∀ k : ℕ, (k : ℕ∞) ≤
      (nondegenerateEquilibria (fun j => (p j : ℝ)) (latticeSite ∘ b)).encard →
      ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
        Function.Injective a ∧ (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧
        (∀ x ∈ equilibria (fun i => (q i : ℝ)) (latticeSite ∘ a),
          HasNondegenerateHessianAt (potential (fun i => (q i : ℝ)) (latticeSite ∘ a)) x) ∧
        (∀ i, (q i).natAbs ≤ 2^(2^scale n)) ∧ (∀ i j, (a i j).natAbs ≤ 2^(2^scale n)) ∧
        (k : ℕ∞) ≤ (nondegenerateEquilibria (fun i => (q i : ℝ)) (latticeSite ∘ a)).encard

def H1 : Prop := ∃ B e : ℕ, Transfer (fun n => B*n^e)

/-- R3.H2.R2.H2 with a general budget for site count and height exponent. -/
def Count (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (s : ℕ) (q : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ i, q i ≠ 0) → (∑ i, q i) ≠ 0 →
    (∀ x ∈ equilibria (fun i => (q i : ℝ)) (latticeSite ∘ b),
      HasNondegenerateHessianAt (potential (fun i => (q i : ℝ)) (latticeSite ∘ b)) x) →
    (∀ i, (q i).natAbs ≤ 2^(2^s)) → (∀ i j, (b i j).natAbs ≤ 2^(2^s)) →
    (nondegenerateEquilibria (fun i => (q i : ℝ)) (latticeSite ∘ b)).encard ≤ B n s

def H2 : Prop := ∃ C d : ℕ, Count (fun n s => C*(n+s+1)^d)

/-- One witness dominates the count at every real input of the same size. -/
theorem maximum {n : ℕ} (hn : 0 < n) :
    ∃ (q : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ), Function.Injective b ∧
      (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧
      (∀ x ∈ equilibria (fun i => (q i : ℝ)) (latticeSite ∘ b),
        HasNondegenerateHessianAt (potential (fun i => (q i : ℝ)) (latticeSite ∘ b)) x) ∧
      (∀ i, (q i).natAbs ≤ budget n) ∧ (∀ i j, (b i j).natAbs ≤ budget n) ∧
      (nondegenerateEquilibria (fun i => (q i : ℝ)) (latticeSite ∘ b)).encard = maxCount n := by
  obtain ⟨p,bd,_,g,r⟩ := record_grid hn
  exact integer (budget_pos n) bd g.good r

theorem transfer {scale : ℕ → ℕ} (upper : ∀ n : ℕ, 0 < n → budget n ≤ 2^(2^scale n)) :
    Transfer scale := by
  intro n hn p b hb hp k hk
  obtain ⟨q,a,inj,nz,mass,reg,small,box,count⟩ := maximum hn
  refine ⟨q,a,inj,nz,mass,reg,fun i => (small i).trans (upper n hn),
    fun i j => (box i j).trans (upper n hn),?_⟩
  rw [count]
  exact hk.trans ((encard_mono (le_isolated _ (Subset.refl _))).trans
    (isolated_le_maxCount (latticeSite_injective.comp hb) (fun i => Int.cast_ne_zero.mpr (hp i))))

/-- The same maximum is attained with a quadratic inner exponent. -/
theorem transfer_quadratic : Transfer (fun n => 500*n^2) :=
  transfer fun _ => budget_quadratic

/-- The simplex degree bound gives a cubic inner exponent. -/
theorem transfer_cubic : Transfer (fun n => 2000*n^3) :=
  transfer fun _ => budget_cubic

theorem transfer_log : Transfer (fun n => 7700*n^4*(Nat.clog 2 n+1)) :=
  transfer fun _ => budget_log

theorem h1 : H1 := ⟨500,2,transfer_quadratic⟩

/-- Take a single slice in the height variable. No monotonicity of
the two-parameter budget is needed. -/
theorem Count.bound {B : ℕ → ℕ → ℕ} (count : Count B) {scale : ℕ → ℕ}
    (upper : ∀ n : ℕ, 0 < n → budget n ≤ 2^(2^scale n)) :
    Bound (fun n => B n (scale n)) := by
  apply (bound_iff_maxCount _).mpr
  intro n hn
  obtain ⟨q,b,inj,nz,mass,reg,small,box,eq⟩ := maximum hn
  have le := count n hn (scale n) q b inj nz mass reg (fun i => (small i).trans (upper n hn))
    (fun i j => (box i j).trans (upper n hn))
  rw [eq,ENat.coe_le_coe] at le
  exact le

theorem polynomial_iff : PolynomialBound ↔ H2 := by
  constructor
  · intro h
    obtain ⟨C,d,le⟩ := polynomial_iff_lattice.mp h
    refine ⟨C,d,fun n hn s q b inj nz _ _ _ _ => (le n hn q b inj nz).trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show n ≤ n+s+1 by omega) d)
  rintro ⟨C,d,count⟩
  have bound := count.bound (scale := fun n => 500*n^2) (fun _ => budget_quadratic)
  refine ⟨C*502^d,2*d,?_⟩
  intro n hn q p hp hq reg
  refine (bound n hn q p hp hq reg).trans ?_
  have le : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have small : n + 500*n^2 + 1 ≤ 502*n^2 := by omega
  have high := Nat.mul_le_mul_left C (Nat.pow_le_pow_left small d)
  rw [mul_pow,← mul_assoc,← pow_mul] at high
  exact_mod_cast high

end
end Max.Hypotheses.PolyMax.Challenge.Effective
