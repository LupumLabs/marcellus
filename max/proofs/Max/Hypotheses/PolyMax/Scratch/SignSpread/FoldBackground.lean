import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldRebase

/-! # A count relative only to the other sources

The moving charge drops out of the unsigned scale in all three tests.
A single auxiliary strength works for all centers of a finite sample.
Only one extra bit is paid. The event and both spatial derivatives
are still those of the full demanded array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBackground

open Challenge Folds FoldPhysical FoldRebase FoldSection EventZeros EventBarrier

set_option autoImplicit false
noncomputable section

open EventPhysical FoldControl
open scoped RealInnerProductSpace

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space}

def Check (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (K : ℕ) :=
  tol K ≤ |⟪v,FoldResponse.direction p i x⟫| ∧
  tol K * massAt p (reset q i 0) i x ≤ Resolution.SplitScale.gap p x * dist x (p i) *
    ‖fderiv ℝ (Electrostatics.field p (adjusted p q i x)) x‖ ∧
  tol K * massAt p (reset q i 0) i x ≤ Resolution.SplitScale.gap p x * dist x (p i)^2 *
    |FoldDetRate.cubic p (adjusted p q i x) x v|

def Pass (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (K : ℕ) (x : Space) :=
  Vanishing p q i x ∧ ∀ v, Critical (height p q i x) x v → Check p q i x v K

theorem transfer {a : ℝ} (z : Vanishing p q i x) (test : Check p q i x v K)
    (m : massAt p (reset q i a) i x ≤ 2 * massAt p (reset q i 0) i x) :
    Strong p (reset q i a) i x v (K+1) := by
  have eq : tol (K+1) * 2 = tol K := by unfold tol; rw [pow_succ]; field_simp
  have le : tol (K+1) ≤ tol K := by linarith [FoldWall.positive (K+1)]
  have b := mul_le_mul_of_nonneg_left m (FoldWall.positive (K+1)).le
  rw [← mul_assoc,eq] at b
  unfold Strong
  rw [demanded z]
  exact ⟨le.trans test.1,b.trans test.2.1,b.trans test.2.2⟩

theorem count :
    ∃ A : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {K : ℕ}, Other q i → ∀ T : Finset Space,
        (∀ x ∈ T, Pass p q i K x) → T.card ≤ A*n*(K+1)^3 := by
  obtain ⟨A,bd⟩ := FoldPhysical.count
  refine ⟨A*2^3,?_⟩
  intro n _ p q i K act T good
  obtain ⟨a,pos,all⟩ := FoldRebase.select act T (fun x hx => (good x hx).1.1)
  have live : reset q i a i ≠ 0 := by simpa [reset] using pos.ne'
  have h := bd (p := p) live (K := K+1) T (fun x hx => by
    obtain ⟨z,s⟩ := good x hx
    refine ⟨remains z a,?_⟩
    rw [same z]
    exact fun v crit => transfer z (s v crit) (all x hx))
  have le : K+1+1 ≤ 2*(K+1) := by omega
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring))

theorem fails (z : Vanishing p q i x) (bad : ¬Pass p q i K x) :
    ∃ v, Critical (height p q i x) x v ∧ ¬ Check p q i x v K := by
  exact not_forall.mp (fun e => bad ⟨z,e⟩) |>.imp fun _ h => Classical.not_imp.mp h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBackground
