import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldVertical
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrecision

/-! # Three geometric measurements suffice for polynomial event counting

At each singular position choose one unit kernel. Check the angle
to the site, transverse strength of the physical Jacobian and the
rate of change of the fixed-strength determinant along this kernel.
K bits on each quantity buy a joint derivative test at 3K plus an
absolute constant. The positions may have different demanded charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldThree

open Challenge Folds EventModel EventZeros EventBarrier FoldControl FoldSection

set_option autoImplicit false
noncomputable section

open FoldResponse FoldForce FoldGain
open scoped RealInnerProductSpace

variable {n K L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i : Fin n} {x v : Space} {C : ℝ}

def Checks (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (K : ℕ) :=
  tol K ≤ |⟪v,direction p i x⟫| ∧ Cross p q i x v (tol K) ∧
    FoldVertical.Change p q i x v (tol K)

theorem gain (one : 1 ≤ C) (cert : Control p q i x C) (live : q i ≠ 0)
    (z : Vanishing p q i x) (crit : Critical (height p q i x) x v)
    (test : Checks p q i x v K) (fit : (1+12*C)*tol L < tol K^3) : Gain p q i x L := by
  by_contra bad
  obtain ⟨u,hu,small,low⟩ := FoldGain.weak bad
  have pos := FoldWall.positive K
  have up : tol K ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have near := close crit live pos up test.1 test.2.1 (fun a => (small a).le)
  have d := dist_pos.mpr (z.1 i)
  have m : 0 < massAt p q i x := EventModel.positive p q i x z.1 live
  have pr : 0 < third p q i x := by unfold third; positivity
  have un : ‖v‖ = 1 := by nlinarith [crit.unit,norm_nonneg v]
  exact fit.not_ge (FoldAngle.along pos up pr one (FoldWall.positive L).le hu un
    (sub_add_cancel u (⟪v,u⟫ • v)).symm near cert.det.lin
    ((FoldVertical.iff z crit _).mp test.2.2) low.le)

theorem budget :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x v : Space} {K : ℕ}, q i ≠ 0 → Vanishing p q i x →
      Critical (height p q i x) x v → Checks p q i x v K → Gain p q i x (3*K+B) := by
  obtain ⟨C,one,control⟩ := FoldControl.uniform
  obtain ⟨B,hb⟩ := pow_unbounded_of_one_lt (1+12*C) (by norm_num : (1:ℝ) < 2)
  refine ⟨B,?_⟩
  intro n _ p q i x v K live z crit test
  apply gain one (control z.1 live) live z crit test
  unfold tol
  rw [pow_add,Nat.mul_comm 3 K,pow_mul,inv_pow,mul_inv_rev,← mul_assoc,
    mul_inv_lt_iff₀ (by positivity)]
  rw [inv_mul_cancel₀ (by positivity)]
  rw [mul_inv_lt_iff₀ (by positivity),one_mul]
  exact hb

theorem count :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {K : ℕ}, q i ≠ 0 → ∀ T : Finset Space,
        (∀ x ∈ T, Vanishing p q i x ∧ ∃ v, Critical (height p q i x) x v ∧
          Checks p q i x v K) → T.card ≤ D*n*(K+1)^3 := by
  obtain ⟨A,bd⟩ := FoldPrecision.count
  obtain ⟨B,buy⟩ := budget
  refine ⟨A*(B+3)^3,?_⟩
  intro n _ p q i K live T good
  have h := bd (p := p) live (K := 3*K+B) T (fun x hx => by
    obtain ⟨z,v,crit,test⟩ := good x hx
    exact ⟨z,buy live z crit test⟩)
  have le : 3*K+B+1 ≤ (B+3)*(K+1) := by nlinarith
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldThree
