import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcEdit
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBalanced

/-! # Rates for a free moving observation

The weighted squared distance in the four-site balance equations
has a particularly simple derivative at a root. The observer term
vanishes there, leaving exactly the sum of the two signed moments.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcScalar

open Electrostatics BranchArcFrame BranchArcTerms BranchCircleInverse Finset
open BranchCircleSystem BranchCircleBalanced
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e v : Space} {a b : ℝ}

theorem balance (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0) (live : a ≠ 0 ∨ b ≠ 0) (active : q 0 ≠ 0) :
    Balanced (p,q) x := by
  refine ⟨root,zero,?_,active⟩
  have aux (z : Space) (r u : ℝ) (hz : ∀ i, u+2*⟪z,x-p i⟫ = r*dist x (p i)^2) :
      r * scalar (p,q) x 1 = 0 := by
    have eq : r * scalar (p,q) x 1 = u * (∑ i, weight p q x i) + 2*⟪z,field p q x⟫ := by
      rw [scalar,field,inner_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [real_inner_smul_right,show u * weight p q x i +
        2*(weight p q x i * ⟪z,x-p i⟫) = weight p q x i * (u+2*⟪z,x-p i⟫) by ring,
        hz,weight]
      have dp := dist_pos.mpr (root.1 i)
      dsimp
      field_simp
    rw [eq,root.2,inner_zero_right,zero]
    ring
  rcases live with ha|hb
  · exact (mul_eq_zero.mp (aux e a 0 (by simpa using h.tangent))).resolve_left ha
  exact (mul_eq_zero.mp (aux v b 1 h.bend)).resolve_left hb

def rate (p : Fin 4 → Space) (q : Fin 4 → ℝ) (x y : Space) (d : Data 4)
    (k : ℕ) (i : Fin 4) :=
  d.2 i / dist x (p i)^k - (k:ℝ)*q i / dist x (p i)^(k+2) * ⟪x-p i,y-d.1 i⟫

theorem single (off : ∀ i, x ≠ p i) (q : Fin 4 → ℝ) (y : Space) (d : Data 4)
    (k : ℕ) (hk : k = 1 ∨ k = 3) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => (q i+t*d.2 i) / dist (x+t • y) (p i+t • d.1 i)^k)
      (rate p q x y d k i) 0 := by
  have m := (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x).fun_sub
    (((hasDerivAt_id' (0:ℝ)).smul_const (d.1 i)).const_add (p i))
  have g : HasDerivAt (fun t : ℝ => dist (x+t • y) (p i+t • d.1 i))
      (⟪x-p i,y-d.1 i⟫ / dist x (p i)) 0 := by
    have h := m.norm_sq.sqrt (by
      simpa only [zero_smul,add_zero] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))))
    simp only [zero_smul,one_smul,add_zero,← dist_eq_norm,Real.sqrt_sq dist_nonneg] at h
    exact h.congr_deriv (by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)])
  have c := ((hasDerivAt_id' (0:ℝ)).mul_const (d.2 i)).const_add (q i)
  have dp := dist_pos.mpr (off i)
  apply (c.fun_div (g.fun_pow k) (by
    simpa only [zero_smul,add_zero] using pow_ne_zero k dp.ne')).congr_deriv
  rcases hk with rfl|rfl <;> norm_num [rate] <;> field_simp

theorem scalar_deriv (off : ∀ i, x ≠ p i) (q : Fin 4 → ℝ) (y : Space) (d : Data 4)
    (k : ℕ) (hk : k = 1 ∨ k = 3) :
    HasDerivAt (fun t : ℝ => scalar ((p,q)+t • d) (x+t • y) k)
      (∑ i, rate p q x y d k i) 0 := by
  apply HasDerivAt.fun_sum
  exact fun i _ => single off q y d k hk i

theorem potential (root : Equilibrium p q x) (y : Space) (d : Data 4) :
    ∑ i, rate p q x y d 1 i = charge p x d + offset p q x d := by
  have eq : ∑ i, rate p q x y d 1 i = charge p x d + offset p q x d - ⟪field p q x,y⟫ := by
    rw [charge,offset,field,sum_inner,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [rate,weight,real_inner_smul_left,inner_sub_right]
    norm_num
    ring
  rw [eq,root.2,inner_zero_left,sub_zero]

theorem second (root : Equilibrium p q x) (y : Space) (d : Data 4) :
    ∑ i, rate p q x y d 3 i * dist x (p i)^2 = charge p x d + 3*offset p q x d := by
  have eq : ∑ i, rate p q x y d 3 i * dist x (p i)^2 =
      charge p x d + 3*offset p q x d - 3*⟪field p q x,y⟫ := by
    rw [charge,offset,field,sum_inner,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [rate,weight,real_inner_smul_left,inner_sub_right]
    have dp := dist_pos.mpr (root.1 i)
    norm_num
    field_simp
    ring
  rw [eq,root.2,inner_zero_left,mul_zero,sub_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcScalar
