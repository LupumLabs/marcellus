import Max.Hypotheses.PolyMax.Scratch.Diagonal.CutLoss

/-! # A limitation of the two-edge construction

On a symmetric target, keep the cheaper column of A and the transpose of
B at each label. Its separation cost is at most the sum of the two costs.
A product error budget N/2 then gives a single matrix with squared error
at most 3N/4. Thus complementary residuals alone cannot improve the
exponential rate over adaptive matrix approximation. This argument does
not handle general sums involving the middle cut.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.CutCollapse

open Finset Separation Projector Tensor CutBlocks CutLoss

set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {A B P : I → I → ℝ} {r s : ℕ}

def pick (P A B : I → I → ℝ) : I → I → ℝ :=
  fun i j => if columns (P-A) j ≤ rows (P-B) j then A i j else B j i

theorem cost (P : I → I → ℝ) (a : Fits r A) (b : Fits s B) : Fits (r+s) (pick P A B) := by
  let w (j : I) : ℝ := if columns (P-A) j ≤ rows (P-B) j then 1 else 0
  obtain ⟨d,le,u,v,e⟩ := a
  obtain ⟨c,bd,y,z,f⟩ := b
  have left : Fits r (fun i j => A i j * w j) := by
    refine ⟨d,le,u,fun j k => v j k * w j,fun i j => ?_⟩
    dsimp only
    rw [e,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  have right : Fits s (fun i j => B j i * (1-w j)) := by
    refine ⟨c,bd,z,fun j k => y j k * (1-w j),fun i j => ?_⟩
    dsimp only
    rw [f,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  apply Separation.change (Separation.add left right)
  intro i j
  unfold pick w
  split <;> simp

theorem loss (sym : ∀ i j, P i j = P j i) (A B : I → I → ℝ) (j : I) :
    columns (P-pick P A B) j = min (columns (P-A) j) (rows (P-B) j) := by
  by_cases h : columns (P-A) j ≤ rows (P-B) j
  · rw [min_eq_left h]
    unfold columns
    simp only [Pi.sub_apply,pick,if_pos h]
  rw [min_eq_right (le_of_not_ge h)]
  unfold columns rows
  congr 1
  funext i
  simp only [Pi.sub_apply,pick,if_neg h,sym i j]

theorem square (sym : ∀ i j, P i j = P j i) (A B : I → I → ℝ) :
    (∑ j, columns (P-pick P A B) j)^2 ≤ (Fintype.card I : ℝ) *
      ∑ j, columns (P-A) j * rows (P-B) j := by
  let U := columns (P-A)
  let V := rows (P-B)
  have hu (j) : 0 ≤ U j := sum_nonneg fun _ _ => sq_nonneg _
  have hv (j) : 0 ≤ V j := sum_nonneg fun _ _ => sq_nonneg _
  have n : (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
  rw [n]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => zero_le_one)
    (fun j _ => mul_nonneg (hu j) (hv j))
  intro j _
  rw [one_mul,loss sym,sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hu j) (hv j)) (hu j)

theorem scalar {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) : 2 * min u v ≤ u*v+1 := by
  rcases le_total u v with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (u-1)]
  rw [min_eq_right h]
  nlinarith [sq_nonneg (v-1)]

theorem collapse (sym : ∀ i j, P i j = P j i) (a : Fits r A) (b : Fits s B)
    (joint : 2 * (∑ j, columns (P-A) j * rows (P-B) j) ≤ Fintype.card I) :
    ∃ C, Fits (r+s) C ∧ 4 * (∑ j, columns (P-C) j) ≤ 3 * (Fintype.card I : ℝ) := by
  refine ⟨pick P A B,cost _ a b,?_⟩
  have h : 2 * (∑ j, columns (P-pick P A B) j) ≤
      ∑ j, (columns (P-A) j * rows (P-B) j + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [loss sym]
    exact scalar (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  linarith only [joint,h]

open Electrostatics SliceRoots

variable {J : Type*} [Fintype J] {p : J → Space} {q : J → ℝ} {x : I → Space}

omit [Fintype I] in
theorem symmetric (inj : Function.Injective x) (roots : ∀ i, Nondegenerate p q (x i))
    (i j : I) : kernel p q x i j = kernel p q x j i := by
  classical
  rw [kernel,kernel,unit inj roots,unit inj roots]
  by_cases h : i = j
  · subst j
    rfl
  rw [if_neg h,if_neg (Ne.symm h)]

theorem maxwell (inj : Function.Injective x) (roots : ∀ i, Nondegenerate p q (x i))
    (a : Fits r A) (b : Fits s B)
    (joint : 2 * (∑ j, columns (kernel p q x-A) j * rows (kernel p q x-B) j)
      ≤ Fintype.card I) :
    ∃ C, Fits (r+s) C ∧ 4 * (∑ j, columns (kernel p q x-C) j) ≤ 3 * (Fintype.card I : ℝ) :=
  collapse (symmetric inj roots) a b joint

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.CutCollapse
