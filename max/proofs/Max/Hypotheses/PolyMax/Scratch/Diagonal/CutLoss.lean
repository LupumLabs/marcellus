import Max.Hypotheses.PolyMax.Scratch.Diagonal.CutBlocks

/-! # Complementary errors on two secant edges

Replace P(i,j) Q(j,k) by P'(i,j) (Q-Q')(j,k) + P(i,j) Q'(j,k).
The two cuts cost the sum of the two ranks and the remaining error
is exactly the product of the errors. In squared norm only the
overlap between column losses on the left and row losses on the
right matters. A large loss on one edge alone is allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.CutLoss

open Finset Separation Projector Tensor Slices CutBlocks

set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {A B : I → I → ℝ} {r s : ℕ}

def columns (A : I → I → ℝ) (j : I) := energy (fun i => A i j)

def rows (B : I → I → ℝ) (j : I) := energy (B j)

theorem path_mass (P Q : I → I → ℝ) :
    mass (path P Q) = ∑ j, columns P j * rows Q j := by
  unfold mass columns rows energy path
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by simp only [mul_sum,mul_pow]

def trial (P Q A B : I → I → ℝ) := path A (Q-B) + path P B

theorem cost (P Q : I → I → ℝ) (a : Fits r A) (b : Fits s B) :
    Has (r+s) (trial P Q A B) :=
  SliceAdd.add (forward a _) (backward _ b)

omit [Fintype I] in
theorem difference (P Q A B : I → I → ℝ) :
    path P Q - trial P Q A B = path (P-A) (Q-B) := by
  funext i j k
  simp only [trial,path,Pi.sub_apply,Pi.add_apply]
  ring

theorem overlap (P Q A B : I → I → ℝ) :
    mass (path P Q - trial P Q A B) =
      ∑ j, columns (P-A) j * rows (Q-B) j := by
  rw [difference,path_mass]

open Electrostatics SliceRoots

variable {J : Type*} [Fintype J] {p : J → Space} {q : J → ℝ} {x : I → Space}

def kernel (p : J → Space) (q : J → ℝ) (x : I → Space) : I → I → ℝ :=
  fun i j => pair p q (x i) (x j)

theorem count (inj : Function.Injective x) (roots : ∀ i, Nondegenerate p q (x i))
    (a : Fits r A) (b : Fits s B) :
    (Fintype.card I : ℝ) ≤
      (∑ j, columns (kernel p q x-A) j * rows (kernel p q x-B) j) + (↑(r+s) : ℝ) := by
  rw [← overlap]
  exact SliceRoots.count inj roots (cost _ _ a b)

theorem half (inj : Function.Injective x) (roots : ∀ i, Nondegenerate p q (x i))
    (a : Fits r A) (b : Fits s B) (u v : I → ℝ)
    (left : ∀ j, columns (kernel p q x-A) j ≤ u j)
    (right : ∀ j, rows (kernel p q x-B) j ≤ v j)
    (small : 2 * (∑ j, u j * v j) ≤ Fintype.card I) :
    Fintype.card I ≤ 2 * (r+s) := by
  apply SliceRoots.half inj roots (cost (kernel p q x) (kernel p q x) a b)
  change 2 * mass (path (kernel p q x) (kernel p q x) - _) ≤ _
  rw [overlap]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)) small
  exact mul_le_mul (left j) (right j) (sum_nonneg fun _ _ => sq_nonneg _)
    (le_trans (sum_nonneg fun _ _ => sq_nonneg _) (left j))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.CutLoss
