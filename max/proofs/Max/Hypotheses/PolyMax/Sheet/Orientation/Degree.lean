import Max.Hypotheses.PolyMax.Sheet.Orientation.Basic
import Max.Hypotheses.PolyMax.Sheet.Relative.Count

/-! # Bidegree of the orientation multiplier

The scaled tangent of a ratio uses two extra ratio factors. The norm
coordinate makes the squared distances affine, so each reduced entry
needs at most two spatial and five ratio degrees.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j}

open Bidegree (level constant left_mem)

private theorem delta_degree (p : Fin n → Space) (j i : Fin n) (b : Fin 3) :
    (fun z : Point j => delta p z i b) ∈ level Spatial (Ratio j) (1,0) :=
  Submodule.sub_mem _ (left_mem (some b)) (constant (p i b) _)

private theorem mul_degree {a b : Bidegree.Degree} (c : Bidegree.Degree)
    {f g : Point j → ℝ}
    (hf : f ∈ level Spatial (Ratio j) a) (hg : g ∈ level Spatial (Ratio j) b)
    (eq : a+b = c) : (fun z => f z * g z) ∈ level Spatial (Ratio j) c := by
  rw [← eq]
  exact Bidegree.mul hf hg

private theorem turn_degree (p : Fin n → Space) (j i : Fin n) (b : Fin 3) :
    (fun z : Point j => turn p z i b) ∈ level Spatial (Ratio j) (1,2) :=
  Submodule.sub_mem _ (Bidegree.mono (a := (1,0)) (by decide) (delta_degree p j j b))
    (mul_degree (1,2) (Relative.power (j := j) (d := 2) i) (delta_degree p j i b) rfl)

private theorem entry_degree (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ)
    (a b : Fin 3) :
    (fun z : Point j => spatial p q t z a b) ∈ level Spatial (Ratio j) (2,5) := by
  let V := level Spatial (Ratio j)
  have D₀ : (fun z : Point j => D p j t z j) ∈ V (1,0) := square_row j
  have diag : (fun z : Point j => if a = b then D p j t z j else 0) ∈ V (2,2) := by
    by_cases eq : a = b
    · simp only [if_pos eq]
      exact Bidegree.mono (a := (1,0)) (by decide) D₀
    simp only [if_neg eq]
    exact constant _ _
  have entry (i : Fin n) : (fun z : Point j => q i * v j z i ^ 3 *
      ((if a = b then D p j t z j else 0) + 3 * turn p z i b * delta p z i a)) ∈ V (2,5) :=
    mul_degree (2,5) ((V (0,3)).smul_mem (q i) (Relative.power (d := 3) i))
      ((V (2,2)).add_mem diag (mul_degree (2,2) ((V (1,2)).smul_mem (3 : ℝ)
        (turn_degree p j i b)) (delta_degree p j i a) rfl)) rfl
  have corr : (fun z : Point j => t * (2 * D p j t z j * delta p z j b) *
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) a) ∈ V (2,0) :=
    mul_degree (2,0) ((V (2,0)).smul_mem t (mul_degree (2,0)
      ((V (1,0)).smul_mem (2 : ℝ) D₀) (delta_degree p j j b) rfl)) (constant _ (0,0)) rfl
  unfold spatial
  simp only [Matrix.of_apply]
  refine (V (2,5)).sub_mem ?_ (Bidegree.mono (a := (2,0)) (by decide) corr)
  have sums (f : Fin n → Point j → ℝ) (hf : ∀ i, f i ∈ V (2,5)) :
      (fun z => ∑ i, f i z) ∈ V (2,5) := by
    simpa only [← Finset.sum_apply] using (V (2,5)).sum_mem (t := univ) (fun i _ => hf i)
  exact sums _ entry

theorem degree (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    H p q j t ∈ level Spatial (Ratio j) (6,15) := by
  let V := level Spatial (Ratio j) (6,15)
  have triple (i k l : Fin 3) :
      (fun z : Point j => spatial p q t z 0 i * spatial p q t z 1 k * spatial p q t z 2 l) ∈ V :=
    mul_degree (6,15) (mul_degree (4,10) (entry_degree p q j t 0 i)
      (entry_degree p q j t 1 k) rfl) (entry_degree p q j t 2 l) rfl
  unfold H
  simp only [Matrix.det_fin_three]
  exact V.sub_mem (V.add_mem (V.add_mem (V.sub_mem (V.sub_mem
    (triple 0 1 2) (triple 0 2 1)) (triple 1 0 2)) (triple 1 2 0))
      (triple 2 0 1)) (triple 2 1 0)

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
