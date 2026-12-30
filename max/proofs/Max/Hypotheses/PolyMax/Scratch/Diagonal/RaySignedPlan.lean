import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedMenu

/-! # Transporting signed charges along arbitrary finite pairs

Adding the plan to q moves T.strength j from the right endpoint to
the left endpoint. The residual q retains each pair's net charge.
Labels may be shared by any number of pairs, with arbitrary signs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPlan

open Electrostatics Conditioned.WeakSite Finset
set_option autoImplicit false
noncomputable section

structure Plan (n h : ℕ) where
  left : Fin h → Fin n
  right : Fin h → Fin n
  strength : Fin h → ℝ

variable {n h : ℕ} {p : Fin n → Space} {x : Space}

def add (q : Fin n → ℝ) (T : Plan n h) (i : Fin n) :=
  q i + ∑ j, ((if i = T.left j then T.strength j else 0) -
    if i = T.right j then T.strength j else 0)

def moment (p : Fin n → Space) (T : Plan n h) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j))

def toll (p : Fin n → Space) (T : Plan n h) (x : Space) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j)) /
    min (dist x (p (T.left j))) (dist x (p (T.right j))) ^ 3

theorem net (q : Fin n → ℝ) (T : Plan n h) : ∑ i, add q T i = ∑ i, q i := by
  simp only [add,sum_add_distrib]
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem linear (q : Fin n → ℝ) (T : Plan n h) (v : Fin n → Space) :
    ∑ i, add q T i • v i - ∑ i, q i • v i =
      ∑ j, T.strength j • (v (T.left j) - v (T.right j)) := by
  simp only [add,add_smul,sum_smul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_smul,ite_smul,sum_sub_distrib,smul_sub]

theorem forces (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n h) (x : Space) :
    field p (add q T) x - field p q x =
      ∑ j, (source (T.strength j) (x-p (T.left j)) -
        source (T.strength j) (x-p (T.right j))) := by
  simpa only [field,weight,source,smul_sub,smul_smul,mul_one_div,dist_eq_norm]
    using linear q T (fun i => source 1 (x-p i))

theorem matrices (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (T : Plan n h) (v : Space) :
    fderiv ℝ (field p (add q T)) x v - fderiv ℝ (field p q) x v =
      ∑ j, (derivative (T.strength j) (x-p (T.left j)) v -
        derivative (T.strength j) (x-p (T.right j)) v) := by
  have eq (r : Fin n → ℝ) : fderiv ℝ (field p r) x v = ∑ i, derivative (r i) (x-p i) v := by
    simp only [fderiv_field off,jacobian_apply,derivative_apply,dist_eq_norm]
  rw [eq,eq]
  simpa only [RayDipoleKernel.decompose,smul_sub,smul_smul,mul_one_div]
    using linear q T (fun i => derivative 1 (x-p i) v)

theorem nonneg (p : Fin n → Space) (T : Plan n h) (x : Space) : 0 ≤ toll p T x :=
  sum_nonneg fun _ _ => by positivity

theorem absolute {r : ℝ} (rp : 0 < r) (gap : ∀ i, r ≤ dist x (p i)) (T : Plan n h) :
    toll p T x ≤ moment p T / r^3 := by
  rw [moment,sum_div]
  exact sum_le_sum fun _ _ => div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ rp.le (le_min (gap _) (gap _)) 3)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPlan
