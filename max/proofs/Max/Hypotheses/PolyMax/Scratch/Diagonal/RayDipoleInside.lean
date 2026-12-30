import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTerm
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySplit

/-! # Signed net charge and first moment at a common centre

The net monopole is signed before taking the norm. The exact difference
between the cluster's field and this monopole is bounded by eight times
its absolute first moment divided by the cube of the radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleInside

open Electrostatics RayEuler RaySplit RayDipoleTerm RayCrossover Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Finset (Fin n)} {x c v : Space} {e : ℝ}

def moment (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ∑ j ∈ s, |q j| * dist c (p j)

def net (q : Fin n → ℝ) (s : Finset (Fin n)) := ∑ j ∈ s, q j

def mono (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) := force (net q s) x c

def rest (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :=
  inside p q x s - mono q x c s

def slope (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) (s : Finset (Fin n)) :=
  ∑ j ∈ s, jac (q j) x (p j) v

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :
    0 ≤ moment p q c s := sum_nonneg fun _ _ => by positivity

theorem forces (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :
    ∑ j ∈ s, force (q j) x c = mono q x c s := by
  simp only [mono,net,force,Conditioned.WeakSite.source,sum_div,sum_smul]

theorem linear (q : Fin n → ℝ) (x c v : Space) (s : Finset (Fin n)) :
    ∑ j ∈ s, jac (q j) x c v = jac (net q s) x c v := by
  simp only [net,jac,RayDipoleKernel.decompose,sum_div,sum_smul]

theorem amount (rp : 0 < dist x c) (q : Fin n → ℝ) (s : Finset (Fin n)) :
    ‖mono q x c s‖ = |net q s| / dist x c ^ 2 := by
  rw [mono,force,Conditioned.WeakSite.norm_source _ (sub_ne_zero.mpr (dist_pos.mp rp)),
    ← dist_eq_norm]

theorem value (h : Layout p x c s) (q : Fin n → ℝ) :
    ‖rest p q x c s‖ ≤ 8 * moment p q c s / dist x c ^ 3 := by
  rw [rest,inside,← forces,← sum_sub_distrib,moment,mul_sum,sum_div]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  have g := upper (q j) (z := x-p j) (w := x-c) (by rw [← dist_eq_norm]; exact h.pos)
    (by rw [← dist_eq_norm,← dist_eq_norm]; exact h.least j)
  rw [show x-p j-(x-c) = c-p j by abel,← dist_eq_norm,← dist_eq_norm,← mul_div_assoc] at g
  exact g

theorem variation (h : Layout p x c s) (q : Fin n → ℝ) (small : ‖v‖ ≤ dist x c) :
    ‖slope p q x v s - jac (net q s) x c v‖ ≤
      24 * (moment p q c s / dist x c ^ 3) := by
  rw [slope,← linear,← sum_sub_distrib,moment,sum_div,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  have g := RayDipoleKernel.difference (q j) (v := v) (z := x-p j) (w := x-c)
    (by rw [← dist_eq_norm]; exact h.pos)
    (by rw [← dist_eq_norm,← dist_eq_norm]; exact h.least j)
    (by rwa [← dist_eq_norm])
  rw [show x-p j-(x-c) = c-p j by abel,← dist_eq_norm c (p j),← dist_eq_norm x c] at g
  exact g

theorem angular (h : Layout p x c s) (q : Fin n → ℝ) (small : ‖v‖ ≤ dist x c) :
    ‖slope p q x v s‖ ≤
      4 * (|net q s| / dist x c ^ 2) + 24 * (moment p q c s / dist x c ^ 3) := by
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (variation h q small) ?_)
  apply (norm_le (dist_pos.mp h.pos) (net q s) v).trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply (mul_le_mul_of_nonneg_left small (RayEuler.nonneg ..)).trans_eq
  have := h.pos
  rw [mass]
  field_simp

theorem drift (h : Layout p x c s) (q : Fin n → ℝ)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    ‖slope p q x (x-c) s - ((-2:ℝ) • mono q x c s + (-3:ℝ) • rest p q x c s)‖ ≤
      8192 * e * (moment p q c s / dist x c ^ 3) := by
  rw [slope,rest,inside,← forces,← sum_sub_distrib,smul_sum,smul_sum,← sum_add_distrib,
    ← sum_sub_distrib,moment,sum_div,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun j hj =>
    residual (q j) h.pos (h.least j) (h.near j hj) (all j))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleInside
