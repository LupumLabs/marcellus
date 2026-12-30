import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Count
import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Dominance
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Profile

/-! # Turning the sign tests into strict face inequalities

When the central order exceeds K, the unprescribed moment is bounded
on the bracket. A large correction at the original sites sets its sign.
All tests can therefore use the same magnitude.
-/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

open Germ Filter Set

variable {k : ℕ} (P : Profile k K) (hk : 0 < k) {D : ℝ} (hd : D ≠ 0)

def test (P : Profile k K) (hk : 0 < k) {D : ℝ} (hd : D ≠ 0) : Test K where
  k := k
  r := P.r
  L := P.L
  s := P.s
  b := P.b
  c := if P.L = K+1 then D else P.c
  pos := hk
  k_lt := P.k_lt
  r_lt := P.r_lt
  r_ne := P.r_ne
  L_le := P.L_le
  b_ne := P.b_ne
  c_ne := by
    split
    · exact hd
    exact P.c_ne (by have := P.L_le; omega)

private theorem dominates_on {a b α : ℝ} (ne : α ≠ 0) {f : ℝ → ℝ} (cont : Continuous f) :
    ∀ᶠ M : ℝ in atTop, ∀ X ∈ Icc a b, 0 < α * (f X + M * α) := by
  let g (X : ℝ) := -α * f X / α^2
  obtain ⟨C,bound⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (show ContinuousOn g _ from (by unfold g; fun_prop : Continuous g).continuousOn)
  filter_upwards [eventually_gt_atTop C] with M h X hx
  have lt := lt_of_le_of_lt (bound (mem_image_of_mem g hx)) h
  have le := (div_lt_iff₀ (sq_pos_of_ne_zero ne)).mp lt
  linarith

private theorem opposite {a b x y : ℝ} (ab : a * b < 0)
    (left : 0 < a * x) (right : 0 < b * y) : x * y < 0 := by
  have pos : 0 < a * b * (x * y) := by
    rw [mul_mul_mul_comm]
    exact mul_pos left right
  exact lt_of_not_ge fun h => (mul_nonpos_of_nonpos_of_nonneg ab.le h).not_gt pos

private theorem same {a x : ℝ} (ne : a ≠ 0) (pos : 0 < x) : 0 < a^2 * x :=
  mul_pos (sq_pos_of_ne_zero ne) pos

include hk hd in
private theorem center (σ : Signs K) (ε : Bool) :
    ∀ᶠ M : ℝ in atTop, ∀ X ∈ Icc (radius K (k-1)) (radius K k),
      0 < (test P hk hd).c * sign σ P.L * (P.c * moment (weight σ) P.L (side ε * X) +
        if P.L = K+1 then sign σ (K+1) * M * D else 0) := by
  by_cases high : P.L = K+1
  · have h := dominates_on (a := radius K (k-1)) (b := radius K k)
      (mul_ne_zero hd (sign_ne σ (K+1))) (f := fun X =>
        P.c * moment (weight σ) (K+1) (side ε * X)) (by unfold moment; fun_prop)
    filter_upwards [h] with M good X hx
    simp only [test,high,if_true]
    convert good X hx using 1
    ring
  have low : P.L ≤ K := by have := P.L_le; omega
  refine Eventually.of_forall fun _ X hx => ?_
  have near := hx.2.trans ((radius_strictMono K).monotone
    (show k ≤ P.L-1 by have := P.k_lt; omega))
  have ok := inner σ low ε ((radius_pos K _).le.trans hx.1) near
  simp only [test,high,if_false,add_zero]
  convert same (P.c_ne low) ok using 1
  ring

theorem horizontal {σ : Signs K} {ε η : Bool} (success : (test P hk hd).wins σ ε η) :
    P.a * moment (weight σ) k (side ε * radius K (k-1)) *
      (P.a * moment (weight σ) k (side ε * radius K k)) < 0 := by
  have le : k ≤ K := by have := P.k_lt; have := P.L_le; omega
  rw [mul_mul_mul_comm]
  refine mul_neg_of_pos_of_neg (mul_self_pos.mpr P.a_ne) ?_
  exact opposite success.1 (inner σ le ε (radius_pos K _).le le_rfl) (outer σ le ε le_rfl)

theorem vertical {σ : Signs K} {ε η : Bool} (success : (test P hk hd).wins σ ε η) :
    ∀ᶠ M : ℝ in atTop, ∀ X ∈ Icc (radius K (k-1)) (radius K k),
      (P.c * moment (weight σ) P.L (side ε * X) +
        if P.L = K+1 then sign σ (K+1) * M * D else 0) *
        (P.b * moment (weight σ) P.r (side ε * X) * side η ^ P.s) < 0 := by
  filter_upwards [center P hk hd σ ε] with M good X hx
  have le : P.r ≤ K := by have := P.r_lt; have := P.L_le; omega
  have ok := bracket σ le P.r_ne ε hx
  refine opposite success.2 (good X hx) ?_
  change 0 < P.b * (if P.r < k then side ε ^ P.r else sign σ P.r) * side η ^ P.s *
    (P.b * moment (weight σ) P.r (side ε * X) * side η ^ P.s)
  convert same (pow_ne_zero P.s (side_ne η)) (same P.b_ne ok) using 1
  ring

end
end Max.Hypotheses.PolyMax.Stencil
