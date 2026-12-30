import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMerge

/-! # Uniform physical error on the closed half-gap ball

The force and derivative estimates compare the merged field
to the old one. Both use the slope at the original observation.
No assumption on the derivative or a charge ratio enters here.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteError

open Electrostatics Conditioned Resolution.SplitScale RaySignedPair RayEuler
open JointWeakDeletePair JointWeakDeleteMerge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {δ : ℝ} {x y : Space} {i j a : Fin n}

def Error (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (δ : ℝ) :=
  ∀ y, dist x y ≤ gap p x / 2 →
    ‖field p Q y - field p q y‖ ≤ 64 * δ * gap p x * slope p q x ∧
    ∀ v, ‖fderiv ℝ (field p Q) y v - fderiv ℝ (field p q) y v‖ ≤
      384 * δ * slope p q x * ‖v‖

theorem far (close : dist x y ≤ gap p x / 2) (a : Fin n) :
    dist x (p a) ≤ 2 * dist y (p a) := by
  linarith only [close,nearest p x a,dist_triangle x y (p a)]

theorem offsite (off : ∀ a, x ≠ p a) (close : dist x y ≤ gap p x / 2) :
    ∀ a, y ≠ p a := by
  intro a
  exact dist_pos.mp (by linarith only [far close a,dist_pos.mpr (off a)])

theorem light (off : ∀ a, x ≠ p a) (close : dist x y ≤ gap p x / 2) (dp : 0 < δ)
    (bound : |q i| ≤ 2 * δ * gap p x * slope p q x * dist x (p a)^2) :
    ‖force (q i) y (p a)‖ ≤ 8 * δ * gap p x * slope p q x ∧
      ∀ v, ‖jac (q i) y (p a) v‖ ≤ 64 * δ * slope p q x * ‖v‖ := by
  have gp := gap_pos off
  have sy := offsite off close a
  have rp := dist_pos.mpr sy
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have hi : |q i| ≤ 8 * δ * gap p x * slope p q x * dist y (p a)^2 :=
    bound.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (far close a) 2)
      (by positivity)).trans_eq (by ring))
  refine ⟨?_,fun v => (RayEuler.norm_le sy _ _).trans ?_⟩
  · rw [force,WeakSite.norm_source _ (sub_ne_zero.mpr sy),← dist_eq_norm,
      div_le_iff₀ (by positivity)]
    exact hi
  have cost : RayEuler.mass (q i) y (p a) ≤ 16 * δ * slope p q x := by
    rw [RayEuler.mass,div_le_iff₀ (by positivity)]
    apply hi.trans
    have cmp := (nearest p x a).trans (far close a)
    exact (mul_le_mul_of_nonneg_left cmp
      (show 0 ≤ 8 * δ * slope p q x * dist y (p a)^2 by positivity)).trans_eq
        (by ring) |>.trans' (le_of_eq (by ring))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cost (norm_nonneg v))
    (by norm_num)).trans_eq (by ring)

theorem short (best : Best p q i j) (hp : Function.Injective p)
    (off : ∀ a, x ≠ p a) (close : dist x y ≤ gap p x / 2) (dp : 0 < δ)
    (edge : dist (p i) (p j) ≤ δ * gap p x) :
    ‖change (q i) y (p j) (p i)‖ ≤ 64 * δ * gap p x * slope p q x ∧
    ∀ v, ‖response (q i) y (p j) (p i) v‖ ≤ 384 * δ * slope p q x * ‖v‖ := by
  have gp := gap_pos off
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  let r := RaySignedPair.radius y (p j) (p i)
  have atLeast : gap p x ≤ 2 * r := by
    rw [show r = min (dist y (p j)) (dist y (p i)) from rfl,
      mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((nearest p x j).trans (far close j)) ((nearest p x i).trans (far close i))
  have rp : 0 < r := by linarith
  have pay : |q i| ≤ slope p q x * (2 * r)^3 := by
    obtain ⟨a,ends,eq⟩ : ∃ a, (a = i ∨ a = j) ∧ r = dist y (p a) := by
      rcases min_choice (dist y (p j)) (dist y (p i)) with h|h
      · exact ⟨j,Or.inr rfl,h⟩
      · exact ⟨i,Or.inl rfl,h⟩
    rw [eq]
    exact ((JointWeakDeletePair.mass best hp ends).trans (unit off q a)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (far close a) _) sn)
  have cost : size (q i) (p j) (p i) r ≤ 8 * δ * gap p x * slope p q x := by
    rw [RaySignedPair.size,dist_comm (p j),div_le_iff₀ (by positivity)]
    exact (mul_le_mul pay edge dist_nonneg (by positivity)).trans_eq (by ring)
  obtain ⟨h,k⟩ := RaySignedPair.pair (x := y) (a := p j) (b := p i) (q i) rp le_rfl
  have norm : ‖response (q i) y (p j) (p i)‖ ≤ 384 * δ * slope p q x := by
    apply le_of_mul_le_mul_right _ rp
    refine k.trans ((mul_le_mul_of_nonneg_left cost (by norm_num)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left atLeast
      (show 0 ≤ δ * slope p q x by positivity)]
  refine ⟨h.trans ((mul_le_mul_of_nonneg_left cost (by norm_num)).trans_eq (by ring)),?_⟩
  exact fun v => ((response (q i) y (p j) (p i)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right norm (norm_nonneg v))

theorem error (best : Best p q i j) (hp : Function.Injective p)
    (off : ∀ a, x ≠ p a) (dp : 0 < δ) (c : Cheap p q i j x δ) :
    Error p q (merge q i j) x δ := by
  intro y close
  have eq := offsite off close
  simp only [value,JointWeakDeleteMerge.derivative eq]
  rcases c with near|small
  · exact short best hp off close dp near
  have h := light off close dp (small j (Or.inr rfl))
  have k := light off close dp (small i (Or.inl rfl))
  constructor
  · unfold change
    linarith only [norm_sub_le (force (q i) y (p j)) (force (q i) y (p i)),h.1,k.1,
      norm_nonneg (force (q i) y (p i))]
  intro v
  rw [response,sub_apply]
  linarith only [norm_sub_le (jac (q i) y (p j) v) (jac (q i) y (p i) v),h.2 v,k.2 v,
    norm_nonneg (jac (q i) y (p i) v)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteError
