import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResponse

/-! # Central displacement implies uniform error

The actual norm at the original root controls both the force and
its derivative at every point in the closed half-gap ball. The test
works for arbitrary labels, including repeated positions and zeros.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSignal

open Electrostatics Conditioned Resolution.SplitScale RaySignedPair RayEuler
open JointWeakDeleteMerge JointWeakDeleteError

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {δ : ℝ} {x y : Space} {i j : Fin n}

def signal (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  ‖change (q i) x (p j) (p i)‖

omit [NeZero n] in
theorem central (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    signal p q i j x = ‖field p (merge q i j) x - field p q x‖ := by rw [value,signal]

theorem near (off : ∀ a, x ≠ p a) (dp : 0 < δ)
    (cost : |q i| * dist (p j) (p i) ≤
      δ * gap p x * slope p q x * RaySignedPair.radius x (p j) (p i)^3) :
    Error p q (merge q i j) x δ := by
  intro y close
  have gp := gap_pos off
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  let r := RaySignedPair.radius y (p j) (p i)
  have cmp : RaySignedPair.radius x (p j) (p i) ≤ 2*r := by
    unfold r RaySignedPair.radius
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min (far close j) (far close i)
  have low := (le_min (nearest p x j) (nearest p x i)).trans cmp
  have rp : 0 < r := by linarith only [gp,low]
  have price : RaySignedPair.size (q i) (p j) (p i) r ≤ 8 * δ * gap p x * slope p q x := by
    rw [RaySignedPair.size,div_le_iff₀ (by positivity)]
    have nn : 0 ≤ RaySignedPair.radius x (p j) (p i) := le_min dist_nonneg dist_nonneg
    exact cost.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cmp 3)
      (by positivity)).trans_eq (by ring))
  obtain ⟨f,d⟩ := RaySignedPair.pair (x := y) (a := p j) (b := p i) (q i) rp le_rfl
  have norm : ‖response (q i) y (p j) (p i)‖ ≤ 384 * δ * slope p q x := by
    apply le_of_mul_le_mul_right _ rp
    refine d.trans ((mul_le_mul_of_nonneg_left price (by norm_num)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ δ * slope p q x by positivity)]
  simp only [value,JointWeakDeleteMerge.derivative (offsite off close)]
  refine ⟨f.trans ((mul_le_mul_of_nonneg_left price (by norm_num)).trans_eq (by ring)),?_⟩
  exact fun v => ((response (q i) y (p j) (p i)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right norm (norm_nonneg v))

theorem small (off : ∀ a, x ≠ p a) (dp : 0 < δ)
    (cost : |q i| ≤ δ * gap p x * slope p q x * RaySignedPair.radius x (p j) (p i)^2) :
    Error p q (merge q i j) x δ := by
  intro y close
  have gp := gap_pos off
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have bound (a : Fin n) (ha : RaySignedPair.radius x (p j) (p i) ≤ dist x (p a)) :
      |q i| ≤ 2 * δ * gap p x * slope p q x * dist x (p a)^2 := by
    have nn : 0 ≤ RaySignedPair.radius x (p j) (p i) := le_min dist_nonneg dist_nonneg
    refine cost.trans (mul_le_mul ?_ (pow_le_pow_left₀ nn ha 2) (by positivity) (by positivity))
    linarith only [show 0 ≤ δ * gap p x * slope p q x by positivity]
  have h := light off close dp (bound j (min_le_left ..))
  have k := light off close dp (bound i (min_le_right ..))
  simp only [value,JointWeakDeleteMerge.derivative (offsite off close)]
  constructor
  · unfold change
    linarith only [norm_sub_le (force (q i) y (p j)) (force (q i) y (p i)),h.1,k.1,
      norm_nonneg (force (q i) y (p i))]
  intro v
  rw [response,sub_apply]
  linarith only [norm_sub_le (jac (q i) y (p j) v) (jac (q i) y (p i) v),h.2 v,k.2 v,
    norm_nonneg (jac (q i) y (p i) v)]

theorem uniform (off : ∀ a, x ≠ p a) (dp : 0 < δ)
    (cost : 2 * signal p q i j x ≤ δ * gap p x * slope p q x) :
    Error p q (merge q i j) x δ := by
  have rp : 0 ≤ RaySignedPair.radius x (p j) (p i) := le_min dist_nonneg dist_nonneg
  rcases JointWeakDeleteResponse.pair (q i) (off j) (off i) with h|h
  · exact near off dp (h.trans (mul_le_mul_of_nonneg_right cost (by positivity)))
  exact small off dp (h.trans (mul_le_mul_of_nonneg_right cost (by positivity)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSignal
