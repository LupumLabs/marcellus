import Max.Hypotheses.PolyMax.Witness.Test

/-! # A uniform error bound for the polarized derivative

Each summand of the polar form is linear in the direction and a product
of three affine factors in the position slots. Varying the three factors
in sequence gives a bound in terms of their sizes and the probe step.
-/

namespace Max.Hypotheses.PolyMax.Witness.Fast

open Finset Lift

set_option autoImplicit false

private theorem sum_bound {σ : Type*} [Fintype σ] {f : σ → ℚ} {C : ℚ}
    (h : ∀ i, |f i| ≤ C) : |∑ i, f i| ≤ Fintype.card σ * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => |f i|) C (fun i _ => h i)

private structure Slot (M δ x y : ℚ) : Prop where
  left : |x| ≤ M
  right : |y| ≤ M
  diff : |x - y| ≤ δ

private theorem cubic {M δ a b c x y z : ℚ} (ha : Slot M δ a x) (hb : Slot M δ b y)
    (hc : Slot M δ c z) : |a*b*c - x*y*z| ≤ 3 * M^2 * δ := by
  have hm := (abs_nonneg _).trans ha.left
  have hd := (abs_nonneg _).trans ha.diff
  rw [show a*b*c - x*y*z = (a-x)*b*c + x*(b-y)*c + x*y*(c-z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ δ*M*M + M*δ*M + M*M*δ := by
      gcongr
      all_goals first | exact ha.diff | exact hb.diff | exact hc.diff |
        exact ha.right | exact hb.right | exact hb.left | exact hc.left
    _ = _ := by ring

private theorem two_terms {u v A B C D K X Y : ℚ}
    (hu : |u| ≤ X) (hv : |v| ≤ Y) (hA : |A - B| ≤ K) (hC : |C - D| ≤ K) :
    |u*A + v*C - (u*B + v*D)| ≤ (X + Y) * K := by
  rw [show u*A + v*C - (u*B + v*D) = u*(A-B) + v*(C-D) by ring, add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hu hA (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hv hC (abs_nonneg _) ((abs_nonneg _).trans hv))

variable {ι : Type*} [Fintype ι] {p : ι → Fin 3 → ℚ} {q : ι → ℚ}
  {a b c x d : Coord ι → ℚ} {P Q D δ : ℚ}

/-- The force equations have one summand per site and the radial equations
have three. Both types have total absolute directional coefficient at most
four per summand before the charge and direction factors. -/
theorem polar_variation
    (hp : ∀ i j, |p i j| ≤ P) (hq : ∀ i, |q i| ≤ Q)
    (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (d0 : 0 ≤ D) (δ0 : 0 ≤ δ)
    (hx : ∀ i, |x i| + δ ≤ P)
    (ha : ∀ i, |a i - x i| ≤ δ) (hb : ∀ i, |b i - x i| ≤ δ)
    (hc : ∀ i, |c i - x i| ≤ δ) (hd : ∀ i, |d i| ≤ D) (k : Coord ι) :
    |polar p q a b c d k - polar p q x x x d k| ≤
      (Fintype.card ι * Q + 3) * (4 * D * (3 * (2*P)^2 * δ)) := by
  have slot {v : Coord ι → ℚ} (hv : ∀ i, |v i - x i| ≤ δ) (i : Coord ι) :
      Slot (2*P) δ (v i) (x i) := by
    have h := abs_sub_le (v i) (x i) 0
    rw [sub_zero, sub_zero] at h
    exact ⟨by linarith [hv i, hx i], by linarith [hx i], hv i⟩
  have diff {v : Coord ι → ℚ} (hv : ∀ i, |v i - x i| ≤ δ) (i : ι) (j : Fin 3) :
      Slot (2*P) δ (v (.inl j) - p i j) (x (.inl j) - p i j) := by
    have h := abs_sub_le (v (.inl j)) (x (.inl j)) 0
    rw [sub_zero, sub_zero] at h
    refine ⟨(abs_sub _ _).trans ?_, (abs_sub _ _).trans ?_, ?_⟩
    · linarith [hv (.inl j), hx (.inl j), hp i j]
    · linarith [hx (.inl j), hp i j]
    · rw [sub_sub_sub_cancel_right]
      exact hv _
  let K := 3 * (2*P)^2 * δ
  have k0 : 0 ≤ K := by unfold K; positivity
  cases k with
  | inl j =>
    simp only [polar, Sum.elim_inl, ← sum_sub_distrib]
    refine (sum_bound (C := Q * (4*D*K)) ?_).trans ?_
    · intro i
      rw [← mul_sub, abs_mul]
      refine mul_le_mul (hq i) ?_ (abs_nonneg _) q0
      have h := two_terms
        (show |3 * d (.inr i)| ≤ 3 * D by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 3)]
          exact mul_le_mul_of_nonneg_left (hd _) (by norm_num))
        (hd (.inl j))
        (cubic (slot ha (.inr i)) (slot hb (.inr i)) (diff hc i j))
        (cubic (slot ha (.inr i)) (slot hb (.inr i)) (slot hc (.inr i)))
      rw [show 3*D + D = 4*D by ring] at h
      convert! h using 2
      ring
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)
  | inr i =>
    simp only [polar, Sum.elim_inr, ← sum_sub_distrib]
    refine (sum_bound (C := 4*D*K) ?_).trans ?_
    · intro j
      have two (k) : |2 * d k| ≤ 2 * D := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 2)]
        exact mul_le_mul_of_nonneg_left (hd _) (by norm_num)
      have h := two_terms (two (.inr i)) (two (.inl j))
        (cubic (slot ha (.inr i)) (diff hb i j) (diff hc i j))
        (cubic (slot ha (.inr i)) (slot hb (.inr i)) (diff hc i j))
      rw [show 2*D + 2*D = 4*D by ring] at h
      convert! h using 2
      ring
    · rw [Fintype.card_fin, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Worst change in a defect coordinate between center and probe positions. -/
def variation (ι : Type*) [Fintype ι] (P Q M r : ℚ) : ℚ :=
  let n : ℚ := Fintype.card ι
  let D : ℚ := Fintype.card (Coord ι)
  D * (M * ((n*Q + 3) * (4 * D * (3 * (2*P)^2 * (D*r)))))

private theorem probe_step {σ : Type*} [Fintype σ] [DecidableEq σ]
    (y : σ → ℚ) {r : ℚ} (hr : 0 ≤ r) (k : σ × Bool) (i : σ) :
    |probe y r k i - y i| ≤ Fintype.card σ * r := by
  rw [probe, Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
  split_ifs <;> simp [abs_of_nonneg (show (0 : ℚ) ≤ Fintype.card σ * r by positivity)]
  positivity

variable [DecidableEq ι] {B : Box (Coord ι) ℚ} {M : ℚ}

theorem defect_variation
    (hp : ∀ i j, |p i j| ≤ P) (hq : ∀ i, |q i| ≤ Q)
    (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (hr : 0 < B.radius)
    (hx : ∀ i, |B.center i| + Fintype.card (Coord ι) * B.radius ≤ P)
    (hl : ∀ i j, |B.left i j| ≤ M)
    (a b c d : Coord ι × Bool) (i : Coord ι) :
    |defect p q B.left (probe B.center B.radius a) (probe B.center B.radius b)
        (probe B.center B.radius c) (probe 0 1 d) i -
      defect p q B.left B.center B.center B.center (probe 0 1 d) i| ≤
      variation ι P Q M B.radius := by
  have dir (k) : |probe (0 : Coord ι → ℚ) 1 d k| ≤ Fintype.card (Coord ι) := by
    simpa using probe_step (0 : Coord ι → ℚ) (r := 1) zero_le_one d k
  have part := polar_variation hp hq p0 q0 (by positivity) (by positivity) hx
    (probe_step _ hr.le a) (probe_step _ hr.le b) (probe_step _ hr.le c) dir
  simp only [defect, Pi.sub_apply, sub_sub_sub_cancel_left, applyRows]
  rw [abs_sub_comm, ← sum_sub_distrib]
  refine sum_bound fun j => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hl i j) (part j) (abs_nonneg _) ((abs_nonneg _).trans (hl i j))

end Max.Hypotheses.PolyMax.Witness.Fast
