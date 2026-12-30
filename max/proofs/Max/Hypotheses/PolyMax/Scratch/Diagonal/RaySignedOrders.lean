import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedCloud

/-! # Four homogeneous orders after signed transport

The endpoint assignment uses the same four orders as the anchored
cluster test. The inner transports augment order −3 and the far
transports augment order zero. At fixed cutoff every coefficient in
the envelope is independent of the observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedOrders

open Electrostatics RaySignedPlan RaySignedCloud RaySplit RayDipoleInside
open RayCrossover
open RayDipoleOrders (order)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
  {c x : Space} {s : Finset (Fin n)} {e M : ℝ}

structure Budget (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (x c : Space) (s : Finset (Fin n)) (M : ℝ) : Prop where
  base : RayDipoleBounds.Budget p q x c s M
  inside : carry p T s / dist x c ^ 3 ≤ M
  outside : far p T c s ≤ M

def envelope (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (c : Space) (s : Finset (Fin n)) :=
  ![8 * (RayDipoleInside.moment p q c s + carry p T s), |RayDipoleInside.net q s|,
    ‖bias p q c s‖ + 64 * far p T c s,grade p q c s]

def terms (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (x c : Space) (s : Finset (Fin n)) :=
  ![rest p q x c s + RaySignedCloud.value p T x (RaySignedCloud.inner T s),mono q x c s,
    bias p q c s + RaySignedCloud.value p T x (RaySignedCloud.inner T s)ᶜ,outside p q x c s]

theorem sum (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (x c : Space) (s : Finset (Fin n)) :
    field p (add q T) x = ∑ j, terms p q T x c s j := by
  rw [RaySignedCloud.split p q T x (RaySignedCloud.inner T s),
    field_sum p q x c s,Fin.sum_univ_four]
  simp [terms,rest]
  abel

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (c : Space) (s : Finset (Fin n)) (j : Fin 4) : 0 ≤ envelope p q T c s j := by
  fin_cases j
  · exact mul_nonneg (by norm_num) (add_nonneg (RayDipoleInside.nonneg ..) (carry_nonneg ..))
  · exact abs_nonneg _
  · exact add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (far_nonneg ..))
  exact grade_nonneg ..

theorem sizes (rp : 0 < dist x c) (p : Fin n → Space) (q : Fin n → ℝ)
    (T : Plan n l) (s : Finset (Fin n)) :
    RayPowers.amount order (envelope p q T c s) 3 (dist x c) =
      ![8 * (RayDipoleInside.moment p q c s / dist x c ^ 3 + carry p T s / dist x c ^ 3),
        |RayDipoleInside.net q s| / dist x c ^ 2,
        ‖bias p q c s‖ + 64 * far p T c s,dist x c * grade p q c s] := by
  funext j
  fin_cases j <;> simp [RayPowers.amount,RayDipoleOrders.order,envelope] <;> field_simp

theorem value (h : Layout p x c s) (q : Fin n → ℝ) (T : Plan n l)
    (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e) (j : Fin 4) :
    ‖terms p q T x c s j‖ ≤ RayPowers.amount order (envelope p q T c s) 3 (dist x c) j := by
  rw [sizes h.pos]
  fin_cases j
  · apply (norm_add_le ..).trans
    have d := RayDipoleInside.value h q
    rw [mul_div_assoc] at d
    change _ ≤ 8 * (_ + _)
    rw [mul_add]
    exact add_le_add d (near_force h T)
  · exact (RayDipoleInside.amount h.pos q s).le
  · exact (norm_add_le ..).trans (add_le_add le_rfl
      (RaySignedCloud.outer h T all (v := 0) (by rw [norm_zero]; exact h.pos.le)).1)
  exact (RaySplit.outer h q).1

theorem original (h : Layout p x c s) (b : Budget p q T x c s M)
    (hf : ‖field p (add q T) x‖ ≤ M) (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e) :
    ‖field p q x‖ ≤ 73 * M := by
  let v := RaySignedCloud.value p T x (RaySignedCloud.inner T s)
  let w := RaySignedCloud.value p T x (RaySignedCloud.inner T s)ᶜ
  have id : field p q x = field p (add q T) x - w - v := by
    rw [RaySignedCloud.split p q T x (RaySignedCloud.inner T s),add_sub_cancel_right,
      add_sub_cancel_right]
  have nw := (RaySignedCloud.outer h T all (v := 0)
    (by rw [norm_zero]; exact h.pos.le)).1
  rw [id]
  apply (norm_sub_le ..).trans
  linarith only [norm_sub_le (field p (add q T) x) w,hf,nw,near_force h T,b.inside,b.outside]

theorem cap (h : Layout p x c s) (b : Budget p q T x c s M)
    (hf : ‖field p (add q T) x‖ ≤ M) (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e)
    (j : Fin 4) :
    RayPowers.amount order (envelope p q T c s) 3 (dist x c) j ≤ 1024 * M := by
  rw [sizes h.pos]
  have mp := (norm_nonneg _).trans hf
  have step : M ≤ 73 * M := by linarith only [mp]
  have old : RayDipoleBounds.Budget p q x c s (73*M) :=
    ⟨b.base.total.trans step,b.base.first.trans step,b.base.exterior.trans step⟩
  fin_cases j
  · change 8 * (_ + _) ≤ _
    linarith only [b.base.first,b.inside,mp]
  · exact b.base.total.trans (by linarith only [mp])
  · change ‖bias p q c s‖ + 64 * far p T c s ≤ _
    linarith only [RayDipoleBounds.constant h old (original h b hf all),b.outside,mp]
  exact b.base.exterior.trans (by linarith only [mp])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedOrders
