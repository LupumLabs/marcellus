import Navier.Analysis.ShearWord

/-!
# Weighted mixed derivatives of the rescaled forcing

The clock coefficient vanishes at the evaluation point. The amplitude
coefficient there is small. Keep the two top-order derivatives visible
for absorption in the coupled estimates.
-/

namespace Navier.Shear.Nonlinear.Jet

open Set
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {p : ℝ × ℝ} {w : List Bool} {T ε a b C M : ℝ}

private theorem affine_bound {f : ℝ × ℝ → ℝ} {A : (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ p, fderiv ℝ f p = A) (ha : 0 ≤ a)
    (h : ∀ i : Bool, ‖A (if i then (0, 1) else (1, 0))‖ ≤ a * W [i])
    (hw : 0 < w.length) : ‖D w f p‖ ≤ a * W w := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton v i _ =>
    have fd : D [i] f = fun _ => A (if i then (0, 1) else (1, 0)) := by
      funext q
      simp only [D, hf]
    by_cases hv : v = []
    · rw [hv, List.nil_append, fd]
      exact h i
    rw [D_append, fd, D_const hv, norm_zero]
    exact mul_nonneg ha (W_pos _).le

private theorem ratio_bound (hT : T ∈ Icc (0.598 : ℝ) 0.7) (r : ℝ) (hw : 0 < w.length) :
    ‖D w (fun q => q.1 / T - r) p‖ ≤ 0.000002 * W w := by
  have ht : 0 < T := by linarith [hT.1]
  refine affine_bound (A := T⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) ?_ (by norm_num) ?_ hw
  · intro q
    simp only [fderiv_sub_const, div_eq_inv_mul]
    exact (T⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  intro i
  cases i
  · norm_num [W, Real.norm_eq_abs, abs_of_pos ht]
    rw [inv_le_comm₀ ht (by norm_num)]
    linarith [hT.1]
  · norm_num [W]

private theorem amp_bound (hw : 0 < w.length) : ‖D w Prod.snd p‖ ≤ 0.0000000001 * W w := by
  exact affine_bound (A := ContinuousLinearMap.snd ℝ ℝ ℝ) (fun q => fderiv_snd)
    (by norm_num) (by intro i; cases i <;> norm_num [W]) hw

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem product_bound {f : ℝ × ℝ → X} {g : ℝ × ℝ → Y}
    (B : X →L[ℝ] Y →L[ℝ] Z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hw : 0 < w.length) (h6 : w.length ≤ 6)
    (df : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u f p‖ ≤ a * W u)
    (dg : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u g p‖ ≤ b * W u) :
    ‖D w (fun q => B (f q) (g q)) p‖ ≤
      C * (‖D w f p‖ * ‖g p‖ + ‖f p‖ * ‖D w g p‖ + 64 * a * b * W w) := by
  have h := D_bilinear B ha hb hC hB hf hg hw h6 df dg
  refine (norm_le_norm_sub_add _ (B (D w f p) (g p) + B (f p) (D w g p))).trans ?_
  exact (add_le_add h ((norm_add_le _ _).trans (add_le_add (hB _ _) (hB _ _)))).trans_eq
    (by ring)

private theorem smul_bound {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → X}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hw : 0 < w.length) (h6 : w.length ≤ 6)
    (df : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u f p‖ ≤ a * W u)
    (dg : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u g p‖ ≤ b * W u) :
    ‖D w (fun q => f q • g q) p‖ ≤
      ‖D w f p‖ * ‖g p‖ + ‖f p‖ * ‖D w g p‖ + 64 * a * b * W w := by
  have h := product_bound (ContinuousLinearMap.lsmul ℝ ℝ) ha hb zero_le_one
    (fun x y => by rw [one_mul]; exact (norm_smul x y).le) hf hg hw h6 df dg
  rw [one_mul] at h
  exact h

private theorem coeff_bound (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hε : |ε| ≤ 0.00000129)
    (hw : 0 < w.length) (h6 : w.length ≤ 6) :
    ‖D w (fun q => q.1 / T * q.2) (T, ε)‖ ≤ 0.00000000011 * W w := by
  have ht : 0 < T := by linarith [hT.1]
  have hr {u : List Bool} (hu : 0 < u.length) :
      ‖D u (fun q => q.1 / T) (T, ε)‖ ≤ 0.000002 * W u := by
    simpa only [sub_zero] using ratio_bound (p := (T, ε)) hT 0 hu
  have h := smul_bound (a := 0.000002) (b := 0.0000000001) (by norm_num) (by norm_num)
    (f := fun q => q.1 / T) (g := Prod.snd) (p := (T, ε)) (by fun_prop) (by fun_prop)
    hw h6 (fun _ hu _ => hr hu) (fun _ hu _ => amp_bound hu)
  refine h.trans ?_
  rw [div_self ht.ne', norm_one, one_mul, Real.norm_eq_abs ε]
  have hw' := W_pos w
  have h1 := mul_le_mul (hr hw) hε (abs_nonneg _) (by positivity)
  linarith only [h1, amp_bound (p := (T, ε)) hw, hw']

variable {L : X →L[ℝ] X} {B : X →ₗ[ℝ] X →ₗ[ℝ] X} {x y : ℝ × ℝ → X}

private theorem clock_bound (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hb : 0 ≤ b) (hL : ‖L‖ ≤ 36)
    (sy : ContDiffAt ℝ ∞ y (T, ε)) (hy : ‖y (T, ε)‖ ≤ M)
    (hw : 0 < w.length) (h6 : w.length ≤ 6)
    (dy : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u y (T, ε)‖ ≤ b * W u) :
    ‖D w (fun q => (q.1 / T - 1) • L (y q)) (T, ε)‖ ≤
      0.000002 * 36 * (M + 64 * b) * W w := by
  have ht : 0 < T := by linarith [hT.1]
  have hLy : ‖L (y (T, ε))‖ ≤ 36 * M :=
    (L.le_opNorm _).trans (mul_le_mul hL hy (norm_nonneg _) (by norm_num))
  have dLy (u : List Bool) (hu : 0 < u.length) (hul : u.length < w.length) :
      ‖D u (fun q => L (y q)) (T, ε)‖ ≤ 36 * b * W u := by
    rw [D_clm u L sy, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul hL (dy u hu hul) (norm_nonneg _) (by norm_num))
  have h := smul_bound (a := 0.000002) (by norm_num) (by positivity)
    (f := fun q => q.1 / T - 1) (by fun_prop) (by fun_prop) hw h6
    (fun u hu _ => ratio_bound hT 1 hu) dLy
  refine h.trans ?_
  rw [div_self ht.ne', sub_self, norm_zero, zero_mul, add_zero]
  exact (add_le_add_left (mul_le_mul (ratio_bound hT 1 hw) hLy (norm_nonneg _)
    (mul_nonneg (by norm_num) (W_pos _).le)) _).trans_eq (by ring)

private theorem interaction_bound (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hε : |ε| ≤ 0.00000129)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hB : ∀ a v, ‖B a v‖ ≤ C * ‖a‖ * ‖v‖)
    (sx : ContDiffAt ℝ ∞ x (T, ε)) (sy : ContDiffAt ℝ ∞ y (T, ε))
    (hx : ‖x (T, ε)‖ ≤ 250) (hy : ‖y (T, ε)‖ ≤ M)
    (hw : 0 < w.length) (h6 : w.length ≤ 6)
    (dx : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u x (T, ε)‖ ≤ 1 * W u)
    (dy : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u y (T, ε)‖ ≤ b * W u) :
    ‖D w (fun q => (q.1 / T * q.2) • B (x q) (y q)) (T, ε)‖ ≤
      0.00000129 * C * (M * ‖D w x (T, ε)‖ + 250 * ‖D w y (T, ε)‖) +
      (0.00000129 * 64 * C * b + 0.00000000011 * C *
        (250 * M + 64 * (M + 250 * b + 64 * b))) * W w := by
  have ht : 0 < T := by linarith [hT.1]
  have hM := (norm_nonneg _).trans hy
  let A := B.mkContinuous₂ C hB
  let z := fun q => A (x q) (y q)
  have sz : ContDiffAt ℝ ∞ z (T, ε) := by unfold z; fun_prop
  have hz : ‖z (T, ε)‖ ≤ C * 250 * M := (hB _ _).trans (by gcongr)
  have du (u : List Bool) (hu : 0 < u.length) (hul : u.length ≤ w.length) :
      ‖D u z (T, ε)‖ ≤ C * (‖D u x (T, ε)‖ * M + 250 * ‖D u y (T, ε)‖ + 64 * b * W u) := by
    refine (product_bound A zero_le_one hb hC hB sx sy hu (hul.trans h6)
      (fun v hv h => dx v hv (h.trans_le hul)) (fun v hv h => dy v hv (h.trans_le hul))).trans ?_
    rw [mul_one]
    gcongr
  have dz (u : List Bool) (hu : 0 < u.length) (hul : u.length < w.length) :
      ‖D u z (T, ε)‖ ≤ C * (M + 250 * b + 64 * b) * W u := by
    refine (du u hu hul.le).trans ?_
    calc
      _ ≤ C * (1 * W u * M + 250 * (b * W u) + 64 * b * W u) := by
        gcongr
        · exact dx u hu hul
        · exact dy u hu hul
      _ = _ := by ring
  have h := smul_bound (a := 0.00000000011) (by norm_num) (by positivity)
    (f := fun q => q.1 / T * q.2) (by fun_prop) sz hw h6
    (fun u hu hl => coeff_bound hT hε hu (hl.le.trans h6)) dz
  refine h.trans ?_
  rw [div_self ht.ne', one_mul, Real.norm_eq_abs ε]
  have h1 := mul_le_mul (coeff_bound hT hε hw h6) hz (norm_nonneg _)
    (mul_nonneg (by norm_num) (W_pos _).le)
  have h2 := mul_le_mul hε (du w hw le_rfl) (norm_nonneg _) (by norm_num)
  exact (add_le_add_left (add_le_add h1 h2) _).trans_eq (by ring)

theorem forcing_bound (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hε : |ε| ≤ 0.00000129)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hL : ‖L‖ ≤ 36)
    (hB : ∀ a v, ‖B a v‖ ≤ C * ‖a‖ * ‖v‖)
    (sx : ContDiffAt ℝ ∞ x (T, ε)) (sy : ContDiffAt ℝ ∞ y (T, ε))
    (hx : ‖x (T, ε)‖ ≤ 250) (hy : ‖y (T, ε)‖ ≤ M)
    (hw : 0 < w.length) (h6 : w.length ≤ 6)
    (dx : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u x (T, ε)‖ ≤ 1 * W u)
    (dy : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u y (T, ε)‖ ≤ b * W u) :
    ‖D w (fun q => (q.1 / T - 1) • L (y q) + (q.1 / T * q.2) • B (x q) (y q)) (T, ε)‖ ≤
      0.00000129 * C * (M * ‖D w x (T, ε)‖ + 250 * ‖D w y (T, ε)‖) +
      (0.000002 * 36 * (M + 64 * b) + 0.00000129 * 64 * C * b +
        0.00000000011 * C * (250 * M + 64 * (M + 250 * b + 64 * b))) * W w := by
  have hs : ContDiffAt ℝ ∞ (fun q => (q.1 / T - 1) • L (y q)) (T, ε) := by fun_prop
  have hz : ContDiffAt ℝ ∞ (fun q => (q.1 / T * q.2) • B (x q) (y q)) (T, ε) := by
    change ContDiffAt ℝ ∞ (fun q => (q.1 / T * q.2) • B.mkContinuous₂ C hB (x q) (y q)) (T, ε)
    fun_prop
  rw [D_add w hs hz]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (clock_bound hT hb hL sy hy hw h6 dy)
    (interaction_bound hT hε hC hb hB sx sy hx hy hw h6 dx dy)).trans_eq (by ring)

end
end Navier.Shear.Nonlinear.Jet

/-- info: 'Navier.Shear.Nonlinear.Jet.forcing_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.forcing_bound
