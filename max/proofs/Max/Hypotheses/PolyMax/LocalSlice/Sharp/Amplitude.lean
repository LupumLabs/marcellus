import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Profile

/-! # Uniform separation of the two imaginary components

Homogenize the nodal polynomial in a scale s, then divide its imaginary
part by the common transverse coordinate. This quotient is continuous
even on the real axis, where it equals the derivative. On the compact
link of the two real-part equations neither quotient vanishes.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Electrostatics HarmonicJet Finset Polynomial Complex

set_option autoImplicit false
noncomputable section

variable {k : ℕ}

def product (a : Fin k → ℝ) (s x y : ℝ) (u : Finset (Fin k) := univ) : ℂ :=
  ∏ i ∈ u, ((x : ℂ) + I * y - ↑(s * a i))

private theorem real_product (a : Fin k → ℝ) (u : Finset (Fin k)) (s x : ℝ) :
    product a s x 0 u = ↑((Lagrange.nodal u (fun i => s * a i)).eval x) := by
  simp [product, Lagrange.eval_nodal]

private theorem quotient (a : Fin k → ℝ) (u : Finset (Fin k)) :
    ∃ b : ℝ × ℝ × ℝ → ℝ, Continuous b ∧
      (∀ s x y, (product a s x y u).im = b (s,x,y) * y) ∧
      ∀ s x, b (s,x,0) = (derivative (Lagrange.nodal u (fun i => s * a i))).eval x := by
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, continuous_const, by simp [product], by simp [Lagrange.nodal]⟩
  | @insert i u hi ih =>
    obtain ⟨b,cont,im,axis⟩ := ih
    refine ⟨fun z => (z.2.1 - z.1*a i) * b z + (product a z.1 z.2.1 z.2.2 u).re,
      ?_, fun s x y => ?_, fun s x => ?_⟩
    · unfold product
      fun_prop
    · rw [show product a s x y (insert i u) =
        ((x : ℂ) + I * y - ↑(s * a i)) * product a s x y u from prod_insert hi,
        mul_im, im]
      simp
      ring
    · dsimp only
      rw [axis, real_product, ofReal_re, Lagrange.nodal_insert_eq_nodal hi]
      simp
      ring

def firstReal (a : Fin k → ℝ) (i : Fin 3) (u : ℝ × V) :=
  (product a u.1 (u.2 i) (u.2 1)).re

private theorem axis_mem {a : Fin k → ℝ} {s x : ℝ}
    (h : (product a s x 0).re = 0) : ∃ i, x = s * a i := by
  rw [real_product, ofReal_re, Lagrange.eval_nodal, prod_eq_zero_iff] at h
  obtain ⟨i,_,hi⟩ := h
  exact ⟨i, sub_eq_zero.mp hi⟩

private theorem product_smul (a : Fin k → ℝ) (i : Fin 3) (u : ℝ × V) (r : ℝ) :
    product a (r • u).1 ((r • u).2 i) ((r • u).2 1) =
      ↑(r^k) * product a u.1 (u.2 i) (u.2 1) := by
  have e (j : Fin k) :
      (↑((r • u).2 i) : ℂ) + I * ↑((r • u).2 1) - ↑((r • u).1 * a j) =
        ↑r * (↑(u.2 i) + I * ↑(u.2 1) - ↑(u.1 * a j)) := by
    simp
    ring
  unfold product
  simp_rw [e, prod_mul_distrib]
  simp

theorem amplitude {a : Fin k → ℝ} (inj : Function.Injective a) (lower : ℝ) :
    ∃ β : ℝ, lower < β ∧ ∀ (s : ℝ) (v : V),
      (product a s (v 0) (v 1)).re = 0 → (product a s (v 2) (v 1)).re = 0 →
      (product a s (v 0) (v 1)).im + β * (product a s (v 2) (v 1)).im = 0 → v 1 = 0 := by
  obtain ⟨b,cont,im,axis⟩ := quotient a univ
  let K := Metric.sphere (0 : ℝ × V) 1 ∩ {u | firstReal a 0 u = 0 ∧ firstReal a 2 u = 0}
  have compact : IsCompact K := by
    have h (i) : Continuous (firstReal a i) := by unfold firstReal product; fun_prop
    exact (isCompact_sphere _ _).inter_right
      ((isClosed_eq (h 0) continuous_const).inter (isClosed_eq (h 2) continuous_const))
  let B (i : Fin 3) (u : ℝ × V) := b (u.1,u.2 i,u.2 1)
  have smooth (i) : Continuous (B i) := by unfold B; fun_prop
  have nz (u : ℝ × V) (hu : u ∈ K) : B 2 u ≠ 0 := by
    obtain ⟨hu, h0, h2⟩ := hu
    change (product a u.1 (u.2 0) (u.2 1)).re = 0 at h0
    change (product a u.1 (u.2 2) (u.2 1)).re = 0 at h2
    by_cases hz : u.2 1 = 0
    · rw [hz] at h0 h2
      obtain ⟨i,hi⟩ := axis_mem h0
      obtain ⟨j,hj⟩ := axis_mem h2
      have sn : u.1 ≠ 0 := by
        intro e
        have zero : u = 0 := by
          refine Prod.ext e (funext fun l => ?_)
          fin_cases l
          · simpa [e] using hi
          · exact hz
          · simpa [e] using hj
        simp [zero] at hu
      unfold B
      rw [hz, axis, hj,
        Lagrange.eval_nodal_derivative_eval_node_eq (v := fun i => u.1 * a i) (mem_univ j)]
      exact Lagrange.eval_nodal_not_at_node fun l hl =>
        fun eq => (mem_erase.mp hl).1 (inj (mul_left_cancel₀ sn eq.symm))
    · intro e
      have h : product a u.1 (u.2 2) (u.2 1) = 0 :=
        Complex.ext h2 ((im _ _ _).trans (by change B 2 u * _ = 0; rw [e,zero_mul]))
      obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h
      exact hz (by simpa using congrArg Complex.im hi)
  have cc : ContinuousOn (fun u => -B 0 u / B 2 u) K :=
    (smooth 0).neg.continuousOn.div (smooth 2).continuousOn nz
  obtain ⟨c,hc⟩ := (compact.image_of_continuousOn cc).bddAbove
  obtain ⟨β,hβ⟩ := exists_gt (max lower c)
  refine ⟨β, (le_max_left _ _).trans_lt hβ, fun s v h0 h2 h => ?_⟩
  by_contra hv
  let u := (s,v)
  have un : 0 < ‖u‖ := norm_pos_iff.mpr (fun e => hv (congrArg (fun z : ℝ × V => z.2 1) e))
  let r := ‖u‖⁻¹
  let w := r • u
  have re (i) : firstReal a i w = r^k * firstReal a i u := by
    unfold firstReal w
    rw [product_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hw : w ∈ K := by
    refine ⟨mem_sphere_zero_iff_norm.mpr (by simp [w,r,norm_smul,un.ne']), ?_, ?_⟩
    · rw [re, show firstReal a 0 u = 0 from h0, mul_zero]
    · rw [re, show firstReal a 2 u = 0 from h2, mul_zero]
  have im' (i) : B i w * w.2 1 = r^k * (product a s (v i) (v 1)).im := by
    unfold B w
    rw [← im, product_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have wn : w.2 1 ≠ 0 := mul_ne_zero (inv_ne_zero un.ne') hv
  have eq : -B 0 w / B 2 w = β := by
    apply (div_eq_iff (nz w hw)).mpr
    apply mul_right_cancel₀ wn
    rw [neg_mul, mul_assoc, im', im']
    linear_combination -r^k * h
  exact ((le_max_right _ _).trans_lt hβ).not_ge (hc ⟨w,hw,eq⟩)

end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
