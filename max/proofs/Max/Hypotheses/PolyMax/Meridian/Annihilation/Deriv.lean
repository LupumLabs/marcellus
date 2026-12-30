import Max.Hypotheses.PolyMax.Meridian.Annihilation.Rows
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Differentiation of the weighted rows

A derivative raises the distance exponent by two and inserts a
displacement, which is affine in the site coordinate. Keep arbitrary
smooth vector factors so the recursion also handles their derivatives.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Annihilation

open Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a q : Fin m → ℝ} {x : Space}

theorem axis_smul (t : ℝ) : axis t = t • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

private theorem single (p : ℕ) (c : ℝ) {y : Space} (hx : x ≠ y) :
    HasFDerivAt (fun z => c / dist z y ^ (2*p+3))
      ((-((2*p+3 : ℝ) * c) / dist x y ^ (2*(p+1)+3)) • innerSL ℝ (x-y)) x := by
  have hd := (dist_pos.mpr hx).ne'
  have hs := (hasStrictFDerivAt_norm_sq (x-y)).comp x
    ((hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hn := hs.sqrt (by simpa [Function.comp_def, ← dist_eq_norm] using pow_ne_zero 2 hd)
  simp only [id_eq, Real.sqrt_sq dist_nonneg, ← dist_eq_norm] at hn
  have h := (hasStrictDerivAt_const (dist x y) c).div (hasStrictDerivAt_pow (2*p+3) _)
    (pow_ne_zero _ hd)
  convert! (h.comp_hasStrictFDerivAt x hn).hasFDerivAt using 1
  ext v
  simp
  field_simp
  ring

private theorem derivative (away : ∀ i, x ≠ axis (a i)) (q : Fin m → ℝ) (p l : ℕ) :
    HasFDerivAt (row a q p l)
      (row a q (p+1) (l+1) x • ((2*p+3 : ℝ) • innerSL ℝ (axis 1)) -
        row a q (p+1) l x • ((2*p+3 : ℝ) • innerSL ℝ x)) x := by
  have h := HasFDerivAt.fun_sum (u := univ) fun i _ => single p (q i * a i^l) (away i)
  convert! h using 1
  ext v
  simp only [row, sub_apply, _root_.sum_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, axis_smul (a i), real_inner_smul_left]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth (away : ∀ i, x ≠ axis (a i)) (q : Fin m → ℝ) (p l : ℕ)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiffAt ℝ k (row a q p l • f) x := by
  refine ContDiffAt.smul ?_ ((hf.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt)
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow _)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))

private def insert (p : ℕ) (g : Space → Space) (f : Space → E) (y : Space) : Space →L[ℝ] E :=
  ((2*p+3 : ℝ) • innerSL ℝ (g y)).smulRight (f y)

private theorem insert_smooth (p : ℕ) {g : Space → Space} (hg : ContDiff ℝ ∞ g)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (insert p g f) :=
  ContDiff.smulRight (((innerSL ℝ).contDiff.comp hg).const_smul (2*p+3 : ℝ)) hf

private theorem derivative_smul (away : ∀ i, x ≠ axis (a i)) (q : Fin m → ℝ) (p l : ℕ)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (row a q p l • f) =ᶠ[𝓝 x]
      row a q p l • fderiv ℝ f +
      (row a q (p+1) (l+1) • insert p (fun _ => axis 1) f -
       row a q (p+1) l • insert p id f) := by
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ axis (a i) :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
  filter_upwards [near] with y hy
  rw [((derivative hy q p l).smul (hf.differentiable (by simp) y).hasFDerivAt).fderiv]
  ext v
  simp [insert, sub_smul, smul_smul, mul_assoc]

/-- Any lower row, multiplied by an arbitrary smooth factor, has all
jets through the gap between its denominator level and the top level. -/
theorem Rows.jet {u b : ℝ} {K : ℕ} (h : Rows a q u b K)
    (away : ∀ i, plane (u,b) ≠ axis (a i)) {k p l : ℕ}
    (level : p + k ≤ K) (degree : l ≤ 2*p+1) {f : Space → E} (hf : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ k (row a q p l • f) (plane (u,b)) = 0 := by
  induction k generalizing E p l with
  | zero =>
    have van : row a q p l (plane (u,b)) = 0 := h.lower (by omega : p ≤ K) l degree
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, Pi.smul_apply', van, zero_smul, norm_zero]
  | succ k ih =>
    have df := hf.fderiv_right (m := ∞) (by simp)
    have e := insert_smooth p (g := fun _ => axis 1) contDiff_const hf
    have d := insert_smooth p (g := id) contDiff_id hf
    have der := derivative_smul away q p l hf
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_eq_zero,
      (der.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_add_apply (g := row a q (p+1) (l+1) • insert p (fun _ => axis 1) f -
        row a q (p+1) l • insert p id f) (smooth away q p l df k)
        ((smooth away q (p+1) (l+1) e k).sub (smooth away q (p+1) l d k)),
      iteratedFDeriv_sub_apply (smooth away q (p+1) (l+1) e k) (smooth away q (p+1) l d k),
      ih (p := p) (by omega) degree df,
      ih (p := p+1) (l := l+1) (by omega) (by omega) e,
      ih (p := p+1) (l := l) (by omega) (by omega) d, sub_zero, add_zero]

end
end Max.Hypotheses.PolyMax.Meridian.Annihilation
