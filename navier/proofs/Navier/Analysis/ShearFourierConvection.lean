import Navier.Analysis.ShearFourierReality
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Ring

/-!
# Ordered Fourier forcing on Wiener trajectories

The input trajectories store weighted coefficients. The output is a source,
before projection and time integration, with no weight in its norm.
Opposite Fourier modes pair bilinearly for real fields.
-/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

/-- Opposite modes pair without complex conjugation. -/
def pair (u v : Vec) : ℂ := ∑ j, u j * v j

theorem pair_le (u v : Vec) : ‖pair u v‖ ≤ ‖u‖ * ‖v‖ := by
  unfold pair
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem pair_add_left (u v w : Vec) : pair (u + v) w = pair u w + pair v w := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (u v w : Vec) : pair u (v + w) = pair u v + pair u w := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_smul_left (c : ℂ) (u v : Vec) : pair (c • u) v = c * pair u v := by
  simp [pair, Finset.mul_sum, mul_assoc]

theorem pair_smul_right (c : ℂ) (u v : Vec) : pair u (c • v) = c * pair u v := by
  simp [pair, Finset.mul_sum, mul_left_comm]

theorem pair_comm (u v : Vec) : pair u v = pair v u := by
  simp [pair, mul_comm]

/-- The ordered `-(u · ∇)v` contribution, with derivative on the second mode. -/
def Bmode (_l m : K) : Vec →ₗ[ℂ] Vec →ₗ[ℂ] Vec :=
  LinearMap.mk₂ ℂ (fun u v => (-Complex.I * pair (freq m) u) • v)
    (by intros; rw [pair_add_right, mul_add, add_smul])
    (by intros; rw [pair_smul_right, mul_left_comm, mul_smul])
    (by intros; rw [smul_add])
    (by intros; rw [smul_comm])

/-- Backward Duhamel forcing, with both terms of the transposed linearization. -/
def Amode (l m : K) : Vec →ₗ[ℂ] Vec →ₗ[ℂ] Vec :=
  LinearMap.mk₂ ℂ
    (fun u p => (Complex.I * pair (freq m) u) • p - (Complex.I * pair u p) • freq l)
    (by intros; rw [pair_add_right, pair_add_left, mul_add, mul_add, add_smul, add_smul]; abel)
    (by intro c u p; rw [pair_smul_right, pair_smul_left, mul_left_comm,
      mul_left_comm Complex.I c, mul_smul c, mul_smul c, smul_sub])
    (by intros; rw [pair_add_right, mul_add, smul_add, add_smul]; abel)
    (by intro c u p; rw [pair_smul_right, mul_left_comm Complex.I c, mul_smul c, smul_sub,
      smul_comm _ c])

theorem Bmode_apply (l m : K) (u v : Vec) :
    Bmode l m u v = (-Complex.I * pair (freq m) u) • v := rfl

theorem Amode_apply (l m : K) (u p : Vec) :
    Amode l m u p = (Complex.I * pair (freq m) u) • p -
      (Complex.I * pair u p) • freq l := rfl

/-- At a closed triad, solenoidality of the advecting field transfers the
derivative to the adjoint field. The other ordering differentiates the base field. -/
theorem triad_adjoint (l m n : K) (u p x : Vec) (h : l + m + n = 0)
    (hu : pair (freq l) u = 0) :
    pair x (Amode l m u p) = pair (Bmode l n u x) p + pair (Bmode n l x u) p := by
  have hf : freq l + freq m + freq n = 0 := by
    have e : ∀ a b, freq (a + b) = freq a + freq b := by
      intro a b
      ext i
      fin_cases i <;> simp [freq]
    rw [← e, ← e, h]
    ext i
    fin_cases i <;> simp [freq]
  have hn : pair (freq n) u = -pair (freq m) u := by
    have hz : pair (freq l + freq m + freq n) u = 0 := by rw [hf]; simp [pair]
    rw [pair_add_left, pair_add_left, hu, zero_add] at hz
    exact eq_neg_of_add_eq_zero_right hz
  rw [Amode_apply, sub_eq_add_neg, ← neg_one_smul ℂ, pair_add_right, pair_smul_right,
    pair_smul_right, pair_smul_right, Bmode_apply, Bmode_apply, pair_smul_left,
    pair_smul_left, hn, pair_comm x (freq l)]
  ring

theorem Bmode_le (l m : K) (u v : Vec) :
    ‖Bmode l m u v‖ ≤ wt l * wt m * ‖u‖ * ‖v‖ := by
  rw [Bmode_apply, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have he : ‖freq m‖ ≤ wt l * wt m :=
    (freq_le m).trans (le_mul_of_one_le_left (wt_pos m).le (one_le_wt l))
  exact mul_le_mul_of_nonneg_right ((pair_le _ _).trans (by gcongr)) (norm_nonneg _)

theorem Amode_le (l m : K) (u p : Vec) :
    ‖Amode l m u p‖ ≤ 2 * (wt l * wt m) * ‖u‖ * ‖p‖ := by
  rw [Amode_apply, two_mul, add_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Bmode_apply, norm_smul, norm_mul, norm_neg] using Bmode_le l m u p
  · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, mul_comm, mul_assoc (wt l * wt m)]
    have he : ‖freq l‖ ≤ wt l * wt m :=
      (freq_le l).trans (le_mul_of_one_le_right (wt_pos l).le (one_le_wt m))
    exact mul_le_mul he (pair_le _ _) (norm_nonneg _) (mul_nonneg (wt_pos l).le (wt_pos m).le)

variable {T : ℝ}

/-- Reindex the absolute double sum from output and first input to both inputs. -/
private def modes : K × K ≃ K × K where
  toFun r := (r.2, r.1 - r.2)
  invFun r := (r.1 + r.2, r.1)
  left_inv _ := Prod.ext (add_sub_cancel _ _) rfl
  right_inv _ := Prod.ext rfl (add_sub_cancel_left _ _)

private structure Kernel (C : ℝ) where
  mode : K → K → Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec
  nonneg : 0 ≤ C
  bound : ∀ l m u v, ‖mode l m u v‖ ≤ C * (wt l * wt m) * ‖u‖ * ‖v‖

namespace Kernel

variable {C : ℝ} (F : Kernel C)

private def term (l m : K) : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Path T :=
  LinearMap.mk₂ ℝ (fun x y =>
    ⟨fun t => F.mode l m (coeff l x t) (coeff m y t), by
      let f := (F.mode l m).mkContinuous₂ _ (F.bound l m)
      exact (f.continuous.comp (coeff l x).continuous).clm_apply (coeff m y).continuous⟩)
    (by intros; ext1 t; simp [map_add])
    (by intros; ext1 t; simp [map_smul])
    (by intros; ext1 t; simp [map_add])
    (by intros; ext1 t; simp [map_smul])

private theorem term_le (x y : Series T) (l m : K) :
    ‖F.term l m x y‖ ≤ C * (‖x l‖ * ‖y m‖) := by
  have hc := F.nonneg
  have hl := wt_pos l
  have hm := wt_pos m
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  refine (F.bound l m (coeff l x t) (coeff m y t)).trans ?_
  calc
    _ ≤ C * (wt l * wt m) * ‖coeff l x‖ * ‖coeff m y‖ := by
      gcongr <;> exact ContinuousMap.norm_coe_le_norm _ _
    _ = C * (‖x l‖ * ‖y m‖) := by rw [← coeff_norm, ← coeff_norm m]; ring

private theorem majorant (x y : Series T) :
    Summable (fun r : K × K => ‖F.term r.2 (r.1 - r.2) x y‖) ∧
    (∑' r : K × K, ‖F.term r.2 (r.1 - r.2) x y‖) ≤ C * ‖x‖ * ‖y‖ := by
  let g := fun r : K × K => ‖x r.1‖ * ‖y r.2‖
  have hg : Summable g := (series_summable x).mul_of_nonneg (series_summable y)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs := modes.summable_iff.mpr (hg.mul_left C)
  have hb (r : K × K) : ‖F.term r.2 (r.1 - r.2) x y‖ ≤ C * g (modes r) :=
    F.term_le x y _ _
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  refine ⟨ha, (ha.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [modes.tsum_eq (fun r => C * g r), hg.tsum_mul_left,
    ← (series_summable x).tsum_mul_tsum (series_summable y) hg, tsum_norm, tsum_norm, mul_assoc]

private theorem row (x y : Series T) (k : K) :
    Summable fun l => ‖F.term l (k - l) x y‖ :=
  (F.majorant x y).1.prod_factor k

private def value (x y : Series T) : Series T :=
  seriesOf (fun k => ∑' l, F.term l (k - l) x y)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_tsum_le_tsum_norm (F.row x y k)) (F.majorant x y).1.prod)

private theorem value_apply (x y : Series T) (k : K) :
    F.value x y k = ∑' l, F.term l (k - l) x y := rfl

private def conv : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Series T :=
  LinearMap.mk₂ ℝ F.value
    (by
      intro x z y
      apply lp.ext
      funext k
      simp only [lp.coeFn_add, Pi.add_apply, value_apply, map_add, LinearMap.add_apply]
      exact (F.row x y k).of_norm.tsum_add (F.row z y k).of_norm)
    (by
      intro c x y
      apply lp.ext
      funext k
      simp only [lp.coeFn_smul, Pi.smul_apply, value_apply, map_smul, LinearMap.smul_apply]
      exact (F.row x y k).of_norm.tsum_const_smul c)
    (by
      intro x y z
      apply lp.ext
      funext k
      simp only [lp.coeFn_add, Pi.add_apply, value_apply, map_add]
      exact (F.row x y k).of_norm.tsum_add (F.row x z k).of_norm)
    (by
      intro c x y
      apply lp.ext
      funext k
      simp only [lp.coeFn_smul, Pi.smul_apply, value_apply, map_smul]
      exact (F.row x y k).of_norm.tsum_const_smul c)

private theorem conv_le (x y : Series T) : ‖F.conv x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨hs, hb⟩ := F.majorant x y
  rw [hs.tsum_prod] at hb
  rw [← tsum_norm]
  refine ((series_summable (F.conv x y)).tsum_le_tsum ?_ hs.prod).trans hb
  intro k
  change ‖F.value x y k‖ ≤ _
  rw [value_apply]
  exact norm_tsum_le_tsum_norm (F.row x y k)

private theorem conv_apply (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    F.conv x y k t = ∑' l, F.mode l (k - l) (coeff l x t) (coeff (k - l) y t) :=
  (ContinuousMap.tsum_apply (F.row x y k).of_norm t).symm

private theorem summable (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    Summable fun l => F.mode l (k - l) (coeff l x t) (coeff (k - l) y t) :=
  ContinuousMap.summable_apply (F.row x y k).of_norm t

private theorem hermitian (h : ∀ l m u v, reflect (F.mode l m u v) =
    F.mode (-l) (-m) (reflect u) (reflect v))
    {x y : Series T} (hx : Hermitian x) (hy : Hermitian y) : Hermitian (F.conv x y) := by
  intro k t
  rw [conv_apply, conv_apply]
  have hs := (LinearMap.toContinuousLinearMap reflect).map_tsum (F.summable x y k t)
  refine hs.trans ?_
  rw [← (Equiv.neg K).tsum_eq (fun l =>
    F.mode l (-k - l) (coeff l x t) (coeff (-k - l) y t))]
  refine tsum_congr fun l => ?_
  change reflect (F.mode l (k - l) _ _) =
    F.mode (-l) (-k - -l) (coeff (-l) x t) (coeff (-k - -l) y t)
  rw [h, hx.coeff_apply, hy.coeff_apply, neg_sub, neg_sub_neg]

end Kernel

private def forward : Kernel 1 where
  mode l m := (Bmode l m).restrictScalars₁₂ ℝ ℝ
  nonneg := zero_le_one
  bound l m u v := by rw [one_mul]; exact Bmode_le l m u v

private def backward : Kernel 2 where
  mode l m := (Amode l m).restrictScalars₁₂ ℝ ℝ
  nonneg := zero_le_two
  bound := Amode_le

/-- Unprojected forward source. -/
def B : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Series T := forward.conv

/-- Unprojected source integrated from the final time backwards. -/
def A : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Series T := backward.conv

theorem B_le (x y : Series T) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [one_mul, B] using forward.conv_le x y

theorem A_le (x y : Series T) : ‖A x y‖ ≤ 2 * ‖x‖ * ‖y‖ := backward.conv_le x y

theorem B_apply (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    B x y k t = ∑' l, Bmode l (k - l) (coeff l x t) (coeff (k - l) y t) :=
  forward.conv_apply x y k t

theorem A_apply (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    A x y k t = ∑' l, Amode l (k - l) (coeff l x t) (coeff (k - l) y t) :=
  backward.conv_apply x y k t

theorem B_summable (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    Summable fun l => ‖Bmode l (k - l) (coeff l x t) (coeff (k - l) y t)‖ :=
  (forward.summable x y k t).norm

theorem A_summable (x y : Series T) (k : K) (t : Set.Icc (0 : ℝ) T) :
    Summable fun l => ‖Amode l (k - l) (coeff l x t) (coeff (k - l) y t)‖ :=
  (backward.summable x y k t).norm

theorem reflect_pair (u v : Vec) : star (pair u v) = pair (reflect u) (reflect v) := by
  simp [pair, reflect_apply]

private theorem freq_neg (k : K) : freq (-k) = -freq k := by
  ext i
  fin_cases i <;> simp [freq]

theorem pair_neg (u v : Vec) : pair (-u) v = -pair u v := by
  simp [pair, Finset.sum_neg_distrib]

theorem reflect_Bmode (l m : K) (u v : Vec) :
    reflect (Bmode l m u v) = Bmode (-l) (-m) (reflect u) (reflect v) := by
  rw [Bmode_apply, Bmode_apply, reflect_smul, star_mul', reflect_pair, reflect_freq,
    freq_neg, pair_neg]
  simp

theorem reflect_Amode (l m : K) (u v : Vec) :
    reflect (Amode l m u v) = Amode (-l) (-m) (reflect u) (reflect v) := by
  rw [Amode_apply, Amode_apply, map_sub, reflect_smul, reflect_smul, star_mul', star_mul',
    reflect_pair, reflect_pair, reflect_freq, reflect_freq, freq_neg, freq_neg, pair_neg]
  simp

theorem Hermitian.B {x y : Series T} (hx : Hermitian x) (hy : Hermitian y) :
    Hermitian (B x y) := forward.hermitian reflect_Bmode hx hy

theorem Hermitian.A {x y : Series T} (hx : Hermitian x) (hy : Hermitian y) :
    Hermitian (A x y) := backward.hermitian reflect_Amode hx hy

/-- The individual interactions as time paths, before summing. -/
def Bterm (l m : K) : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Path T := forward.term l m

def Aterm (l m : K) : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Path T := backward.term l m

theorem Bterm_apply (l m : K) (x y : Series T) (t : Set.Icc (0 : ℝ) T) :
    Bterm l m x y t = Bmode l m (coeff l x t) (coeff m y t) := rfl

theorem Aterm_apply (l m : K) (x y : Series T) (t : Set.Icc (0 : ℝ) T) :
    Aterm l m x y t = Amode l m (coeff l x t) (coeff m y t) := rfl

/-- Absolute convergence holds even with the time supremum inside both sums. -/
theorem B_absolute (x y : Series T) :
    Summable (fun r : K × K => ‖Bterm r.2 (r.1 - r.2) x y‖) ∧
    (∑' r : K × K, ‖Bterm r.2 (r.1 - r.2) x y‖) ≤ ‖x‖ * ‖y‖ := by
  simpa only [Bterm, one_mul] using forward.majorant x y

theorem A_absolute (x y : Series T) :
    Summable (fun r : K × K => ‖Aterm r.2 (r.1 - r.2) x y‖) ∧
    (∑' r : K × K, ‖Aterm r.2 (r.1 - r.2) x y‖) ≤ 2 * ‖x‖ * ‖y‖ :=
  backward.majorant x y

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

/-- The second ordering survives even for a solenoidal triad with three
nonzero frequencies. In this example the first ordering vanishes. -/
theorem second_ordering :
    ∃ (l m n : K) (u p x : Vec), l ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧ l + m + n = 0 ∧
      pair (freq l) u = 0 ∧ pair (freq m) p = 0 ∧ pair (freq n) x = 0 ∧
      pair (Bmode l n u x) p = 0 ∧ pair x (Amode l m u p) = -Complex.I := by
  refine ⟨(1,0), (0,1), (-1,-1), !₂[1,0,0], !₂[1,0,0], !₂[0,1,-1], ?_⟩
  norm_num [Prod.ext_iff, Bmode_apply, Amode_apply, pair, freq, Fin.sum_univ_three, third]

private def spike (k : K) (v : Vec) : Series T :=
  lp.single (E := fun _ : K => Path T) 1 k (.const _ v)

private theorem spike_norm (hT : 0 ≤ T) (k : K) (v : Vec) :
    ‖spike (T := T) k v‖ = ‖v‖ := by
  rw [spike, lp.norm_single (by simp)]
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  · exact ContinuousMap.norm_coe_le_norm (.const _ v) (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T)

private theorem spike_self (k : K) (hk : wt k = 1) (v : Vec) (t : Set.Icc (0 : ℝ) T) :
    coeff k (spike k v) t = v := by
  simp [spike, coeff, hk]

private theorem spike_ne {k l : K} (h : l ≠ k) (v : Vec) (t : Set.Icc (0 : ℝ) T) :
    coeff l (spike k v) t = 0 := by
  simp [spike, coeff, Pi.single_eq_of_ne h]

private theorem at_zero_le (x : Series T) (t : Set.Icc (0 : ℝ) T) : ‖x 0 t‖ ≤ ‖x‖ :=
  ((x 0).norm_coe_le_norm t).trans (lp.norm_apply_le_norm (by simp) x 0)

/-- The two estimates are attained on the ambient trajectory space, before
restricting inputs to solenoidal real fields or projecting the output. -/
theorem sharp (hT : 0 ≤ T) :
    ∃ x y : Series T, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖B x y‖ = 1 ∧ ‖A x y‖ = 2 := by
  let k : K := (1, 0)
  let v := freq k
  let x : Series T := spike k v
  let y : Series T := spike (-k) v
  let t : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hk : wt k = 1 := by norm_num [wt, d, k]
  have hmk : wt (-k) = 1 := by rw [wt_neg, hk]
  have hv : ‖v‖ = 1 := by norm_num [v, k, freq_norm, d]
  have hx : ‖x‖ = 1 := (spike_norm hT _ _).trans hv
  have hy : ‖y‖ = 1 := (spike_norm hT _ _).trans hv
  have hm : pair (freq (-k)) v = -1 := by norm_num [pair, v, freq, k, Fin.sum_univ_three, third]
  have hp : pair v v = 1 := by norm_num [pair, v, freq, k, Fin.sum_univ_three, third]
  refine ⟨x, y, hx, hy, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · simpa [hx, hy] using B_le x y
  · refine le_trans ?_ (at_zero_le (B x y) t)
    rw [B_apply, tsum_eq_single k]
    · rw [zero_sub, spike_self k hk, spike_self (-k) hmk, Bmode_apply, hm]
      simp [norm_smul, hv]
    · intro l hl
      rw [spike_ne hl, map_zero, LinearMap.zero_apply]
  · simpa [hx, hy] using A_le x y
  · refine le_trans ?_ (at_zero_le (A x y) t)
    rw [A_apply, tsum_eq_single k]
    · rw [zero_sub, spike_self k hk, spike_self (-k) hmk, Amode_apply, hm, hp]
      change 2 ≤ ‖(Complex.I * -1) • v - (Complex.I * 1) • v‖
      rw [← sub_smul, show Complex.I * -1 - Complex.I * 1 = -2 * Complex.I by ring]
      simp [norm_smul, hv]
    · intro l hl
      rw [spike_ne hl, map_zero, LinearMap.zero_apply]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.triad_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.triad_adjoint

/-- info: 'Navier.Shear.Nonlinear.Fourier.second_ordering' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.second_ordering

/-- info: 'Navier.Shear.Nonlinear.Fourier.B_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.B_absolute

/-- info: 'Navier.Shear.Nonlinear.Fourier.A_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.A_absolute

/-- info: 'Navier.Shear.Nonlinear.Fourier.B_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.B_apply

/-- info: 'Navier.Shear.Nonlinear.Fourier.A_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.A_apply

/-- info: 'Navier.Shear.Nonlinear.Fourier.B_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.B_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.A_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.A_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.Hermitian.B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Hermitian.B

/-- info: 'Navier.Shear.Nonlinear.Fourier.Hermitian.A' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Hermitian.A

/-- info: 'Navier.Shear.Nonlinear.Fourier.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.sharp
