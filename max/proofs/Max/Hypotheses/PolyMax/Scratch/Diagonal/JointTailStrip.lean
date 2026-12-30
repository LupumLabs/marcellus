import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSweep

/-! # Area of the bearings too close to a transverse plane

An axis fixed before the bearing loses at most sixteen times the
angular tolerance. The axis can be chosen separately for each
original start. No uniform assertion about moving axes is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailStrip

open RaySurface RayBudget RayAngle JointTailSweep Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

set_option autoImplicit false
noncomputable section

variable {e : Space} {t b δ : ℝ} {a : Plane} {K : ℕ} {S : Set ℝ}

theorem slice (wide : 1 ≤ 8 * |t|) (sub : ∀ x ∈ S, |b + t*x| ≤ δ) :
    volume S ≤ ENNReal.ofReal (16*δ) := by
  have nz : t ≠ 0 := by intro eq; norm_num [eq] at wide
  have inc : S ⊆ Icc (-b/t - 8*δ) (-b/t + 8*δ) := by
    intro x hx
    have eq : b + t*x = t * (x - -b/t) := by field_simp; ring
    have low := sub x hx
    rw [eq,abs_mul] at low
    have high := mul_le_mul_of_nonneg_right wide (abs_nonneg (x - -b/t))
    have tight : |x - -b/t| ≤ 8*δ := by linarith only [low,high]
    have yes := abs_le.mp tight
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono inc).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

def band (e : Space) (δ : ℝ) := {a ∈ square | |⟪e,dir a⟫| ≤ δ}

theorem dot (e : Space) (a : Plane) :
    ⟪e,dir a⟫ = e 0 + e 1 * a.1 + e 2 * a.2 := by
  simp [dir,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem wide (unit : ‖e‖ = 1) (tiny : δ ≤ 1/8) (mem : a ∈ band e δ) :
    1 ≤ 8 * |e 1| ∨ 1 ≤ 8 * |e 2| := by
  by_contra! low
  have high := mem.2
  rw [dot] at high
  have first := (mul_le_mul_of_nonneg_left mem.1.1.2.le (abs_nonneg (e 1)))
  have last := (mul_le_mul_of_nonneg_left mem.1.2.2.le (abs_nonneg (e 2)))
  have t : |e 0| ≤ 3/8 := by
    have u := abs_sub_abs_le_abs_sub (e 0) (e 0 + e 1 * a.1)
    have v := abs_sub_abs_le_abs_sub (e 0 + e 1 * a.1) (e 0 + e 1 * a.1 + e 2 * a.2)
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos mem.1.1.1] at u
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos mem.1.2.1] at v
    linarith only [u,v,first,last,low.1,low.2,high,tiny]
  have one : (e 0)^2 + (e 1)^2 + (e 2)^2 = 1 := by
    simpa [unit,Fin.sum_univ_three,Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq e
      |>.symm
  have a1 : |e 1| ≤ 1/8 := by linarith only [low.1]
  have a2 : |e 2| ≤ 1/8 := by linarith only [low.2]
  have k := pow_le_pow_left₀ (abs_nonneg _) t 2
  have i := pow_le_pow_left₀ (abs_nonneg _) a1 2
  have j := pow_le_pow_left₀ (abs_nonneg _) a2 2
  rw [sq_abs] at k i j
  linarith only [one,k,i,j]

theorem measurable (e : Space) (δ : ℝ) : MeasurableSet (band e δ) := by
  have cd : Continuous dir := by unfold dir; fun_prop
  have ct : Continuous (fun a => |⟪e,dir a⟫|) := by fun_prop
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (measurableSet_le ct.measurable measurable_const)

theorem integrate {f : ℝ → Set ℝ} (δ : ℝ)
    (win : ∀ x y, y ∈ f x → x ∈ Ioo (0:ℝ) 1)
    (le : ∀ x, volume (f x) ≤ ENNReal.ofReal (16*δ)) :
    (∫⁻ x, volume (f x)) ≤ ENNReal.ofReal (16*δ) := by
  let I := Ioo (0:ℝ) 1
  calc
    _ ≤ ∫⁻ x, I.indicator (fun _ => ENNReal.ofReal (16*δ)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx]
        exact le x
      have empty : f x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hx (win _ _ hy)
      simp only [indicator_of_notMem hx,empty,measure_empty,le_refl]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo]
      simp

theorem area (unit : ‖e‖ = 1) (tiny : δ ≤ 1/8) :
    volume (band e δ) ≤ ENNReal.ofReal (16*δ) := by
  rcases (band e δ).eq_empty_or_nonempty with eq|⟨a,h⟩
  · simp [eq]
  rw [Measure.volume_eq_prod]
  rcases wide unit tiny h with fst|snd
  · rw [Measure.prod_apply_symm (measurable e δ)]
    apply integrate δ (fun _ _ hy => hy.1.2)
    intro y
    refine slice (b := e 0 + e 2 * y) fst ?_
    intro x hx
    have v : |⟪e,dir (x,y)⟫| ≤ δ := hx.2
    rw [dot] at v
    exact (by simpa only [add_right_comm] using v)
  rw [Measure.prod_apply (measurable e δ)]
  apply integrate δ (fun _ _ hy => hy.1.1)
  intro x
  refine slice (b := e 0 + e 1 * x) snd ?_
  intro y hy
  have v : |⟪e,dir (x,y)⟫| ≤ δ := hy.2
  rwa [dot] at v

def blind (e : Space) (K : ℕ) := {a ∈ square | prone e a K}

theorem eq (e : Space) (K : ℕ) : blind e K = band e (1/2^K) := by
  ext a
  simp only [blind,prone,band,mem_setOf_eq,le_div_iff₀' (by positivity : (0:ℝ) < 2^K)]

theorem charged (unit : ‖e‖ = 1) (hk : 3 ≤ K) :
    (2:ℝ≥0∞)^K * volume (blind e K) ≤ 16 := by
  have lo : (8:ℝ) ≤ 2^K := by
    rw [show (8:ℝ) = 2^3 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hk
  rw [eq]
  have hi := area unit (show (1:ℝ)/2^K ≤ 1/8 by gcongr)
  refine (mul_le_mul_right hi ((2:ℝ≥0∞)^K)).trans_eq ?_
  have val : (2:ℝ≥0∞)^K = ENNReal.ofReal ((2:ℝ)^K) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [val,← ENNReal.ofReal_mul (by positivity),show (2:ℝ)^K * (16*(1/2^K)) = 16
    by field_simp]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailStrip
