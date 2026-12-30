import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Spike

/-! # Dominant pencils with individually adjustable integer offsets -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Sheet Electrostatics

variable {n : ℕ}

/-- Offsets disappear in the limit. Multiplication by k gives integer strengths. -/
def tilt (d : Fin n → ℕ) (k : ℕ) (i : Fin n) : ℝ := 1 + (d i : ℝ) / k

def ray (d : Fin n → ℕ) (o : Fin n) (k : ℕ) (i : Fin n) := spike o k i * tilt d k i

def input (d : Fin n → ℕ) (o : Fin n) (k : ℕ) (i : Fin n) : ℂ := ray d o k i

variable (d : Fin n → ℕ) {p : Fin n → Space} {o : Fin n}

theorem tilt_one (k : ℕ) (i : Fin n) : 1 ≤ tilt d k i :=
  le_add_of_nonneg_right (by positivity)

theorem tilt_pos (k : ℕ) (i : Fin n) : 0 < tilt d k i :=
  zero_lt_one.trans_le (tilt_one d k i)

theorem ray_pos {k : ℕ} (hk : 0 < k) (i : Fin n) : 0 < ray d o k i :=
  mul_pos (spike_pos hk _) (tilt_pos d k i)

theorem tilt_limit (j : Fin n) : Tendsto (fun k => tilt d k j) atTop (𝓝 1) := by
  simpa only [add_zero,tilt] using (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (d j:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem ray_full (gp : General p) (o : Fin n) :
    ∀ᶠ k in atTop, Full p (input d o k) := by
  let a := fun j => 1 + (d j : ℂ)
  have avoid : Tendsto (fun k : ℕ => (k:ℂ)⁻¹) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (inv_injective.comp (Nat.cast_injective (R := ℂ))).tendsto_cofinite
  filter_upwards [eventually_gt_atTop 0,avoid.eventually (pencil_full gp o a)] with k hk full
  have nz : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have eq : input d o k = (k:ℂ)^6 • strengths o a (k:ℂ)⁻¹ := by
    funext j
    by_cases e : j = o <;> simp [input,ray,tilt,spike,strengths,coeff,a,e,inv_pow,
      div_eq_mul_inv] <;> field_simp
    simp
  exact eq.symm ▸ full.smul (pow_ne_zero 6 nz)

def width (k : ℕ) := Real.sqrt (Real.sqrt k) / 2

theorem grow : Tendsto width atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem dominant_signs (hp : Function.Injective p) (o : Fin n) (u : Signs n) :
    ∀ᶠ k in atTop, Dominant p (charges (ray d o k) u) o (width k) := by
  have sep : ∀ᶠ M : ℝ in atTop, ∀ a b, a ≠ b → 4 ≤ M * dist (p a) (p b) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun ne =>
      (tendsto_id.atTop_mul_const (dist_pos.mpr (hp.ne ne))).eventually (eventually_ge_atTop _)
  have diam : ∀ᶠ M : ℝ in atTop, ∀ a b, dist (p a) (p b) ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have small : ∀ᶠ k in atTop, ∀ j, tilt d k j ≤ 2 :=
    eventually_all.mpr fun j => (tilt_limit d j).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [grow.eventually (eventually_ge_atTop 4),
    grow.eventually (eventually_ge_atTop (n:ℝ)),grow.eventually sep,grow.eventually diam,
    eventually_gt_atTop 0,small] with k big size low high hk upper
  refine ⟨big,size,low,high,mul_ne_zero (polarity_ne _) (ray_pos d hk _).ne',fun j ne => ?_⟩
  have eq : width k ^ 24 = (k:ℝ)^6 / 2^24 := by
    rw [width,div_pow,show 24 = 2 * (2*6) by decide,pow_mul,Real.sq_sqrt (by positivity),pow_mul,
      Real.sq_sqrt (by positivity)]
  have am (l) : |polarity (u l)| = 1 := by cases e : u l <;> simp [polarity]
  simp only [charges,abs_mul,am,one_mul,eq]
  rw [abs_of_pos (ray_pos d hk j),abs_of_pos (ray_pos d hk o)]
  simp only [ray,spike,if_neg ne,if_true,one_mul]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans ((div_le_iff₀ (by norm_num)).mpr
    ((upper j).trans (by norm_num : (2:ℝ) ≤ 1 * 2^24))) (tilt_one d k o)) (show 0 ≤ (k:ℝ)^6 by positivity)

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
