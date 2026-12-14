import Navier.Analysis.ShearColumnPhaseObstructionRotation

/-!
# Removing drift can lower even the phase-optimized price

Take B_z = d − 3.3 exp(−s) cos y − 0.76 exp(−4s) sin(2y)
+ 1.12 exp(−4s) cos(2y). The second harmonic has radius √0.458.
At the linear peak every sufficiently small negative drift wins
after charging its launch energy. The result concerns the infinite
detector ladder and the price with the scalar launch optimized out.
It does not assert existence or duality for a forward PDE.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Real Set

set_option autoImplicit false
noncomputable section

variable {T r : ℝ} {p : Path T}

/-- Half the real Fourier mass, with the other vertical sign supplied by conjugacy. -/
def spend (d : ℝ) := 1.65^2 + (-0.38)^2 + 0.56^2 + d^2/2

theorem active : (1.65:ℝ) ∈ Icc 1.65 1.95 ∧
    sqrt ((-0.38)^2 + 0.56^2) ∈ Icc (0.38:ℝ) 0.68 := by
  refine ⟨⟨by norm_num,by norm_num⟩,?_,?_⟩
  · rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [sqrt_le_iff]
  norm_num

/-- The coordinates (u,v) give a unit projection of the two readings.
An additional constant rotation α allows alignment at the terminal time. -/
def price (p : Path T) (α d u v : ℝ) :=
  u * observed p α d false + v * observed p α d true +
    exp (-T)^2 / 0.768 * (∑' j, modal p α d T j) - 0.192 * spend d

private theorem difference (p : Path T) (α d u v x y : ℝ) :
    price p α d u v - price p 0 0 x y =
      u * observed p α d false + v * observed p α d true -
      (x * full p false + y * full p true) - 0.096*d^2 := by
  simp only [price, spend, modal_eq, observed_zero]
  ring

/-- Fixed detector phase. The gain is first order in the drift,
while the extra velocity price is quadratic. -/
theorem fixed (peak : LinearPeak T) (hp : Close p) (hr : r ∈ Icc (0:ℝ) 0.00005) :
    price p 0 0 1 0 + 0.055*r ≤ price p 0 (-r) 1 0 := by
  obtain ⟨_,g,_,b⟩ := moments peak hp
  have h := (abs_le.mp (variation peak hp hr (left_mem_Icc.mpr peak.mem.1) false)).1
  norm_num [sign] at h
  have z := mul_le_mul peak.time.1.le g.1 (by norm_num) (by linarith only [peak.time.1])
  linarith only [difference p 0 (-r) 1 0 1 0,h,hr.1,
    mul_le_mul_of_nonneg_right z hr.1, mul_le_mul_of_nonneg_right b.2 hr.1,
    mul_le_mul_of_nonneg_right hr.2 hr.1]

private theorem align (peak : LinearPeak T) (hp : Close p) :
    ∃ u v : ℝ, u^2 + v^2 = 1 ∧ u ∈ Icc 0 1 ∧ v ∈ Icc 0.046 0.06 ∧
      ∀ x y : ℝ, x^2 + y^2 = 1 →
        x * full p false + y * full p true ≤ u * full p false + v * full p true := by
  obtain ⟨f,g,_⟩ := moments peak hp
  let A := full p false
  let B := full p true
  let R := sqrt (A^2+B^2)
  have a : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 2.035).trans f.1
  have b : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 0.096).trans g.1
  have e : R^2 = A^2+B^2 := sq_sqrt (by positivity)
  have lo : A ≤ R := by
    unfold R
    rw [le_sqrt a (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi : R ≤ 2.07 := by
    unfold R
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [pow_le_pow_left₀ a f.2 2, pow_le_pow_left₀ b g.2 2]⟩
  have pos : 0 < R := lt_of_lt_of_le (by norm_num) (f.1.trans lo)
  refine ⟨A/R,B/R,?_,⟨div_nonneg a pos.le, (div_le_one pos).mpr lo⟩,⟨?_,?_⟩,?_⟩
  · rw [div_pow,div_pow,← add_div,← e,div_self (by positivity)]
  · rw [le_div_iff₀ pos]
    linarith only [g.1,hi]
  · rw [div_le_iff₀ pos]
    linarith only [g.2,f.1,lo]
  intro x y h
  change x*A+y*B ≤ A/R*A+B/R*B
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ pos]
  linarith only [sq_nonneg (x*R-A),sq_nonneg (y*R-B),e,congrArg (· * R^2) h]

/-- A single choice of projection suffices for the whole drift interval.
The angle rT cancels the drift rotation at the terminal time. -/
theorem optimized (peak : LinearPeak T) (hp : Close p) :
    ∃ u v : ℝ, u^2 + v^2 = 1 ∧
      ∀ r ∈ Icc (0:ℝ) 0.00005, ∀ x y : ℝ, x^2 + y^2 = 1 →
        price p 0 0 x y + 0.0005*r ≤ price p (r*T) (-r) u v := by
  obtain ⟨u,v,w,hu,hv,best⟩ := align peak hp
  obtain ⟨_,_,f,g⟩ := moments peak hp
  refine ⟨u,v,w,?_⟩
  intro r hr x y h
  have first := (abs_le.mp (variation peak hp hr (right_mem_Icc.mpr peak.mem.1) false)).1
  have second := (abs_le.mp (variation peak hp hr (right_mem_Icc.mpr peak.mem.1) true)).1
  norm_num [sign] at first second
  have a : full p false - 0.0063*r - 9*r^2 ≤ observed p (r*T) (-r) false := by
    linarith only [first,mul_le_mul_of_nonneg_right g.2 hr.1]
  have b : full p true + 0.161*r - 9*r^2 ≤ observed p (r*T) (-r) true := by
    linarith only [second,mul_le_mul_of_nonneg_right f.1 hr.1]
  have vpos : 0 ≤ v := (by norm_num : (0:ℝ) ≤ 0.046).trans hv.1
  linarith only [difference p (r*T) (-r) u v x y, best x y h,
    mul_le_mul_of_nonneg_left a hu.1, mul_le_mul_of_nonneg_left b vpos,
    mul_le_mul_of_nonneg_right hu.2 hr.1, mul_le_mul_of_nonneg_right hu.2 (sq_nonneg r),
    mul_le_mul_of_nonneg_right hv.1 hr.1, mul_le_mul_of_nonneg_right hv.2 (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr.2 hr.1,hr.1]

/-- Pointwise drift removal fails on the infinite evolution in the active
amplitude range, even if the drift-free competitor may rechoose its phase. -/
theorem witness (peak : LinearPeak T) :
    ∃ (p : Path T) (u v : ℝ), u^2 + v^2 = 1 ∧
      (∀ t ∈ Icc 0 T, ∀ α d : ℝ, Summable (modal p α d t) ∧
        ∀ j, modal p α d t j = modal p 0 0 t j) ∧
      ∀ r ∈ Ioc (0:ℝ) 0.00005,
        price p 0 0 1 0 + 0.055*r ≤ price p 0 (-r) 1 0 ∧
        ∀ x y : ℝ, x^2 + y^2 = 1 →
          price p 0 0 x y + 0.0005*r ≤ price p (r*T) (-r) u v := by
  obtain ⟨p,hp⟩ := path_exists peak
  obtain ⟨u,v,h,gain⟩ := optimized peak hp
  exact ⟨p,u,v,h,fun _ ht α d => ⟨mass_summable peak hp ht α d,
      fun j => by rw [modal_eq,modal_eq]⟩,
    fun _ hr => ⟨fixed peak hp (Ioc_subset_Icc_self hr),gain _ (Ioc_subset_Icc_self hr)⟩⟩

private theorem angle (ht : 0 ≤ T) (p : Path T) (α d : ℝ) (b : Bool) :
    observed p α d b = cos α * observed p 0 d b + (sin α * sign b) * observed p 0 d (!b) := by
  have f (e : Bool) : ContinuousOn (reading p 0 d e) (Icc 0 T) := by
    have c := source_c p
    unfold reading
    fun_prop
  have eq (s : ℝ) : reading p α d b s =
      cos α * reading p 0 d b s + (sin α * sign b) * reading p 0 d (!b) s := by
    cases b <;> norm_num [reading,sign,cos_add,sin_add] <;> ring
  simp only [observed, eq T, funext eq]
  rw [intervalIntegral.integral_add
    (((f b).intervalIntegrable_of_Icc ht).const_mul (cos α))
    (((f (!b)).intervalIntegrable_of_Icc ht).const_mul (sin α * sign b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- A constant angle uses exactly the same freedom as a unit reading phase. -/
theorem eliminate_angle (ht : 0 ≤ T) (p : Path T) (α d u v : ℝ) (h : u^2 + v^2 = 1) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧ price p α d u v = price p 0 d x y := by
  refine ⟨u*cos α+v*sin α,v*cos α-u*sin α,?_,?_⟩
  · linear_combination (u^2+v^2) * sin_sq_add_cos_sq α + h
  simp only [price, modal_eq, angle ht p α d]
  norm_num [sign]
  ring

/-- Both sides now optimize over the same circle. -/
theorem drift_gain (peak : LinearPeak T) :
    ∃ p : Path T, (∀ t ∈ Icc 0 T, ∀ d : ℝ, Summable (modal p 0 d t)) ∧
      ∀ r ∈ Ioc (0:ℝ) 0.00005,
        price p 0 0 1 0 + 0.055*r ≤ price p 0 (-r) 1 0 ∧
        ∃ u v : ℝ, u^2 + v^2 = 1 ∧ ∀ x y : ℝ, x^2 + y^2 = 1 →
          price p 0 0 x y + 0.0005*r ≤ price p 0 (-r) u v := by
  obtain ⟨p,u,v,h,m,gain⟩ := witness peak
  refine ⟨p,fun t ht d => (m t ht 0 d).1,?_⟩
  intro r hr
  obtain ⟨x,y,k,e⟩ := eliminate_angle peak.mem.1 p (r*T) (-r) u v h
  exact ⟨(gain r hr).1,x,y,k,fun i j hij => ((gain r hr).2 i j hij).trans_eq e⟩

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.witness

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.drift_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.drift_gain
