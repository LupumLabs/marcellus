import Navier.Analysis.ShearColumnHighHigh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic velocity transfer from a finite launch

At a fixed output, symmetrizing the two orders of transport recovers
the factor 1/2 in the signed-lattice kinetic energy. The arbitrary
finite support is used only for summability, never for its cardinality.
The heat integral concerns the velocity term in the second variation.
-/

namespace Navier.Shear.Nonlinear.Column.Packet

open Pair Galerkin Real MeasureTheory

set_option autoImplicit false
noncomputable section

def rate (k : Index) : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2

def mass (v : Velocity) (k : Index) : ℝ := ‖v.y k‖^2 + ‖v.z k‖^2

def energy (v : Velocity) : ℝ := (∑' k, mass v k) / 2

def Supported (v : Velocity) (S : Finset Index) : Prop :=
  ∀ k ∉ S, v.y k = 0 ∧ v.z k = 0

/-- The vertical row of the Leray projection at the output. -/
def vertical (m : Index) (y z : ℂ) : ℂ :=
  (m.1 : ℂ) * ((m.1 : ℂ)*z - (m.2 : ℂ)*y) / (rate m : ℂ)

/-- The input k is differentiated, and the advecting wave is m-k.
Include the minus sign from moving convection to the right-hand side. -/
def ordered (v : Velocity) (m k : Index) : ℂ :=
  -v.edge m k * vertical m (v.y k) (v.z k)

def source (v : Velocity) (m : Index) : ℂ := ∑' k, ordered v m k

private def along (v : Velocity) (m k : Index) : ℂ :=
  (m.1 : ℂ)*v.y k + (m.2 : ℂ)*v.z k

private def across (v : Velocity) (m k : Index) : ℂ :=
  (m.1 : ℂ)*v.z k - (m.2 : ℂ)*v.y k

private theorem rotate (v : Velocity) (m k : Index) :
    ‖along v m k‖^2 + ‖across v m k‖^2 = rate m * mass v k := by
  simp [along, across, rate, mass, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem two_orders (v : Velocity) (m k : Index) :
    ‖ordered v m k + ordered v m (m-k)‖ ≤
      |(m.1 : ℝ)| * ((mass v k + mass v (m-k))/2) := by
  have hd : 0 ≤ rate m := by unfold rate; positivity
  rcases hd.eq_or_lt with h|h
  · simp [ordered, vertical, ← h]
    unfold mass
    positivity
  have combine : ordered v m k + ordered v m (m-k) =
      -Complex.I * (m.1 : ℂ) *
        (along v m (m-k) * across v m k + along v m k * across v m (m-k)) /
        (rate m : ℂ) := by
    simp only [ordered, vertical, v.on_output, sub_sub_cancel, along, across]
    ring
  rw [combine, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg h.le, div_le_iff₀ h,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith only [rotate v m k, rotate v m (m-k),
    sq_nonneg (‖along v m (m-k)‖ - ‖across v m k‖),
    sq_nonneg (‖along v m k‖ - ‖across v m (m-k)‖)]

variable {v : Velocity} {S : Finset Index}

/-- Signed-frequency normalization. Energy is defined in coefficient space,
so this equality needs no physical-space Fourier transform. -/
theorem parseval (hv : Supported v S) :
    ∑ k ∈ S, mass v k = 2 * energy v := by
  rw [energy, tsum_eq_sum (s := S) (by
    intro k hk
    simp [mass, (hv k hk).1, (hv k hk).2])]
  ring

private theorem source_sum (hv : Supported v S) (m : Index) :
    source v m = ∑ k ∈ S, ordered v m k := by
  apply tsum_eq_sum
  intro k hk
  simp [ordered, vertical, (hv k hk).1, (hv k hk).2]

/-- Project the full ordered convolution by subtracting its longitudinal
component. This agrees with projecting each term before summation. -/
theorem source_leray (hv : Supported v S) {m : Index} (hm : m ≠ 0) :
    let y := ∑ k ∈ S, v.edge m k * v.y k
    let z := ∑ k ∈ S, v.edge m k * v.z k
    source v m = -(z - (m.2 : ℂ) * ((m.1 : ℂ)*y + (m.2 : ℂ)*z) / (rate m : ℂ)) := by
  have hn : rate m ≠ 0 := by
    by_contra he
    have hy : (m.1 : ℝ) = 0 := by unfold rate at he; nlinarith [sq_nonneg (m.2 : ℝ)]
    have hz : (m.2 : ℝ) = 0 := by unfold rate at he; nlinarith [sq_nonneg (m.1 : ℝ)]
    exact hm (Prod.ext (by exact_mod_cast hy) (by exact_mod_cast hz))
  have nz : (rate m : ℂ) ≠ 0 := by exact_mod_cast hn
  dsimp only
  rw [source_sum hv]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold ordered vertical
  field_simp
  simp only [rate, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast]
  ring

/-- Complete the support by reflection about m/2. The extra coefficients
vanish, so the two orders sum to twice the same source. -/
theorem source_bound (hv : Supported v S) (m : Index) :
    ‖source v m‖ ≤ |(m.1 : ℝ)| * energy v := by
  let A := S ∪ S.image (m - ·)
  have ha : Supported v A := fun k hk => hv k fun h => hk (Finset.mem_union_left _ h)
  have closed : ∀ k ∈ A, m-k ∈ A := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using hj)
  have swap {E : Type} [AddCommMonoid E] (f : Index → E) :
      ∑ k ∈ A, f (m-k) = ∑ k ∈ A, f k := by
    apply Finset.sum_nbij' (m - ·) (m - ·) closed closed <;> simp
  have twice : source v m + source v m =
      ∑ k ∈ A, (ordered v m k + ordered v m (m-k)) := by
    rw [source_sum ha, Finset.sum_add_distrib, swap (ordered v m)]
  have norm := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k (_ : k ∈ A) => two_orders v m k)
  rw [← twice, ← two_mul, norm_mul, Complex.norm_ofNat, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_add_distrib, swap (mass v), parseval ha] at norm
  linarith only [norm]

/-- Free heat evolution at every signed frequency. -/
def heat (v : Velocity) (s : ℝ) : Velocity where
  y k := (exp (-rate k*s) : ℂ) * v.y k
  z k := (exp (-rate k*s) : ℂ) * v.z k
  real_y k := by
    simp only [rate, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq, v.real_y,
      map_mul, Complex.conj_ofReal]
  real_z k := by
    simp only [rate, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq, v.real_z,
      map_mul, Complex.conj_ofReal]
  divergence k := by
    rw [mul_left_comm, mul_left_comm (k.2 : ℂ), ← mul_add, v.divergence, mul_zero]

private theorem heat_support (hv : Supported v S) (s : ℝ) : Supported (heat v s) S := by
  intro k hk
  simp [heat, (hv k hk).1, (hv k hk).2]

variable {N t : ℝ}

theorem heat_energy (hv : Supported v S) (high : ∀ k ∈ S, N^2 ≤ rate k) (ht : 0 ≤ t) :
    energy (heat v t) ≤ energy v * exp (-(2*N^2)*t) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← mul_assoc, ← parseval hv, ← parseval (heat_support hv t), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have e : exp (-rate k*t)^2 ≤ exp (-(2*N^2)*t) := by
    rw [sq, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (high k hk) ht]
  have h : mass (heat v t) k = mass v k * exp (-rate k*t)^2 := by
    simp only [mass, heat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left e (by unfold mass; positivity)

private theorem heat_integral {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (∫ s in (0:ℝ)..T, exp (-(2*r)*s)) = (1-exp (-(2*r)*T))/(2*r) := by
  have nz : 2*r ≠ 0 := by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -exp (-(2*r)*s)/(2*r))
    (fun s _ => ((((hasDerivAt_id' s).const_mul (-(2*r))).exp).neg.div_const (2*r)).congr_deriv
      (show _ = exp (-(2*r)*s) by field_simp))
    ((by fun_prop : Continuous fun s => exp (-(2*r)*s)).intervalIntegrable 0 T)
  rw [h, mul_zero, exp_zero]
  ring

/-- Threshold for the illustrative path budget on individual heat
waves. The fixed carrier (17,1) is omitted at every smaller cutoff.
This is a zero-core test, not a bound for nonlinear packets. -/
theorem heat_cutoff {T : ℝ} (peak : LinearPeak T) (n : ℕ) :
    (∀ k : Index, (n:ℝ)^2 < rate k →
      (∫ s in (0:ℝ)..T, exp (-(2*rate k)*s)) ≤ 1/625) ↔ 18 ≤ n := by
  constructor
  · intro all
    by_contra! small
    have hn : (n:ℝ) ≤ 17 := by exact_mod_cast (show n ≤ 17 by omega)
    have h := all (17,1) (by
      norm_num [rate]
      linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2])
    rw [show rate (17,1) = 290 by norm_num [rate], heat_integral (by norm_num),
      neg_mul, exp_neg] at h
    have big : 100 < exp (2*290*T) := by
      linarith only [add_one_le_exp (2*290*T), peak.time.1]
    rw [← one_div] at h
    linarith only [h, one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 100) big]
  intro hn k high
  have lower : (18:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 324 < rate k := by
    linarith only [high,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18) lower 2]
  rw [heat_integral (by linarith only [hr]), div_le_iff₀ (by linarith only [hr])]
  linarith only [hr, exp_pos (-(2*rate k)*T)]

/-- Heat response in integrating-factor form. -/
def duhamel (d : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  exp (-d*t) • ∫ s in (0:ℝ)..t, exp (d*s) • f s

private theorem duhamel_row (d : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (duhamel d f) (f t + (-d) • duhamel d f t) t := by
  have hc : Continuous fun s => exp (d*s) • f s := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((((hasDerivAt_id' t).const_mul (-d)).exp).smul hi).congr_deriv ?_
  simp only [duhamel, smul_smul, ← exp_add, neg_mul, neg_add_cancel, exp_zero,
    one_smul, mul_one]
  rw [mul_comm (exp _), neg_mul]

/-- The two distinct decay rates used in the heat convolution. -/
def kernel (d r t : ℝ) : ℝ := (exp (-d*t) - exp (-r*t))/(r-d)

private theorem duhamel_bound {d r C : ℝ} {f : ℝ → ℂ} (hne : r ≠ d) (ht : 0 ≤ t)
    (hf : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ C * exp (-r*s)) :
    ‖duhamel d f t‖ ≤ C * kernel d r t := by
  have hi : IntervalIntegrable (fun s => exp ((d-r)*s)) volume 0 t :=
    (by fun_prop : Continuous fun s => exp ((d-r)*s)).intervalIntegrable _ _
  have formula : (∫ s in (0:ℝ)..t, exp ((d-r)*s)) = (exp ((d-r)*t)-1)/(d-r) := by
    have nz := sub_ne_zero.mpr hne.symm
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => exp ((d-r)*s)/(d-r))
      (fun s _ => (((hasDerivAt_id' s).const_mul (d-r)).exp.div_const (d-r)).congr_deriv
        (by field_simp)) hi
    simpa only [mul_zero, exp_zero, sub_div] using h
  have b : ‖∫ s in (0:ℝ)..t, exp (d*s) • f s‖ ≤
      ∫ s in (0:ℝ)..t, C * exp ((d-r)*s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs => ?_) (hi.const_mul C)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, sub_mul, sub_eq_add_neg, exp_add]
    refine (mul_le_mul_of_nonneg_left (hf s hs.1.le) (exp_pos _).le).trans_eq ?_
    rw [neg_mul]
    ring
  rw [intervalIntegral.integral_const_mul, formula] at b
  rw [duhamel, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq ?_
  have e : exp (-d*t) * exp ((d-r)*t) = exp (-r*t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold kernel
  rw [show d-r = -(r-d) by ring]
  rw [show -(r-d)*t = (d-r)*t by ring, div_neg]
  linear_combination (-(C/(r-d))) * e

/-- Quadratic vertical velocity generated by the free heat flow. -/
def response (v : Velocity) (m : Index) :=
  duhamel (rate m) (fun s => source (heat v s) m)

theorem response_row (hv : Supported v S) (m : Index) (t : ℝ) :
    response v m 0 = 0 ∧ HasDerivAt (response v m)
      (source (heat v t) m + (-rate m) • response v m t) t := by
  refine ⟨by simp [response, duhamel], duhamel_row _ ?_ t⟩
  simp_rw [fun s => source_sum (heat_support hv s) m]
  simp only [ordered, Velocity.edge, vertical, heat]
  fun_prop

theorem response_kernel_bound (hv : Supported v S) (high : ∀ k ∈ S, N^2 ≤ rate k)
    (m : Index) (low : rate m < 2*N^2) (ht : 0 ≤ t) :
    ‖response v m t‖ ≤ |(m.1 : ℝ)| * energy v * kernel (rate m) (2*N^2) t := by
  refine duhamel_bound low.ne' ht fun s hs => (source_bound (heat_support hv s) m).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (heat_energy hv high hs) (abs_nonneg _)

theorem response_bound (hv : Supported v S) (high : ∀ k ∈ S, N^2 ≤ rate k)
    (m : Index) (low : rate m < 2*N^2) (ht : 0 ≤ t) :
    ‖response v m t‖ ≤ |(m.1 : ℝ)| * energy v * exp (-rate m*t)/(2*N^2-rate m) := by
  refine (response_kernel_bound hv high m low ht).trans ?_
  rw [kernel, ← mul_div_assoc]
  have he : 0 ≤ energy v := by
    unfold energy mass
    exact div_nonneg (tsum_nonneg fun k => by positivity) (by norm_num)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by positivity))
    (sub_nonneg.mpr low.le)

/-- Contribution of the generated velocity to the forced scalar at (1,1).
Its real part enters the detector. The first scalar response advected
by the free velocity and the passive terms are separate contributions. -/
def reading (v : Velocity) (t : ℝ) : ℂ :=
  (-6 : ℝ) • (duhamel 2 (response v (1,0)) t + duhamel 2 (response v (1,2)) t)

theorem reading_row (hv : Supported v S) (t : ℝ) :
    reading v 0 = 0 ∧ HasDerivAt (reading v)
      ((-6 : ℝ) • (response v (1,0) t + response v (1,2) t) + (-2 : ℝ) • reading v t) t := by
  have hc (m : Index) : Continuous (response v m) :=
    continuous_iff_continuousAt.mpr fun s => (response_row hv m s).2.continuousAt
  refine ⟨by simp [reading, duhamel], ?_⟩
  refine (((duhamel_row 2 (hc (1,0)) t).add
    (duhamel_row 2 (hc (1,2)) t)).const_smul (-6 : ℝ)).congr_deriv ?_
  simp only [reading, smul_add, smul_smul, mul_comm (-6 : ℝ) (-2)]
  abel

theorem reading_bound (hv : Supported v S) (high : ∀ k ∈ S, N^2 ≤ rate k)
    (low : 5 < 2*N^2) (ht : 0 ≤ t) :
    ‖reading v t‖ ≤ 6 * (kernel 2 1 t/(2*N^2-1) + kernel 2 5 t/(2*N^2-5)) * energy v := by
  have channel (m : Index) (r : ℝ) (hy : m.1 = 1) (hr : rate m = r)
      (hl : r < 2*N^2) (hne : r ≠ 2) :
      ‖duhamel 2 (response v m) t‖ ≤ energy v/(2*N^2-r) * kernel 2 r t := by
    refine duhamel_bound hne ht fun s hs => ?_
    have b := response_bound hv high m (hr.trans_lt hl) hs
    rw [hy, Int.cast_one, abs_one, one_mul, hr] at b
    exact b.trans_eq (by ring)
  have a := channel (1,0) 1 rfl (by norm_num [rate]) (by linarith) (by norm_num)
  have b := channel (1,2) 5 rfl (by norm_num [rate]) low (by norm_num)
  rw [reading, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : (-6:ℝ) < 0), neg_neg]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a b))
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)

open HighHigh in
/-- The entire lattice sum recovers the signed low source of the
four-wave launch, including both conjugates and both transport orders. -/
theorem four_wave {n : ℤ} (hn : 2 ≤ n) (A C : ℝ) :
    source (launch n hn A C) (1,0) = -((2-(n:ℂ)⁻¹)*A*C) := by
  let v := launch n hn A C
  let S : Finset Index := {k n, -(k n), l n, -(l n)}
  have hv : Supported v S := support hn A C
  have off (j : Index) (hj : (1,0)-j ∉ S) : ordered v (1,0) j = 0 := by
    obtain ⟨a,b⟩ := hv _ hj
    simp [ordered, Velocity.edge, a, b]
  have h₁ : ordered v (1,0) (-(k n)) = 0 := off _ (by simp [S,k,l,Prod.ext_iff]; omega)
  have h₂ : ordered v (1,0) (-(l n)) = 0 := off _ (by simp [S,k,l,Prod.ext_iff]; omega)
  have h₃ : k n ∉ ({-(k n), l n, -(l n)} : Finset Index) := by simp [k,l,Prod.ext_iff]; omega
  have h₄ : -(k n) ∉ ({l n, -(l n)} : Finset Index) := by simp [k,l,Prod.ext_iff]; omega
  have h₅ : l n ∉ ({-(l n)} : Finset Index) := by simp [l,Prod.ext_iff]; omega
  have cp := convection hn A C
  have eq := cp.2.2.1
  unfold cross at eq
  rw [cp.1] at eq
  change source v (1,0) = _
  rw [source_sum hv, show S = {k n, -(k n), l n, -(l n)} from rfl,
    Finset.sum_insert h₃, Finset.sum_insert h₄, Finset.sum_insert h₅, Finset.sum_singleton, h₁, h₂]
  simp only [ordered, vertical, rate, Int.cast_one, Int.cast_zero, zero_mul, sub_zero,
    one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, zero_add, Complex.ofReal_one,
    div_one, one_mul]
  change v.edge (1,0) (l n) * v.z (l n) + v.edge (1,0) (k n) * v.z (k n) = _ at eq
  linear_combination -eq

end
end Navier.Shear.Nonlinear.Column.Packet

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.two_orders' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.two_orders

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.parseval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.parseval

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.source_leray' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.source_leray

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.source_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.source_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.heat_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.heat_energy

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.response_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.response_row

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.response_kernel_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.response_kernel_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.response_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.response_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.reading_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.reading_row

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.reading_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.reading_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.four_wave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.four_wave

/-- info: 'Navier.Shear.Nonlinear.Column.Packet.heat_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Packet.heat_cutoff
