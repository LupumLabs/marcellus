import Navier.Analysis.ShearColumnReplayLattice
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heat launches and the full momentum defect

Use real even stream coefficients on the signed lattice, with velocity
i (k₂,−k₁) times the stream. Energies count each sign with weight 1/2.
The unscaled residual uses cell length one. The heat terms cancel and
the two convection orders give det(p,m) (|m|² − |p|²) after projection
and multiplication by |p+m|². The mean is assigned zero.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough

open Pair Real Finset MeasureTheory

set_option autoImplicit false
noncomputable section

def heat (u : Index → ℝ) (t : ℝ) (k : Index) := u k * exp (-mass k * t)

def energy (u : Index → ℝ) := ∑' k, mass k * u k ^ 2 / 2

/-- Squared strong momentum cost on the entire physical time interval. -/
def strong (u : Index → ℝ) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, energy (residual (heat u) 1 t)

def weight (p m : Index) :=
  ((p.2:ℝ)*m.1 - p.1*m.2) * (mass p - mass m) / 2

def term (u : Index → ℝ) (t : ℝ) (p m : Index) :=
  weight p m * (u p * u m) * exp (-(mass p + mass m) * t)

theorem mass_nonneg (k : Index) : 0 ≤ mass k := by unfold mass; positivity

theorem energy_nonneg (u : Index → ℝ) : 0 ≤ energy u :=
  tsum_nonneg fun k => div_nonneg (mul_nonneg (mass_nonneg k) (sq_nonneg _)) (by norm_num)

variable {u : Index → ℝ} {s : Finset Index}

theorem energy_eq (supp : ∀ k ∉ s, u k = 0) :
    energy u = ∑ k ∈ s, mass k * u k ^ 2 / 2 :=
  tsum_eq_sum fun k hk => by simp [supp k hk]

private theorem ordered (supp : ∀ k ∉ s, u k = 0) (q : Index) :
    curl u q = ∑ p ∈ s, ∑ m ∈ s,
      u p * (u m * (((p.2:ℝ)*m.1 - p.1*m.2) * mass m * delta (p+m) q)) := by
  unfold curl
  rw [tsum_eq_sum (s := s) (fun p hp => by simp [supp p hp])]
  refine sum_congr rfl fun p _ => ?_
  rw [tsum_eq_sum (s := s) (fun m hm => by simp [supp m hm]), mul_sum]

/-- The ordered formula in the physical residual, symmetrized without
dropping any pairs. Only the first argument needs an explicit cutoff. -/
theorem residual_eq (supp : ∀ k ∉ s, u k = 0) (t : ℝ) (q : Index) :
    residual (heat u) 1 t q = (∑ p ∈ s, term u t p (q-p)) / mass q := by
  have off : ∀ k ∉ s, heat u t k = 0 := fun k hk => by simp [heat, supp k hk]
  have der : HasDerivAt (fun x => heat u x q) (-(mass q * heat u t q)) t := by
    refine (((hasDerivAt_id' t).const_mul (-mass q)).exp.const_mul (u q)).congr_deriv ?_
    unfold heat
    ring
  have sym : -curl (heat u t) q =
      ∑ p ∈ s, ∑ m ∈ s, term u t p m * delta (p+m) q := by
    rw [ordered off, show ∀ x : ℝ, -x = -(x+x)/2 by intro; ring]
    conv_lhs => arg 1; arg 1; rhs; rw [sum_comm]
    simp only [← sum_add_distrib, ← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    rw [add_comm m p]
    unfold term weight heat
    rw [show -(mass p + mass m) * t = -mass p * t + -mass m * t by ring, exp_add]
    ring
  rw [residual, der.deriv, neg_add_cancel, zero_sub, one_mul, ← neg_div, sym]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (q-p)]
  · simp [delta]
  · intro m _ h
    simp [delta, show q ≠ p+m from fun e => h (by rw [e, add_sub_cancel_left])]
  · intro h
    simp [term, supp _ h]

def outputs (s : Finset Index) := (s ×ˢ s).image (fun z => z.1 + z.2)

theorem residual_support (supp : ∀ k ∉ s, u k = 0) (t : ℝ) :
    ∀ q ∉ outputs s, residual (heat u) 1 t q = 0 := by
  intro q hq
  rw [residual_eq supp, sum_eq_zero, zero_div]
  intro p hp
  have hm : q-p ∉ s := fun h => hq (mem_image.mpr
    ⟨(p,q-p), mem_product.mpr ⟨hp,h⟩, add_sub_cancel _ _⟩)
  simp [term, supp _ hm]

theorem residual_continuous (supp : ∀ k ∉ s, u k = 0) :
    Continuous (fun t => energy (residual (heat u) 1 t)) := by
  simp only [energy_eq (residual_support supp _), residual_eq supp, term]
  fun_prop

theorem energy_lower (supp : ∀ k ∉ s, u k = 0) (Q : Finset Index) :
    ∑ q ∈ Q, mass q * u q ^ 2 / 2 ≤ energy u := by
  rw [energy_eq (s := Q ∪ s) (u := u) (fun q h => supp q fun e => h (mem_union_right _ e))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun k _ _ =>
    div_nonneg (mul_nonneg (mass_nonneg k) (sq_nonneg _)) (by norm_num)

/-- A stream row of the projected convection costs at most the current
energy. The two squares retain the perpendicular and parallel pieces of
each input relative to the output wavevector. -/
private theorem pair_bound (p m : Index) (a b : ℝ) :
    |weight p m * (a*b)| ≤ mass (p+m) * (mass p*a^2 + mass m*b^2) / 4 := by
  let x := ((p.1:ℝ)+m.1)
  let y := ((p.2:ℝ)+m.2)
  let A := ((p.2:ℝ)*x - p.1*y)*a
  let B := ((m.2:ℝ)*x - m.1*y)*b
  let C := ((p.1:ℝ)*x + p.2*y)*a
  let D := ((m.1:ℝ)*x + m.2*y)*b
  have ident : 2 * weight p m * (a*b) = -(B*C + A*D) := by
    unfold A B C D x y weight mass
    ring
  have norm : mass (p+m) * (mass p*a^2 + mass m*b^2) = A^2+B^2+C^2+D^2 := by
    simp only [mass, Prod.fst_add, Prod.snd_add, Int.cast_add, A, B, C, D, x, y]
    ring
  rw [norm, abs_le]
  constructor
  · linarith only [ident, sq_nonneg (B-C), sq_nonneg (A-D)]
  linarith only [ident, sq_nonneg (B+C), sq_nonneg (A+D)]

theorem coefficient_bound (supp : ∀ k ∉ s, u k = 0) (t : ℝ) (q : Index) :
    |residual (heat u) 1 t q| ≤ energy (heat u t) := by
  have off : ∀ k ∉ s, heat u t k = 0 := fun k hk => by simp [heat, supp k hk]
  rw [residual_eq supp, abs_div, abs_of_nonneg (mass_nonneg q)]
  rcases (mass_nonneg q).eq_or_lt with zero | pos
  · rw [← zero, div_zero]
    exact energy_nonneg _
  let e (p : Index) := mass p * heat u t p ^ 2 / 2
  have other : ∑ p ∈ s, e (q-p) ≤ energy (heat u t) := by
    have h := energy_lower off (s.image (fun p => q-p))
    rw [sum_image (fun _ _ _ _ h => sub_right_injective h)] at h
    exact h
  rw [div_le_iff₀ pos]
  calc
    _ ≤ ∑ p ∈ s, |term u t p (q-p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, mass q / 2 * (e p + e (q-p)) := by
      refine sum_le_sum fun p _ => ?_
      have h := pair_bound p (q-p) (heat u t p) (heat u t (q-p))
      rw [add_sub_cancel] at h
      rw [term, show -(mass p + mass (q-p))*t = -mass p*t + -mass (q-p)*t by ring, exp_add]
      unfold e heat
      unfold heat at h
      convert h using 1 <;> first | rfl | ring_nf
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      have eq : ∑ p ∈ s, e p = energy (heat u t) := (energy_eq off).symm
      rw [eq]
      linarith only [mul_le_mul_of_nonneg_left other pos.le]

variable {L T : ℝ}

theorem heat_decay (supp : ∀ k ∉ s, u k = 0) (high : ∀ k ∈ s, L ≤ mass k)
    {t : ℝ} (ht : 0 ≤ t) :
    energy (heat u t) ≤ energy u * exp (-(2*L)*t) := by
  have off : ∀ k ∉ s, heat u t k = 0 := fun k hk => by simp [heat, supp k hk]
  rw [energy_eq off, energy_eq supp, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have e : exp (-mass p*t)^2 ≤ exp (-(2*L)*t) := by
    rw [sq, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (high p hp) ht]
  rw [heat, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (mass_nonneg p) (sq_nonneg (u p)))]

/-- In the homogeneous negative norm of order one, the velocity
multiplier |q|² cancels. The zero coefficient vanishes. -/
def weak (u : Index → ℝ) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, ∑' q, residual (heat u) 1 t q ^ 2 / 2

theorem weak_bound (supp : ∀ k ∉ s, u k = 0) (high : ∀ k ∈ s, L ≤ mass k)
    (hL : 0 < L) (hT : 0 ≤ T) :
    weak u T ≤ (outputs s).card * (energy u)^2 / (8*L) := by
  let c := (outputs s).card * (energy u)^2 / 2
  have hc : 0 ≤ c := by unfold c; positivity
  have cs : Continuous (fun t => ∑ q ∈ outputs s, residual (heat u) 1 t q ^ 2 / 2) := by
    simp only [residual_eq supp, term]
    fun_prop
  have ce : Continuous (fun t => exp (-(4*L)*t)) := by fun_prop
  have val : (∫ t in (0:ℝ)..T, exp (-(4*L)*t)) = (1-exp (-(4*L)*T))/(4*L) := by
    have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -exp (-(4*L)*t)/(4*L))
      (fun t _ => ((((hasDerivAt_id' t).const_mul (-(4*L))).exp).neg.div_const (4*L)).congr_deriv
        (show _ = exp (-(4*L)*t) by field_simp))
      (ce.intervalIntegrable 0 T)
    rw [d, mul_zero, exp_zero]
    ring
  have eq (t : ℝ) : (∑' q, residual (heat u) 1 t q ^ 2 / 2) =
      ∑ q ∈ outputs s, residual (heat u) 1 t q ^ 2 / 2 :=
    tsum_eq_sum fun q h => by simp [residual_support supp t q h]
  unfold weak
  simp only [eq]
  refine le_trans (intervalIntegral.integral_mono_on hT (cs.intervalIntegrable 0 T)
    ((ce.intervalIntegrable 0 T).const_mul c) ?_) ?_
  · intro t ht
    have h : c * exp (-(4*L)*t) =
        ∑ _q ∈ outputs s, (energy u * exp (-(2*L)*t))^2 / 2 := by
      rw [sum_const, nsmul_eq_mul, mul_pow, sq (exp _), ← exp_add,
        show -(2*L)*t + -(2*L)*t = -(4*L)*t by ring]
      unfold c
      ring
    rw [h]
    refine sum_le_sum fun q _ => div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coefficient_bound supp t q).trans
      (heat_decay supp high ht.1)) 2
  rw [intervalIntegral.integral_const_mul, val]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self _ (exp_pos _).le) (by positivity)) hc) ?_
  unfold c
  exact le_of_eq (by ring)

/-- E is the squared negative norm, D accumulates velocity energy,
and M accumulates the squared uniform bound on the fluctuating base.
The open-interval input is the inverse-Laplacian test before Young's
inequality. Only the initial data have a spectral cutoff. -/
theorem tangent_smoothing {ι : Type*} {N : ℕ} {w : ι → ℝ} {m : ι → ℕ}
    {E D M : ℝ → ℝ} (hT : 0 ≤ T)
    (summable : Summable w) (pos : ∀ i, 0 ≤ w i) (high : ∀ i, N^2 < m i)
    (initial : E 0 = ∑' i, w i / m i)
    (ce : ContinuousOn E (Set.Icc 0 T)) (cd : ContinuousOn D (Set.Icc 0 T))
    (cm : ContinuousOn M (Set.Icc 0 T)) (start : D 0 = 0 ∧ M 0 = 0)
    (final : 0 ≤ E T) (spent : ∀ t ∈ Set.Ioo 0 T, 0 ≤ D t)
    (test : ∀ t ∈ Set.Ioo 0 T, ∃ e x b f : ℝ, E t = f^2 ∧ HasDerivAt E e t ∧
      HasDerivAt D (x^2) t ∧ HasDerivAt M (b^2) t ∧ e/2 + x^2 ≤ 2*b*x*f) :
    D T ≤ exp (4*M T) * (∑' i, w i) / ((N:ℝ)^2+1) := by
  have h := weighted_path_bound (q := 1) zero_le_one hT ce cd (cm.const_mul 4)
    ⟨start.1, by simp [start.2]⟩ final spent (fun t ht => by
      obtain ⟨e,x,b,f,eq,he,hd,hm,work⟩ := test t ht
      refine ⟨_,_,_,he,hd,hm.const_mul 4,by positivity,?_⟩
      rw [eq]
      linarith only [work, sq_nonneg (x-2*b*f)])
  rw [one_mul, initial] at h
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (integer_gap summable pos high) (exp_pos _).le

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.residual_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.residual_eq

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.coefficient_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.coefficient_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.weak_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.weak_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.tangent_smoothing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.tangent_smoothing
