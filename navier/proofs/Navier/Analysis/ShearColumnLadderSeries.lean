import Navier.Analysis.ShearColumnLadderSupport
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The two infinite reflected chains

Index n stands for j = n+1. In the two chains the coordinates are
qⱼ + (-1)ʲ q₋ⱼ and qⱼ - (-1)ʲ q₋ⱼ respectively. The central boundary
value is 2q₀ in the first and zero in the second. No cut is imposed.
Only square summability and a summable bound on the time derivatives
of the modal energies are required for differentiating the series.
-/

namespace Navier.Shear.Nonlinear.Column

open Real Set Filter Finset
open scoped Topology

set_option autoImplicit false
noncomputable section

/-- Each modal trace may use an arbitrary differentiable extension outside the slab. -/
structure HalfLadder (T k : ℝ) (r : ℝ → ℝ) where
  a : ℕ → ℝ → ℝ
  seed : ∀ n, a n 0 = if n = 0 then 1 else 0
  first : ∀ t ∈ Icc 0 T, HasDerivAt (a 0) (-a 0 t + k * exp t * (a 1 t - r t)) t
  next : ∀ n t, t ∈ Icc 0 T → HasDerivAt (a (n+1))
    (-((n:ℝ)+2)^2 * a (n+1) t + k * exp t * (a (n+2) t - a n t)) t
  smooth : ∀ n, Differentiable ℝ (a n)
  bound : ∃ u : ℕ → ℝ, Summable u ∧ ∀ n t, ‖2 * a n t * deriv (a n) t‖ ≤ u n

namespace HalfLadder

variable {T k t : ℝ} {r : ℝ → ℝ}

def mass (p : HalfLadder T k r) (s : ℝ) := ∑' n, p.a n s ^ 2

private def rate (p : HalfLadder T k r) (n : ℕ) (s : ℝ) :=
  2 * p.a n s * deriv (p.a n) s

theorem initial (p : HalfLadder T k r) :
    HasSum (fun n => p.a n 0 ^ 2) 1 := by
  simpa [p.seed] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))

private theorem mode_d (p : HalfLadder T k r) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun z => p.a n z ^ 2) (p.rate n s) s := by
  simpa [rate] using ((p.smooth n s).hasDerivAt.fun_pow 2)

theorem finite (p : HalfLadder T k r) (t : ℝ) : Summable fun n => p.a n t ^ 2 := by
  obtain ⟨u,hu,h⟩ := p.bound
  exact summable_of_summable_hasDerivAt hu p.mode_d h p.initial.summable t

private theorem cut (p : HalfLadder T k r) (ht : t ∈ Icc 0 T) (n : ℕ) :
    ∑ i ∈ range (n+2), p.rate i t ≤
      -2 * (∑ i ∈ range (n+2), p.a i t ^ 2) - 6 * p.a 1 t ^ 2 +
        2*k*exp t * (p.a (n+1) t * p.a (n+2) t - p.a 0 t * r t) := by
  induction n with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, zero_add, rate, (p.first t ht).deriv,
      (p.next 0 t ht).deriv, Nat.cast_zero]
    linarith
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (n := n+2)]
    have h : p.rate (n+2) t = 2*p.a (n+2) t *
        (-(((n:ℝ)+1)+2)^2 * p.a (n+2) t + k*exp t*(p.a (n+3) t - p.a (n+1) t)) := by
      unfold rate
      rw [(p.next (n+1) t ht).deriv, Nat.cast_succ]
    have a : 1 ≤ (((n:ℝ)+1)+2)^2 :=
      one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    linarith only [ih, h, mul_le_mul_of_nonneg_right a (sq_nonneg (p.a (n+2) t))]

/-- The endpoint flux vanishes in the limit of complete finite prefixes. -/
theorem dissipation (p : HalfLadder T k r) (ht : t ∈ Icc 0 T) (hk : 0 ≤ k) :
    ∃ e, HasDerivAt p.mass e t ∧
      e ≤ -2 * p.mass t - 6 * p.a 1 t ^ 2 - 2*k*exp t * (p.a 0 t * r t) := by
  obtain ⟨u,hu,h⟩ := p.bound
  refine ⟨_, hasDerivAt_tsum hu p.mode_d h p.initial.summable t, ?_⟩
  have hrate : Summable fun i => p.rate i t := .of_norm_bounded hu (fun i => h i t)
  have m := (p.finite t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have zero := (p.finite t).tendsto_atTop_zero
  have flux := (zero.comp (tendsto_add_atTop_nat 1)).add (zero.comp (tendsto_add_atTop_nat 2))
  have rhs := ((m.const_mul (-2)).sub_const (6 * p.a 1 t ^ 2)).add
    (((flux.div_const 2).sub_const (p.a 0 t * r t)).const_mul (2*k*exp t))
  have cap := le_of_tendsto_of_tendsto
    (hrate.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)) rhs
  simp only [Function.comp_apply, add_zero, zero_div, zero_sub, mul_neg, ← sub_eq_add_neg] at cap
  apply cap
  filter_upwards with n
  refine (p.cut ht n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) (by positivity)))
  linarith only [sq_nonneg (p.a (n+1) t - p.a (n+2) t)]

theorem dark (p : HalfLadder T k (fun _ => 0)) (ht : 0 ≤ T) (hk : 0 ≤ k) :
    p.mass T ≤ exp (-T)^2 := by
  have cap : exp T ^ 2 * p.mass T ≤ 1 := by
    apply LadderPath.compare (f := fun s => exp s ^ 2 * p.mass s) (g := fun _ => 1)
      (right_mem_Icc.mpr ht) (by simp [mass, p.initial.tsum_eq])
    intro s hs
    obtain ⟨e,he,b⟩ := p.dissipation hs hk
    refine ⟨_, _, ((hasDerivAt_exp s).fun_pow 2).mul he, hasDerivAt_const s 1, ?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (exp s)), sq_nonneg (exp s * p.a 1 s)]
  linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg (exp (-T))),
    congrArg (fun z => p.mass T * z^2) (LadderPath.cancel T)]

end HalfLadder

/-- Fold the signed integer ladder in the two eigenvectors of reflection. -/
def foldRoll (q : ℤ → ℝ → ℝ) (σ : ℝ) (n : ℕ) (t : ℝ) :=
  q (n+1) t + σ * (-1)^(n+1) * q (-(n+1)) t

variable {H : Type*} [NormedAddCommGroup H]

/-- Raw infinite real adjoint after removing uniform translations. The drift and
detector phase enter the force via the cosine of an arbitrary angle. -/
structure RollLadder (c : Response H) (T k : ℝ) where
  q : ℤ → ℝ → ℝ
  W : ℝ → ℝ
  phase : ℝ → ℝ
  coupling : k = exp (-T) * c.roll
  seed : ∀ j, q j 0 = if j = 1 then 1 else 0
  row : ∀ j t, t ∈ Icc 0 T → HasDerivAt (q j)
    (-(j:ℝ)^2 * q j t + k*exp t*(q (j+1) t - q (j-1) t)) t
  smooth : ∀ j, Differentiable ℝ (q j)
  bound : ∀ σ ∈ ({-1, 1} : Set ℝ), ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n t, ‖2 * foldRoll q σ n t * deriv (foldRoll q σ n) t‖ ≤ u n
  passive : ‖c.passive‖^2 = exp (-T)^2 * (q 0 T ^ 2 +
    ∑' n : ℕ, (q (n+1) T ^ 2 + q (-(n+1)) T ^ 2))
  start : W 0 = 0
  source : ∀ t ∈ Icc 0 T, HasDerivAt W (6 * exp (-t) * (cos (phase t) * q 0 t)) t
  forced : c.forced = W T + 6 * exp (-T) * (cos (phase T) * q 0 T)

namespace RollLadder

variable {T k : ℝ} {c : Response H}

def fold (p : RollLadder c T k) (σ : ℝ) (hs : σ ∈ ({-1, 1} : Set ℝ))
    (r : ℝ → ℝ) (hr : ∀ t, r t = (1+σ) * p.q 0 t) : HalfLadder T k r where
  a := foldRoll p.q σ
  seed := by
    intro n
    simp only [foldRoll, p.seed]
    split_ifs <;> first | rfl | omega | ring
  first := by
    intro t ht
    refine ((p.row 1 t ht).add ((p.row (-1) t ht).const_mul (σ * (-1)^(0+1:ℕ)))).congr_deriv ?_
    norm_num [foldRoll, hr]
    ring
  next := by
    intro n t ht
    refine ((p.row (n+2) t ht).add ((p.row (-(n+2)) t ht).const_mul
      (σ * (-1)^(n+1+1)))).congr_deriv ?_
    simp only [foldRoll, Nat.cast_succ, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      show (n:ℤ)+2-1 = n+1 by ring, show -((n:ℤ)+2)+1 = -(n+1) by ring,
      show -((n:ℤ)+2)-1 = -(n+1+1+1) by ring, show (n:ℤ)+2+1 = n+1+1+1 by ring,
      show (n:ℤ)+1+1 = n+2 by ring, pow_succ]
    ring
  smooth := fun _ => (p.smooth _).add ((p.smooth _).const_mul _)
  bound := p.bound σ hs

private theorem phase_le (θ y : ℝ) : cos θ * y ≤ |y| :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

/-- Recover the energy and transfer assumptions including the dark part of
the passive energy. This uses all signed ladder rows, without a tail cap. -/
def path (p : RollLadder c T k) (ht : 0 ≤ T) : LadderPath c T k := by
  let b := p.fold 1 (by simp) (fun t => 2 * p.q 0 t) (by intro; ring)
  let d := p.fold (-1) (by simp) (fun _ => 0) (by intro; ring)
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  have center (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt (p.q 0) (k*exp t*b.a 0 t) t := by
    refine (p.row 0 t h).congr_deriv ?_
    norm_num [b, fold, foldRoll]
    left; ring
  refine {
    x := b.a 0, y := p.q 0, z := fun t => -b.a 1 t, v := b.a 2
    E := fun t => 2 * p.q 0 t ^ 2 + b.mass t, W := p.W
    coupling := p.coupling, dy := center
    initial := by simp [b.seed, p.seed, HalfLadder.mass, p.start]
    modes := ?_, dx := ?_, dz := ?_, de := ?_, dw := ?_, passive := ?_, forced := ?_ }
  · intro t _
    have h := (b.finite t).sum_le_tsum (range 3) (fun i _ => sq_nonneg _)
    norm_num [sum_range_succ] at h
    unfold HalfLadder.mass
    linarith only [h]
  · intro t h
    exact (b.first t h).congr_deriv (by ring)
  · intro t h
    refine (b.next 0 t h).neg.congr_deriv ?_
    norm_num
    ring
  · intro t h
    obtain ⟨e, he, cap⟩ := b.dissipation h hk
    refine ⟨_, (((center t h).fun_pow 2).const_mul 2).add he, ?_⟩
    norm_num
    linarith only [cap]
  · intro t h
    exact ⟨_, p.source t h, mul_le_mul_of_nonneg_left (phase_le _ _) (by positivity)⟩
  · have mass : b.mass T + d.mass T =
        2 * ∑' n : ℕ, (p.q (n+1) T ^ 2 + p.q (-(n+1)) T ^ 2) := by
      unfold HalfLadder.mass
      rw [← (b.finite T).tsum_add (d.finite T), ← tsum_mul_left]
      apply tsum_congr
      intro n
      have e : ((-1:ℝ)^(n+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      change (foldRoll p.q 1 n T)^2 + (foldRoll p.q (-1) n T)^2 = _
      unfold foldRoll
      linarith only [congrArg (fun z => z * p.q (-(n+1)) T ^ 2) e]
    rw [p.passive]
    linarith only [congrArg (fun z => exp (-T)^2 * z) mass,
      mul_le_mul_of_nonneg_left (d.dark ht hk) (sq_nonneg (exp (-T)))]
  · rw [p.forced]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (phase_le _ _) (by positivity))

theorem supports [InnerProductSpace ℝ H] (p : RollLadder c T k) (peak : LinearPeak T) :
    c.Supports 1.665 0.192 := (p.path peak.mem.1).supports peak

private theorem adjacent (p : RollLadder c T k) (ht : 0 < T) (hk : 0 < k) (j : ℤ)
    (zero : ∀ t ∈ Icc 0 T, p.q j t = 0) (t : ℝ) (h : t ∈ Icc 0 T) :
    p.q (j+1) t = p.q (j-1) t := by
  have d : HasDerivWithinAt (p.q j) 0 (Icc 0 T) t :=
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr zero (zero t h)
  have hu := uniqueDiffOn_Icc ht t h
  have eq := ((p.row j t h).hasDerivWithinAt.derivWithin hu).symm.trans (d.derivWithin hu)
  rw [zero t h, mul_zero, zero_add] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

/-- No two adjacent upper rows can vanish throughout a positive time slab.
In particular cutting the infinite ODE at any finite height changes the model. -/
theorem no_cut (p : RollLadder c T k) (ht : 0 < T) (hk : 0 < k) (n : ℕ) :
    ∃ t ∈ Icc 0 T, p.q (n+1) t ≠ 0 ∨ p.q (n+2) t ≠ 0 := by
  induction n with
  | zero =>
    exact ⟨0, left_mem_Icc.mpr ht.le, Or.inl (by simp [p.seed])⟩
  | succ n ih =>
    by_contra! h
    obtain ⟨t, hmem, hq⟩ := ih
    have eq := p.adjacent ht hk (n+2) (by
      intro s hs
      rw [show (n:ℤ)+2 = (n+1)+1 by omega]
      simpa only [Nat.cast_succ] using (h s hs).1) t hmem
    have first := (h t hmem).1
    have second := (h t hmem).2
    rw [show (n:ℤ)+2+1 = (n+1)+2 by omega, show (n:ℤ)+2-1 = n+1 by omega] at eq
    rw [show (n:ℤ)+2 = (n+1)+1 by omega] at hq
    simp only [Nat.cast_succ] at first second
    exact hq.elim (fun h1 => h1 (eq.symm.trans second)) (fun h2 => h2 first)

end RollLadder
end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.supports

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.no_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.no_cut
