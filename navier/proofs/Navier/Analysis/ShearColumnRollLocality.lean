import Navier.Analysis.ShearColumnRollRealization
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Propagation of boundary errors along the adjoint ladder

Agreement of the seed and the local equations to depth n suppresses
arbitrary bounded exterior errors by the n-fold time integral of the
coupling. In particular the infinite solution is unique on the slab.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set Filter LadderPath Topology

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H}
  {T k t : ℝ} {j : ℤ}

private theorem folded (p : RollLadder c T k) (ht : t ∈ Icc 0 T) (n : ℕ) :
    p.q (n+1) t ^ 2 + p.q (-(n+1)) t ^ 2 ≤ 1 := by
  let b := p.fold 1 (by simp) (fun s => 2 * p.q 0 s) (by intro; ring)
  let d := p.fold (-1) (by simp) (fun _ => 0) (by intro; ring)
  let a := p.path (ht.1.trans ht.2)
  have cap := a.energy_le le_rfl ht.1 ht.2
  rw [a.initial.2.2.2.1] at cap
  change 2 * p.q 0 t ^ 2 + b.mass t ≤ 1 at cap
  have light : b.a n t ^ 2 ≤ b.mass t := (b.finite t).le_tsum n (fun _ _ => sq_nonneg _)
  have dark : d.a n t ^ 2 ≤ d.mass t := (d.finite t).le_tsum n (fun _ _ => sq_nonneg _)
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  have dt : d.mass t ≤ 1 := by
    have dec : d.mass t ≤ d.mass 0 := by
      apply LadderPath.dec ht.1
      intro s hs
      obtain ⟨e,he,h⟩ := d.dissipation ⟨hs.1, hs.2.trans ht.2⟩ hk
      refine ⟨e,he,?_⟩
      simp only [mul_zero] at h
      have pos : 0 ≤ d.mass s := tsum_nonneg (fun _ => sq_nonneg _)
      linarith only [h, pos, sq_nonneg (d.a 1 s)]
    exact dec.trans_eq d.initial.tsum_eq
  have mix : b.a n t ^ 2 + d.a n t ^ 2 =
      2 * (p.q (n+1) t ^ 2 + p.q (-(n+1)) t ^ 2) := by
    have sign : ((-1:ℝ)^(n+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    change (foldRoll p.q 1 n t)^2 + (foldRoll p.q (-1) n t)^2 = _
    unfold foldRoll
    linarith only [congrArg (fun z => z * p.q (-(n+1)) t ^ 2) sign]
  linarith only [mix, light, dark, cap, dt, sq_nonneg (p.q 0 t)]

theorem bounded (p : RollLadder c T k) (ht : t ∈ Icc 0 T) (j : ℤ) :
    |p.q j t| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  rcases lt_trichotomy j 0 with neg|rfl|pos
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -((n:ℤ)+1) := ⟨(-j-1).toNat, by omega⟩
    linarith only [p.folded ht n, sq_nonneg (p.q (n+1) t)]
  · let a := p.path (ht.1.trans ht.2)
    have cap := (a.low_le ht).trans (a.energy_le le_rfl ht.1 ht.2)
    rw [a.initial.2.2.2.1] at cap
    change 2 * p.q 0 t ^ 2 ≤ 1 at cap
    linarith
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n:ℤ)+1 := ⟨(j-1).toNat, by omega⟩
  linarith only [p.folded ht n, sq_nonneg (p.q (-(n+1)) t)]

def radius (k t : ℝ) (n : ℕ) := 2 * ((2*k*(exp t - 1))^n / n.factorial)

private theorem radius_rate (k t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => radius k s (n+1)) (2*k*exp t * radius k t n) t := by
  have d := ((hasDerivAt_exp t).sub_const 1).const_mul (2*k)
  refine ((((d.fun_pow (n+1)).div_const _).const_mul 2)).congr_deriv ?_
  simp only [radius, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  field_simp

theorem radius_nonneg (hk : 0 ≤ k) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ radius k t n := by
  have := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  unfold radius
  positivity

private theorem step {x : ℝ → ℝ} {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (init : x 0 = 0)
    (row : ∀ s ∈ Icc 0 T, ∃ v, HasDerivAt x v s ∧ v + a*x s ≤ 2*k*exp s * radius k s n)
    (ht : t ∈ Icc 0 T) : x t ≤ radius k t (n+1) := by
  let f := fun s => exp (a*s) * (x s - radius k s (n+1))
  have down : f t ≤ f 0 := by
    apply dec ht.1
    intro s hs
    obtain ⟨v,dv,cap⟩ := row s ⟨hs.1, hs.2.trans ht.2⟩
    refine ⟨_, ((hasDerivAt_id' s).const_mul a).exp.mul (dv.sub (radius_rate k s n)),?_⟩
    linarith only [mul_le_mul_of_nonneg_left cap (exp_pos (a*s)).le,
      mul_nonneg (mul_nonneg (exp_pos (a*s)).le ha) (radius_nonneg hk hs.1 (n+1))]
  have zero : f 0 ≤ 0 := by simp [f, init, radius_nonneg hk le_rfl]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (down.trans zero) (exp_pos _))

/-- The two rows at distance n may already disagree and no evolution
assumption is made farther out. The comparison may thus be zero padded. -/
theorem locality (p : RollLadder c T k) (v : ℤ → ℝ → ℝ) (n : ℕ) (j : ℤ)
    (cap : ∀ i, |i-j| ≤ (n:ℤ) → ∀ s ∈ Icc 0 T, |v i s| ≤ 1)
    (seed : ∀ i, |i-j| < (n:ℤ) → v i 0 = p.q i 0)
    (rows : ∀ i, |i-j| < (n:ℤ) → ∀ s ∈ Icc 0 T, HasDerivAt (v i)
      (-(i:ℝ)^2 * v i s + k*exp s*(v (i+1) s - v (i-1) s)) s)
    (ht : t ∈ Icc 0 T) : |p.q j t - v j t| ≤ radius k t n := by
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  induction n generalizing j t with
  | zero =>
    have base := (abs_sub _ _).trans (add_le_add (p.bounded ht j) (cap j (by simp) t ht))
    norm_num [radius]
    linarith
  | succ n ih =>
    have side (m : ℤ) (hm : |m-j| ≤ 1) (s : ℝ) (hs : s ∈ Icc 0 T) :
        |p.q m s - v m s| ≤ radius k s n :=
      ih m (fun i hi => cap i (by have := abs_sub_le i m j; omega))
        (fun i hi => seed i (by have := abs_sub_le i m j; omega))
        (fun i hi => rows i (by have := abs_sub_le i m j; omega)) hs
    have source (s : ℝ) (hs : s ∈ Icc 0 T) :
        |k*exp s*((p.q (j+1) s - v (j+1) s) - (p.q (j-1) s - v (j-1) s))| ≤
          2*k*exp s * radius k s n := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ k*exp s by positivity)]
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        (side (j+1) (by rw [abs_le]; omega) s hs) (side (j-1) (by rw [abs_le]; omega) s hs))) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    have near : |j-j| < ((n+1:ℕ):ℤ) := by simp
    rw [abs_le, neg_le]
    constructor
    · refine step (x := fun s => -(p.q j s - v j s)) (sq_nonneg (j:ℝ)) hk
        (by rw [seed j near]; ring) (fun s hs => ?_) ht
      exact ⟨_, ((p.row j s hs).sub (rows j near s hs)).neg, by
        linarith only [(abs_le.mp (source s hs)).1]⟩
    · refine step (x := fun s => p.q j s - v j s) (sq_nonneg (j:ℝ)) hk
        (by rw [seed j near]; ring) (fun s hs => ?_) ht
      exact ⟨_, (p.row j s hs).sub (rows j near s hs), by
        linarith only [(abs_le.mp (source s hs)).2]⟩

theorem unique {G : Type*} [NormedAddCommGroup G] {r : Response G}
    (p : RollLadder c T k) (q : RollLadder r T k)
    (ht : t ∈ Icc 0 T) (j : ℤ) : p.q j t = q.q j t := by
  have lim : Tendsto (radius k t) atTop (𝓝 0) := by
    simpa [radius] using! (FloorSemiring.tendsto_pow_div_factorial_atTop
      (2*k*(exp t - 1))).const_mul 2
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim fun n =>
    p.locality q.q n j (fun i _ _ hs => q.bounded hs i)
      (fun i _ => (q.seed i).trans (p.seed i).symm) (fun i _ => q.row i) ht

private theorem source_le {G : Type*} [NormedAddCommGroup G] {r : Response G}
    (p : RollLadder c T k) (q : RollLadder r T k)
    (angle : EqOn p.phase q.phase (Icc 0 T))
    (ht : 0 ≤ T) : p.W T ≤ q.W T := by
  apply LadderPath.compare (f := p.W) (g := q.W) (right_mem_Icc.mpr ht) (by rw [p.start, q.start])
  intro s hs
  exact ⟨_, _, p.source s hs, q.source s hs, by rw [p.unique q hs, angle hs]⟩

/-- Changing the realization of the passive space cannot change either scalar
in the reduced price, provided the source phases agree on the slab. -/
theorem readings {G : Type*} [NormedAddCommGroup G] {r : Response G}
    (p : RollLadder c T k) (q : RollLadder r T k) (ht : 0 ≤ T)
    (angle : EqOn p.phase q.phase (Icc 0 T)) :
    c.forced = r.forced ∧ ‖c.passive‖^2 = ‖r.passive‖^2 := by
  have atEnd := right_mem_Icc.mpr ht
  have eq := le_antisymm (p.source_le q angle ht)
    (q.source_le p angle.symm ht)
  constructor
  · rw [p.forced, q.forced, eq, angle atEnd, p.unique q atEnd]
  rw [p.passive, q.passive, p.unique q atEnd]
  congr 2
  exact tsum_congr fun i => by rw [p.unique q atEnd, p.unique q atEnd]

end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.locality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.locality

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.unique

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.readings' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.readings
