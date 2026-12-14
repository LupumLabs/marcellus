import Navier.Analysis.ShearGrowthTrial
import Navier.Analysis.ShearTime
import Navier.Analysis.ShearStorage
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Necessary tests for signed shear storage

The real and imaginary parts share one energy budget. The leading
adjoint sees both orders of their interaction. The trials test a form
at one instant, with no claim that their directions follow the flow.
-/

namespace Navier.Shear.Nonlinear.EnergyForms

open scoped InnerProductSpace

set_option autoImplicit false

/-- A finite allowance cannot pay for positive curvature or a linear
defect along a null direction. This test needs the whole form domain. -/
theorem storageRate_iff {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : EnergyForms V H)
    (w : V) (R : V →ₗ[ℝ] ℝ) (A : H) (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (p dp c : ℝ) :
    (∀ x : V, P.storageRate w R A B p dp x ≤ c) ↔
      0 ≤ c ∧ ∀ x : V,
        let y := P.lift x
        let q := B y y + 2*p*(P.L x x + P.B x w x) + dp*‖y‖^2
        let l := ⟪A, y⟫_ℝ + B (P.lift w) y + B y (P.lift w) - 2*p*R x
        q ≤ 0 ∧ l^2 ≤ -4*c*q := by
  constructor
  · intro h
    have hc : 0 ≤ c := by simpa [storageRate] using h 0
    refine ⟨hc, ?_⟩
    intro x y q l
    have along (t : ℝ) : q*(t*t) + l*t - c ≤ 0 := by
      have ht := h (t • x)
      simp only [storageRate, map_smul, LinearMap.smul_apply, inner_smul_right,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at ht
      unfold q l y
      linarith only [ht]
    have disc (a : ℝ) (ha : c ≤ a) := discrim_le_zero_of_nonpos
      (a := q) (b := l) (c := -a) (fun t => by linarith only [along t, ha])
    have h₁ := disc (c+1) (by linarith)
    have h₀ := disc c le_rfl
    unfold discrim at h₀ h₁
    refine ⟨?_, by linarith only [h₀]⟩
    by_contra! pos
    linarith only [h₁, sq_nonneg l, mul_pos (by linarith : 0 < c+1) pos]
  · rintro ⟨hc, h⟩ x
    obtain ⟨hq, hl⟩ := h x
    have linear {q l : ℝ} (hq : q ≤ 0) (hl : l^2 ≤ -4*c*q) : l ≤ c-q :=
      le_of_sq_le_sq (by linarith only [hl, sq_nonneg (c+q)]) (sub_nonneg.mpr (hq.trans hc))
    unfold storageRate
    dsimp only
    linarith only [linear hq hl]

end Navier.Shear.Nonlinear.EnergyForms

namespace Navier.Shear.Hill

set_option autoImplicit false
noncomputable section

/-- A real component of the projected convolution at k. Index both
orders by the imaginary wave l. The factor -i gives a positive sign. -/
def realConvection (f g : Wave → Mode) (k : Wave) (c : Mode → ℝ) : ℝ :=
  ∑' l, ((g l).dot (k-l) * c (project k (f (k-l))) +
    (f (k-l)).dot l * c (project k (g l)))

def leadingStress (x : ℝ) (f g : Wave → Mode) : ℝ :=
  streakResponse x (realConvection f g (0,1,1) Mode.u)
    (realConvection f g (0,1,0) Mode.w) (realConvection f g (0,1,2) Mode.w)

/-- With backward weight p, d is its backward derivative after any
scalar strain charges. The Fourier sums use twice the kinetic energy. -/
def SignedBound (x p d : ℝ) : Prop :=
  ∀ f g : Wave → Mode, FormDomain f → FormDomain g →
    (∀ k, f (-k) = f k) → (∀ k, g (-k) = ⟨-(g k).u, -(g k).v, -(g k).w⟩) →
    f (0,0,0) = ⟨0,0,0⟩ → g (0,0,0) = ⟨0,0,0⟩ →
    leadingStress x f g + p * ((∑' k, rate f k) + ∑' k, rate g k) ≤
      d * ((∑' k, (f k).mass) + ∑' k, (g k).mass) / 2

private def rows : Finset Wave :=
  {(0,1,-3), (0,1,-2), (0,1,-1), (0,1,0), (0,1,1), (0,1,2), (0,1,3),
   (0,-1,-3), (0,-1,-2), (0,-1,-1), (0,-1,0), (0,-1,1), (0,-1,2), (0,-1,3)}

private theorem off_rows (k : Wave) (hk : k ∉ rows) : growthTrial k = ⟨0,0,0⟩ := by
  obtain ⟨a,b,n⟩ := k
  rw [growthTrial]
  split_ifs with h
  · obtain ⟨rfl, hb⟩ := h
    have lo : -1 ≤ b := by nlinarith
    have hi : b ≤ 1 := by nlinarith
    have nz : b ≠ 0 := by rintro rfl; norm_num at hb
    apply unit_trial_zero
    have out : n < -3 ∨ 3 < n := by
      by_contra! inside
      obtain ⟨hn, hn'⟩ := inside
      rcases (show b = -1 ∨ b = 1 by omega) with rfl | rfl <;>
        interval_cases n <;> exact hk (by decide)
    rcases (show b = -1 ∨ b = 1 by omega) with rfl | rfl <;> omega
  · rfl

private theorem stream_rate (f : Wave → Mode) (b n : ℤ) :
    rate f (0,b,n) = -weight (0,b,n) * (f (0,b,n)).mass -
      6 * (f (0,b,n)).u * ((f (0,b,n-1)).w + (f (0,b,n+1)).w) := by
  simp [rate, pair, rhs, project, Mode.dot, Mode.mass]
  ring

theorem growth_trial_totals :
    (∑' k, (growthTrial k).mass) = 37404 ∧ (∑' k, rate growthTrial k) = 107580 := by
  constructor
  · rw [tsum_eq_sum (s := rows) (by intro k hk; simp [off_rows k hk, Mode.mass])]
    norm_num [rows, Finset.sum_insert, growthTrial, unitTrial, Mode.mass]
  · rw [tsum_eq_sum (s := rows) (by intro k hk; simp [rate, pair, off_rows k hk])]
    norm_num [rows, Finset.sum_insert, stream_rate, growthTrial, unitTrial, Mode.mass, weight]

private def streak (s : ℝ) (k : Wave) : Mode :=
  ⟨if k = (0,0,1) then s else if k = (0,0,-1) then -s else 0, 0, 0⟩

private theorem streak_off (s : ℝ) (k : Wave) (hk : k ∉ ({(0,0,1),(0,0,-1)} : Finset Wave)) :
    streak s k = ⟨0,0,0⟩ := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [streak, hk]

private theorem streak_domain (s : ℝ) : FormDomain (streak s) := by
  constructor
  · apply summable_of_ne_finset_zero (s := {(0,0,1),(0,0,-1)})
    intro k hk
    simp [cost, streak_off s k hk, Mode.mass]
  · intro k
    by_cases h : k ∈ ({(0,0,1),(0,0,-1)} : Finset Wave)
    · simp at h
      rcases h with rfl | rfl <;> simp [Mode.dot, streak]
    · simp [streak_off s k h, Mode.dot]
  · rfl

private theorem streak_odd (s : ℝ) (k : Wave) :
    streak s (-k) = ⟨-(streak s k).u, -(streak s k).v, -(streak s k).w⟩ := by
  simp only [streak, neg_eq_iff_eq_neg, neg_zero]
  simp
  split_ifs <;> simp_all

private theorem streak_totals (s : ℝ) :
    (∑' k, (streak s k).mass) = 2*s^2 ∧ (∑' k, rate (streak s) k) = -2*s^2 := by
  constructor
  · rw [tsum_eq_sum (s := {(0,0,1),(0,0,-1)}) (by
      intro k hk; simp [streak_off s k hk, Mode.mass])]
    norm_num [streak, Mode.mass]
    ring
  · rw [tsum_eq_sum (s := {(0,0,1),(0,0,-1)}) (by
      intro k hk; simp [rate, pair, streak_off s k hk])]
    norm_num [stream_rate, streak, weight, Mode.mass]
    ring

/-- The two vertical rolls contribute 100 and 5 with the same sign. -/
private theorem mixed_stress (x s : ℝ) :
    leadingStress x growthTrial (streak s) = 105*x^2*s := by
  have eq (k : Wave) (c : Mode → ℝ) (hc : c ⟨0,0,0⟩ = 0) :
      realConvection growthTrial (streak s) k c =
        ∑ l ∈ ({(0,0,1),(0,0,-1)} : Finset Wave),
          ((streak s l).dot (k-l) * c (project k (growthTrial (k-l))) +
            (growthTrial (k-l)).dot l * c (project k (streak s l))) := by
    apply tsum_eq_sum
    intro l hl
    simp [streak_off s l hl, Mode.dot, project, hc]
  rw [leadingStress, eq _ _ rfl, eq _ _ rfl, eq _ _ rfl]
  norm_num [streakResponse, streak, growthTrial, unitTrial, Mode.dot, project, weight]
  ring

variable {x p d : ℝ}

theorem SignedBound.mixed (bound : SignedBound x p d) (s : ℝ) :
    105*x^2*s + 2*p*(53790-s^2) ≤ d*(18702+s^2) := by
  have h := bound growthTrial (streak s) growth_trial_domain (streak_domain s)
    growth_trial_even (streak_odd s) growth_trial_mean (by simp [streak])
  rw [mixed_stress, growth_trial_totals.1, growth_trial_totals.2,
    (streak_totals s).1, (streak_totals s).2] at h
  linarith only [h]

theorem SignedBound.determinant (bound : SignedBound x p d) :
    (105*x^2)^2 ≤ 4*(d+2*p)*(18702*d-107580*p) := by
  have h := discrim_le_zero (a := d+2*p) (b := -(105*x^2)) (c := 18702*d-107580*p)
    (fun s => by linarith only [bound.mixed s])
  unfold discrim at h
  linarith only [h]

theorem SignedBound.strict (bound : SignedBound x p d) (hx : x ≠ 0) :
    2 * (8965/3117) * p < d := by
  have le := bound.mixed 0
  rcases (show 2 * (8965/3117) * p ≤ d by linarith only [le]).eq_or_lt with eq | lt
  · have h := bound.determinant
    rw [show 18702*d-107580*p = 0 by linarith only [eq], mul_zero] at h
    exact absurd h (not_le.mpr (by positivity))
  · exact lt

private def roll (n : ℤ) (k : Wave) : Mode :=
  if k = (0,n,-n) ∨ k = (0,-n,n) then ⟨0,1,1⟩ else ⟨0,0,0⟩

private def sides (n : ℤ) (k : Wave) : Mode :=
  ⟨if k = (0,1+n,1-n) ∨ k = (0,1-n,1+n) then 1
   else if k = (0,-(1+n),-(1-n)) ∨ k = (0,-(1-n),-(1+n)) then -1 else 0, 0, 0⟩

private def two (n : ℤ) : Finset Wave := {(0,n,-n),(0,-n,n)}
private def four (n : ℤ) : Finset Wave :=
  {(0,1+n,1-n),(0,1-n,1+n),(0,-(1+n),-(1-n)),(0,-(1-n),-(1+n))}

private theorem roll_off {n : ℤ} {k : Wave} (hk : k ∉ two n) : roll n k = ⟨0,0,0⟩ := by
  simp [two] at hk
  simp [roll, hk]

private theorem sides_off {n : ℤ} {k : Wave} (hk : k ∉ four n) : sides n k = ⟨0,0,0⟩ := by
  simp [four] at hk
  simp [sides, hk]

private theorem roll_domain {n : ℤ} (hn : 0 < n) : FormDomain (roll n) := by
  constructor
  · apply summable_of_ne_finset_zero (s := two n)
    intro k hk
    simp [cost, roll_off hk, Mode.mass]
  · intro k
    simp only [roll]
    split_ifs with h
    · rcases h with rfl | rfl <;> simp [Mode.dot]
    · simp [Mode.dot]
  · simp [roll, hn.ne, hn.ne']

private theorem sides_domain (n : ℤ) : FormDomain (sides n) := by
  constructor
  · apply summable_of_ne_finset_zero (s := four n)
    intro k hk
    simp [cost, sides_off hk, Mode.mass]
  · intro k
    by_cases hk : k ∈ four n
    · simp [four] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [sides, Mode.dot]
    · simp [sides_off hk, Mode.dot]
  · rfl

private theorem sides_odd (n : ℤ) (k : Wave) :
    sides n (-k) = ⟨-(sides n k).u, -(sides n k).v, -(sides n k).w⟩ := by
  obtain ⟨a,b,c⟩ := k
  simp [sides]
  split_ifs <;> norm_num <;> omega

private theorem roll_sum {n : ℤ} (hn : 0 < n) (F : Wave → ℝ)
    (off : ∀ k, roll n k = ⟨0,0,0⟩ → F k = 0) :
    (∑' k, F k) = F (0,n,-n) + F (0,-n,n) := by
  rw [tsum_eq_sum (s := two n) (fun k hk => off k (roll_off hk)), two,
    Finset.sum_pair (by simp; omega)]

private theorem sides_sum {n : ℤ} (hn : 0 < n) (F : Wave → ℝ)
    (off : ∀ k, sides n k = ⟨0,0,0⟩ → F k = 0) :
    (∑' k, F k) = F (0,1+n,1-n) + (F (0,1-n,1+n) +
      (F (0,-(1+n),-(1-n)) + F (0,-(1-n),-(1+n)))) := by
  rw [tsum_eq_sum (s := four n) (fun k hk => off k (sides_off hk)), four,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by simp; omega)]

private theorem roll_totals {n : ℤ} (hn : 0 < n) :
    (∑' k, (roll n k).mass) = 4 ∧ (∑' k, rate (roll n) k) = -8*(n:ℝ)^2 := by
  constructor
  · rw [roll_sum hn _ (by intro k hk; simp [hk, Mode.mass])]
    norm_num [roll, Mode.mass]
  · rw [roll_sum hn _ (by intro k hk; simp [rate, pair, hk])]
    simp [stream_rate, roll, Mode.mass, weight]
    ring

private theorem sides_totals {n : ℤ} (hn : 0 < n) :
    (∑' k, (sides n k).mass) = 4 ∧ (∑' k, rate (sides n) k) = -8*((n:ℝ)^2+1) := by
  have a : ¬ (-(1+n) = 1+n ∧ -(1-n) = 1-n) := by omega
  have b : ¬ (-(1+n) = 1-n ∧ -(1-n) = 1+n) := by omega
  have c : ¬ (-(1-n) = 1+n ∧ -(1+n) = 1-n) := by omega
  have e : ¬ (-(1-n) = 1-n ∧ -(1+n) = 1+n) := by omega
  constructor
  · rw [sides_sum hn _ (by intro k hk; simp [hk, Mode.mass])]
    norm_num [sides, Mode.mass, a,b,c,e]
  · rw [sides_sum hn _ (by intro k hk; simp [rate, pair, hk])]
    simp [stream_rate, sides, Mode.mass, weight]
    ring

private theorem beat_stress {n : ℤ} (hn : 0 < n) (x : ℝ) :
    leadingStress x (roll n) (sides n) = 4*x^2 := by
  have w (m : ℤ) : realConvection (roll n) (sides n) (0,1,m) Mode.w = 0 := by
    rw [realConvection, tsum_eq_sum (s := ∅) ?_, Finset.sum_empty]
    intro k _
    by_cases hk : k ∈ four n
    · simp [four] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [Mode.dot, project, sides]
    · simp [sides_off hk, Mode.dot, project]
  rw [leadingStress, w, w]
  suffices u : realConvection (roll n) (sides n) (0,1,1) Mode.u = 4 by
    rw [u, streakResponse]
    ring
  unfold realConvection
  rw [sides_sum hn _ (by intro k hk; simp [hk, Mode.dot, project])]
  simp [Mode.dot, sides, roll, project]
  split_ifs <;> try omega
  all_goals ring

private theorem roll_even (n : ℤ) (k : Wave) : roll n (-k) = roll n k := by
  obtain ⟨a,b,c⟩ := k
  simp [roll]
  split_ifs <;> first | rfl | omega

private theorem zero_sides (n : ℤ) : sides n (0,0,0) = ⟨0,0,0⟩ := by
  apply sides_off
  simp [four]
  omega

theorem SignedBound.beat (bound : SignedBound x p d) {n : ℤ} (hn : 0 < n) :
    x^2 - (4*(n:ℝ)^2+2)*p ≤ d := by
  have h := bound (roll n) (sides n) (roll_domain hn) (sides_domain n)
    (roll_even n) (sides_odd n) (by simp [roll, hn.ne, hn.ne']) (zero_sides n)
  rw [beat_stress hn, (roll_totals hn).1, (roll_totals hn).2,
    (sides_totals hn).1, (sides_totals hn).2] at h
  linarith only [h]

/-- Beyond any fixed horizontal cutoff the leading terminal stress
can still equal the entire energy. Diffusion grows quadratically. -/
theorem hidden_stress (M : ℤ) (hM : 0 ≤ M) :
    ∃ f g : Wave → Mode, FormDomain f ∧ FormDomain g ∧
      (∀ k, f (-k) = f k) ∧ (∀ k, g (-k) = ⟨-(g k).u, -(g k).v, -(g k).w⟩) ∧
      (∀ k : Wave, |k.2.1| ≤ M → f k = ⟨0,0,0⟩ ∧ g k = ⟨0,0,0⟩) ∧
      ((∑' k, (f k).mass) + ∑' k, (g k).mass) / 2 = 4 ∧
      ((∑' k, rate f k) + ∑' k, rate g k) / 2 = -8*((M:ℝ)+2)^2-4 ∧
      leadingStress 1 f g = 4 := by
  let n := M+2
  have hn : 0 < n := by omega
  refine ⟨roll n, sides n, roll_domain hn, sides_domain n, roll_even n, sides_odd n,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩ hk
    simp only [abs_le] at hk
    constructor
    · apply roll_off
      simp [two]
      omega
    · apply sides_off
      simp [four]
      omega
  · rw [(roll_totals hn).1, (sides_totals hn).1]
    norm_num
  · rw [(roll_totals hn).2, (sides_totals hn).2]
    push_cast [n]
    ring
  · rw [beat_stress hn]
    norm_num

open MeasureTheory Real Set Nonlinear

private theorem price_segment {P : ℝ → ℝ} (wt : StorageWeight P 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (r c : ℝ)
    (rate : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      deriv P t + (r-2)*P t + r*c*exp (t-1)^2 ≤ 0) :
    exp (r*(b-a)) * (exp (2*(1-b))*P b + c) ≤ exp (2*(1-a))*P a + c := by
  let E := fun t => exp (r*(t-a))
  let H := fun t : ℝ => exp (2*(1-t))
  let F := fun t => E t * (H t * P t + c)
  have sub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have he : AbsolutelyContinuousOnInterval E a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold E; fun_prop)
  have hh : AbsolutelyContinuousOnInterval H a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold H; fun_prop)
  have hc : AbsolutelyContinuousOnInterval (fun _ => c) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have ac : AbsolutelyContinuousOnInterval F a b :=
    he.fun_mul ((hh.fun_mul (wt.ac.mono sub)).add hc)
  have le : (∫ t in a..b, deriv F t) ≤ ∫ _ in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hab ac.intervalIntegrable_deriv
      intervalIntegrable_const
    have mono : ae (volume.restrict (Icc a b)) ≤ ae (volume.restrict (Icc (0 : ℝ) 1)) :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)
    filter_upwards [mono rate, ae_restrict_of_ae (wt.ac.mono sub).ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with t h dp mem
    have de : HasDerivAt E (E t*r) t := by
      simpa [E] using (((hasDerivAt_id' t).sub_const a).const_mul r).exp
    have dh : HasDerivAt H (H t*(-2)) t := by
      simpa [H] using (((hasDerivAt_id' t).const_sub 1).const_mul 2).exp
    have dt := (dp (by rwa [uIcc_of_le hab])).hasDerivAt
    have cancel : H t * exp (t-1)^2 = 1 := by
      rw [show H t = exp (2*(1-t)) from rfl, sq, ← exp_add, ← exp_add,
        show 2*(1-t)+(t-1+(t-1)) = 0 by ring, exp_zero]
    have pos : 0 ≤ E t * H t := mul_nonneg (exp_pos _).le (exp_pos _).le
    rw [show deriv F t = _ from (de.fun_mul ((dh.fun_mul dt).add_const c)).deriv]
    linarith only [mul_le_mul_of_nonneg_left h pos,
      congrArg (fun y => E t*r*c*y) cancel]
  rw [ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at le
  simpa [F, E, H] using sub_nonpos.mp le

/-- Three directions in succession force a positive initial price.
No evolution or continuity of the trial directions is assumed. -/
theorem initial_price {P : ℝ → ℝ} (wt : StorageWeight P 1)
    (bound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      SignedBound (exp (t-1)) (P t) (-deriv P t)) :
    27/2 < P 0 := by
  have last := price_segment wt (a := 23/25) (b := 1) (by norm_num) (by norm_num) le_rfl
    (-4) (-1/4) (by
      filter_upwards [bound] with t ht
      have h := ht.beat (n := 1) (by decide)
      norm_num at h
      linarith only [h])
  have middle := price_segment wt (a := 3/4) (b := 23/25) (by norm_num) (by norm_num)
    (by norm_num) (24164/3411) (105/3452) (by
      filter_upwards [bound] with t ht
      linarith only [ht.mixed 42])
  have first := price_segment wt (a := 0) (b := 3/4) le_rfl (by norm_num) (by norm_num)
    (17930/3117+2) 0 (by
      filter_upwards [bound] with t ht
      linarith only [ht.mixed 0])
  norm_num at last middle first
  have e₁ : exp (-(8/25)) ≤ 727/1000 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e₂ : 333/100 ≤ exp (102697/85275) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e₃ : 453/10 ≤ exp (3963/1039) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have v : 273/4000 ≤ exp (4/25)*P (23/25) := by
    linarith only [last, e₁, mul_nonneg (exp_pos (-(8/25))).le wt.terminal]
  have u : 2981/10000 ≤ exp (1/2)*P (3/4) := by
    linarith only [middle, mul_le_mul e₂ (add_le_add_left v (105/3452)) (by norm_num)
      (exp_pos _).le]
  have price := mul_le_mul_of_nonneg_left first (exp_pos (-2)).le
  rw [← mul_assoc, ← exp_add] at price
  conv_rhs at price => rw [← mul_assoc, ← exp_add]
  norm_num at price
  linarith only [price, mul_le_mul e₃ u (by norm_num) (exp_pos _).le]

end
end Navier.Shear.Hill

/-- info: 'Navier.Shear.Hill.growth_trial_totals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.growth_trial_totals

/-- info: 'Navier.Shear.Hill.SignedBound.mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.SignedBound.mixed

/-- info: 'Navier.Shear.Hill.SignedBound.determinant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.SignedBound.determinant

/-- info: 'Navier.Shear.Hill.SignedBound.strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.SignedBound.strict

/-- info: 'Navier.Shear.Hill.SignedBound.beat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.SignedBound.beat

/-- info: 'Navier.Shear.Hill.hidden_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.hidden_stress

/-- info: 'Navier.Shear.Hill.initial_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.initial_price

/-- info: 'Navier.Shear.Nonlinear.EnergyForms.storageRate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyForms.storageRate_iff
