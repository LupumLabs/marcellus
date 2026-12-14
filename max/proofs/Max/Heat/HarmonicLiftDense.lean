import Max.Heat.HarmonicLiftBacktrack
import Max.Heat.HarmonicLiftThreeSurvivors
import Max.Heat.PrefixExchange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Noisy survivors in adaptive search

Reserve r lies per candidate for a three-word endgame. Earlier replies
may already contain lies. Counting all explanations at this intermediate
cut gives a finite feedback converse with a golden-ratio exponent.
-/

namespace Max.HarmonicLiftDense

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust
open PrefixExchange (ball ball_zero ball_le)
open scoped Classical goldenRatio

set_option autoImplicit false

variable {A Q : Type*} {k u t n d r j : ℕ}

private theorem choose_le_ball (d j : ℕ) : d.choose j ≤ ball d (j+1) := by
  induction d generalizing j with
  | zero =>
    cases j <;> simp [ball]
  | succ d ih =>
    cases j with
    | zero => simpa [ball, ball_zero] using ih 0
    | succ j =>
      rw [Nat.choose_succ_succ', ball, Nat.add_sub_cancel, add_comm]
      exact Nat.add_le_add (ih (j+1)) (ih j)

section Binary

variable {ask : Q → A → Prop} {w : A → ℕ}

private theorem few (s : Finset A) (win : Wins ask k 0 w) (short : k < 3*r+2) :
    (s.filter fun x => r < w x).card ≤ 2 := by
  by_contra! many
  obtain ⟨a, sub, card⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from many)
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp card
  have px := (Finset.mem_filter.mp (sub (show x ∈ ({x,y,z} : Finset A) by simp))).2
  have py := (Finset.mem_filter.mp (sub (show y ∈ ({x,y,z} : Finset A) by simp))).2
  have pz := (Finset.mem_filter.mp (sub (show z ∈ ({x,y,z} : Finset A) by simp))).2
  have bound := HarmonicLiftThreeSurvivors.three_necessary xy xz yz
    (Nat.zero_lt_of_lt px) (Nat.zero_lt_of_lt py) (Nat.zero_lt_of_lt pz) win
  omega

/-- At a cut leaving fewer than 3r+2 probes, each reply string can
support at most two candidates with r further lies available. -/
theorem reserved_demand (s : Finset A) (win : Wins ask k 0 w) (short : k < d + 3*r + 2) :
    (∑ x ∈ s, ball d (w x - r)) ≤ 2 * 2^d := by
  have bound {v : A → ℕ} (m : ℕ) (small : (s.filter fun x => r < v x).card ≤ 2) :
      (∑ x ∈ s, ball m (v x - r)) ≤ 2 * 2^m := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => r < v x) s) (by
      intro x hx no
      have low : v x ≤ r := le_of_not_gt fun h => no (Finset.mem_filter.mpr ⟨hx,h⟩)
      rw [Nat.sub_eq_zero_of_le low, ball_zero])]
    exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => ball_le ..).trans
      (Nat.mul_le_mul_right _ small)
  induction d generalizing k w with
  | zero => exact bound 0 (few s win (by omega))
  | succ d ih =>
    by_cases small : k < 3*r+2
    · exact bound _ (few s win small)
    cases k with
    | zero => omega
    | succ k =>
      rcases win with stop | ⟨q, _, next⟩
      · exact bound _ (few s (show Wins ask 0 0 w from stop) (by omega))
      have split (x : A) : ball (d+1) (w x - r) =
          ball d (update ask w q False x - r) + ball d (update ask w q True x - r) := by
        have eq : w x - 1 - r = w x - r - 1 := by omega
        by_cases hit : ask q x <;> simp [ball, update, hit, eq, add_comm]
      simp only [split, Finset.sum_add_distrib, pow_succ, Nat.mul_two, mul_add]
      exact Nat.add_le_add (ih (next False) (by omega)) (ih (next True) (by omega))

end Binary

variable {ask : Q → Word → Prop}

/-- Every point of the tradeoff is valid, including cuts before or after
the actual stopping time. The first j lies are charged only in the count. -/
theorem cut (hn : 2 ≤ n) (hj : j ≤ t)
    (win : Sequential ask {x | x.length = n} k u t) (short : k < d + 3*(t-j) + 2 + u) :
    2^n * ball d (j+1) ≤ 2 * 2^d := by
  have live : ¬Done (initial {x : Word | x.length = n} t) := by
    intro stop
    have := HarmonicLiftThreeSurvivors.necessary hn
      (show Sequential ask {x | x.length = n} 0 0 t from stop)
    omega
  obtain ⟨_, clean⟩ := Wins.strip win live
  have vol := reserved_demand (words n) clean (d := d) (r := t-j) (by omega)
  rw [← words_card]
  convert vol using 1
  symm
  apply Finset.sum_const_nat
  intro x hx
  simp only [initial, Set.mem_setOf_eq, mem_words.mp hx, if_true]
  rw [show t+1-(t-j) = j+1 by omega]

theorem noisy_survivors (hn : 2 ≤ n) (hj : j ≤ t)
    (crowded : 2 * 2^d < 2^n * ball d (j+1))
    (win : Sequential ask {x | x.length = n} k u t) :
    d + 3*(t-j) + 2 + u ≤ k :=
  le_of_not_gt fun short => crowded.not_ge (cut hn hj win short)

noncomputable section

/-- The largest term in the expansion of (1+x)^d occurs at j when
j ≤ (d+1)/(1+x) ≤ j+1. -/
private theorem mode {x : ℝ} (pos : 0 < x) (le : j ≤ d)
    (low : (1+x)*j ≤ d+1) (high : (d:ℝ)+1 ≤ (1+x)*(j+1)) :
    (1+x)^d ≤ (d+1:ℝ) * (x^(d-j) * d.choose j) := by
  let f (i : ℕ) : ℝ := x^(d-i) * d.choose i
  have step (i : ℕ) (hi : i < d) :
      f (i+1) * (x * (i+1:ℝ)) = f i * (d-i:ℝ) := by
    have eq : (d.choose (i+1):ℝ) * (i+1:ℝ) = (d.choose i:ℝ) * (d-i:ℝ) := by
      rw [← Nat.cast_sub hi.le]
      exact_mod_cast Nat.choose_succ_right_eq d i
    dsimp only [f]
    rw [show d-i = d-(i+1)+1 by omega, pow_succ]
    linear_combination x^(d-(i+1)) * x * eq
  have nonneg (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have largest (i : ℕ) (hd : i ≤ d) : f i ≤ f j := by
    rcases le_total i j with h | h
    · clear hd
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i h ih =>
        apply le_trans _ ih
        apply le_of_mul_le_mul_right _ (show 0 < x * (i+1:ℝ) by positivity)
        rw [step i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (nonneg i)
        have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
        linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+x by positivity)]
    induction h with
    | refl => exact le_rfl
    | @step i h ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < x * (i+1:ℝ) by positivity)
      rw [step i (by omega)]
      apply mul_le_mul_of_nonneg_left _ (nonneg i)
      have h' : (j:ℝ) ≤ i := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+x by positivity)]
  rw [add_pow]
  simp only [one_pow, one_mul]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using Finset.sum_le_sum (s := Finset.range (d+1)) (f := f) (g := fun _ => f j)
      (fun i hi => largest i (by simpa using Finset.mem_range.mp hi))

private theorem golden_mode (m j : ℕ) (lo : Real.sqrt 5*j ≤ (m:ℝ)+1)
    (hi : (m:ℝ)+1 ≤ Real.sqrt 5*(j+1)) :
    (2:ℝ)^(m+3*j) ≤ (↑(m+3*j:ℕ)+1) * φ^m * (m+3*j).choose j := by
  let d := m+3*j
  have pos := Real.goldenRatio_pos
  have golden : 1 + φ^3 = 2 * φ^2 := by
    rw [pow_succ, Real.goldenRatio_sq]
    nlinarith [Real.goldenRatio_sq]
  have root : 1 + φ^3 = Real.sqrt 5 + 3 := by
    rw [golden, Real.goldenRatio_sq, Real.goldenRatio]
    ring
  have low : (1 + φ^3)*j ≤ (d:ℝ)+1 := by
    rw [root]
    unfold d
    push_cast
    linarith
  have high : (d:ℝ)+1 ≤ (1 + φ^3)*(j+1) := by
    rw [root]
    unfold d
    push_cast
    linarith
  have bound := mode (by positivity) (show j ≤ d by unfold d; omega) low high
  rw [golden, mul_pow, ← pow_mul, ← pow_mul,
    show 3*(d-j) = m + 2*d by unfold d; omega, pow_add φ] at bound
  apply le_of_mul_le_mul_right _ (show 0 < φ^(2*d) by positivity)
  exact bound.trans_eq (by unfold d; ring)

/-- A finite converse. The budget above 3t+u is at most m+1. The
cut counts explanations with at most j disagreements per word.
The remaining allowance excludes three such words simultaneously. -/
theorem golden_cut {m : ℕ} (hn : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} k u t) (budget : k ≤ m+1 + 3*t + u)
    (hj : j ≤ t) (lo : Real.sqrt 5*j ≤ (m:ℝ)+1) (hi : (m:ℝ)+1 ≤ Real.sqrt 5*(j+1)) :
    (2:ℝ)^n ≤ 2 * (↑(m+3*j:ℕ)+1) * φ^m := by
  let d := m+3*j
  have count := (Nat.mul_le_mul_left (2^n) (choose_le_ball d j)).trans
    (cut hn hj win (by unfold d; omega))
  have realCount : (2:ℝ)^n * d.choose j ≤ 2 * 2^d := by exact_mod_cast count
  have bound : (2:ℝ)^d ≤ ((d:ℝ)+1) * φ^m * d.choose j := golden_mode m j lo hi
  have pos := Real.goldenRatio_pos
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^d by positivity)
  calc
    _ ≤ (2:ℝ)^n * (((d:ℝ)+1) * φ^m * d.choose j) := by gcongr
    _ = ((d:ℝ)+1) * φ^m * ((2:ℝ)^n * d.choose j) := by ring
    _ ≤ ((d:ℝ)+1) * φ^m * (2 * 2^d) := by gcongr
    _ = _ := by unfold d; ring

/-- Whenever the spare budget m+1 is below √5(t+1), the mode is
attainable. The polynomial factor is independent of the lie budget. -/
theorem golden {m : ℕ} (hn : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} k u t) (budget : k ≤ m+1 + 3*t + u)
    (dense : (m:ℝ)+1 < Real.sqrt 5 * (t+1)) :
    (2:ℝ)^n ≤ 5 * ((m:ℝ)+1) * φ^m := by
  let j := ⌊((m:ℝ)+1) / Real.sqrt 5⌋₊
  have pos : 0 < Real.sqrt 5 := by positivity
  have lo : Real.sqrt 5 * j ≤ (m:ℝ)+1 := by
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hi : (m:ℝ)+1 ≤ Real.sqrt 5 * (j+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)).le
  have hj : j ≤ t := by
    have lt := lt_of_mul_lt_mul_left (lo.trans_lt dense) pos.le
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt)
  apply (golden_cut hn win budget hj lo hi).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg Real.goldenRatio_pos.le _)
  have two : 2 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt] <;> norm_num
  push_cast
  linarith [mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) j)]

/-- The golden-ratio branch with an explicit logarithmic loss, also
valid below its transition after clipping at √5(t+1) log φ. -/
theorem logarithmic (hn : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} k u t) :
    min (n * Real.log 2) (Real.sqrt 5 * (t+1) * Real.log φ) +
      (3*t + u + 1) * Real.log φ ≤ k * Real.log φ + Real.log (10*n) := by
  have lower := HarmonicLiftThreeSurvivors.necessary hn win
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le (show 3*t+u+1 ≤ k by omega)
  have pos := Real.goldenRatio_pos
  have logpos := Real.log_pos Real.one_lt_goldenRatio
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have room : Real.log φ ≤ Real.log (10*n) :=
    Real.log_le_log pos (by linarith [Real.goldenRatio_lt_two])
  suffices min (n * Real.log 2) (Real.sqrt 5 * (t+1) * Real.log φ) ≤
      m * Real.log φ + Real.log (10*n) by
    rw [eq]
    push_cast
    linarith
  by_cases dense : (m:ℝ)+1 < Real.sqrt 5 * (t+1)
  · apply (min_le_left _ _).trans
    by_cases small : (m:ℝ)+1 ≤ 2*n
    · have bound := golden hn win (m := m) (by omega) dense
      have cmp : (2:ℝ)^n ≤ (10*n) * φ^m :=
        bound.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have log := Real.log_le_log (by positivity) cmp
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at log
      linarith
    have two : Real.log 2 ≤ 2 * Real.log φ := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
        (show (2:ℝ) ≤ φ^2 by rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio])
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    linarith [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right (le_of_not_ge small) logpos.le]
  apply (min_le_right _ _).trans
  linarith [mul_le_mul_of_nonneg_right (le_of_not_gt dense) logpos.le]

private theorem absorb (m : ℕ) :
    (5 * ((m:ℝ)+80) * φ^m)^7 ≤ 2^(61+5*m) := by
  have pos := Real.goldenRatio_pos
  have phi : φ ≤ 81/50 := by
    have root : Real.sqrt 5 ≤ 56/25 := by rw [Real.sqrt_le_iff]; norm_num
    unfold Real.goldenRatio
    linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    have step : 5 * (((m+1:ℕ):ℝ)+80) * φ^(m+1) ≤
        (5 * ((m:ℝ)+80) * φ^m) * (6561/4000) := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ 5 * ((m:ℝ)+1+80) * (φ^m * (81/50)) := by gcongr
        _ ≤ _ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (pow_nonneg pos.le m)]
    apply (pow_le_pow_left₀ (by positivity) step 7).trans
    rw [mul_pow, show 61+5*(m+1) = 61+5*m+5 by omega, pow_add]
    exact mul_le_mul ih (by norm_num) (by positivity) (by positivity)

end

/-- A purely integral consequence. For 11t ≥ 7n the coefficient of n
is 7/5, exceeding the 4/3 first-pause coefficient by 1/15. -/
theorem linear (hn : 2 ≤ n) (win : Sequential ask {x | x.length = n} k u t) :
    min (7*n) (11*t) + 5*(3*t+u) ≤ 5*k + 56 := by
  have lower := HarmonicLiftThreeSurvivors.necessary hn win
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le (show 3*t+u+1 ≤ k by omega)
  by_cases dense : (m:ℝ)+1 < Real.sqrt 5 * (t+1)
  · have pos := Real.goldenRatio_pos
    have bound := golden hn win (m := m) (by omega) dense
    have bigger : (2:ℝ)^n ≤ 5 * ((m:ℝ)+80) * φ^m := bound.trans (by gcongr; norm_num)
    have pow := (pow_le_pow_left₀ (by positivity) bigger 7).trans (absorb m)
    rw [← pow_mul] at pow
    have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp pow
    omega
  have root : 11/5 ≤ Real.sqrt 5 := by rw [Real.le_sqrt] <;> norm_num
  have cmp : (11:ℝ)*t ≤ 5*(m+1) := by
    linarith [mul_le_mul_of_nonneg_right root (show 0 ≤ (t:ℝ)+1 by positivity)]
  have : 11*t ≤ 5*(m+1) := by exact_mod_cast cmp
  omega

/-- Both blocks have positive lie density. Widths eight and one
respectively give these two budgets in isolation. -/
theorem separate {a : ℕ} (ha : 0 < a)
    (first : Selects ask (80*a)) (second : Selects ask (10*a)) :
    Sequential ask {x | x.length = 80*a} (100*a-2) 0 a ∧
    Sequential ask {x | x.length = 10*a} (197*a-2) 0 (59*a) := by
  constructor
  · convert HarmonicLiftBacktrack.fixed first (d := 8) (by decide) a 0 using 1
    unfold HarmonicLiftBacktrack.fixedCost
    split <;> omega
  · convert HarmonicLiftBacktrack.fixed second (d := 1) (by decide) (59*a) 0 using 1
    unfold HarmonicLiftBacktrack.fixedCost
    split <;> omega

/-- Sharing the two lie allowances costs at least 9a-7 probes above
the separate budgets, even if the joint strategy has all binary cuts. -/
theorem seam {a extra : ℕ} (ha : 0 < a)
    (win : Sequential ask {x | x.length = 80*a+10*a}
      ((100*a-2)+(197*a-2)+extra) 0 (a+59*a)) :
    9*a-7 ≤ extra := by
  have bound := linear (by omega) win
  omega

end Max.HarmonicLiftDense
