import Navier.Hall.SampleData

/-!
# Sine enclosures on the Hall grid

At one 65536th of a grid step we use the cubic sine and quadratic cosine
estimates with a fourth-order error. Sixteen doublings then enclose the
first step. All remaining steps follow from the addition formulas. The
inequalities checked by kernel arithmetic compare products of naturals,
with the negative term in the cosine formula moved across the inequality.
-/

namespace Navier.Analysis.Hall.Grid

open Real

set_option autoImplicit false

private structure Box where
  sl : ℕ
  su : ℕ
  cl : ℕ
  cu : ℕ

private def Fits (d : ℕ) (a : Box) (x : ℝ) : Prop :=
  a.sl ≤ d * sin x ∧ d * sin x ≤ a.su ∧ a.cl ≤ d * cos x ∧ d * cos x ≤ a.cu

private abbrev Check (d : ℕ) (a b c : Box) : Prop :=
  d * c.sl ≤ a.sl * b.cl + a.cl * b.sl ∧
  a.su * b.cu + a.cu * b.su ≤ d * c.su ∧
  d * c.cl + a.su * b.su ≤ a.cl * b.cl ∧
  a.cu * b.cu ≤ d * c.cu + a.sl * b.sl

private theorem fits_add {d : ℕ} {a b c : Box} {x y : ℝ} (hd : 0 < d)
    (ha : Fits d a x) (hb : Fits d b y) (hc : Check d a b c) : Fits d c (x + y) := by
  obtain ⟨ax, au, ay, av⟩ := ha
  obtain ⟨bx, bu, by', bv⟩ := hb
  obtain ⟨cs, ct, ck, cl⟩ := hc
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have xs : (0 : ℝ) ≤ d * sin x := le_trans (by positivity) ax
  have xc : (0 : ℝ) ≤ d * cos x := le_trans (by positivity) ay
  have ys : (0 : ℝ) ≤ d * sin y := le_trans (by positivity) bx
  have yc : (0 : ℝ) ≤ d * cos y := le_trans (by positivity) by'
  rw [Fits, sin_add, cos_add]
  refine ⟨(mul_le_mul_iff_right₀ dp).mp ?_, (mul_le_mul_iff_right₀ dp).mp ?_,
    (mul_le_mul_iff_right₀ dp).mp ?_, (mul_le_mul_iff_right₀ dp).mp ?_⟩
  · calc
      _ ≤ (a.sl : ℝ) * b.cl + a.cl * b.sl := by exact_mod_cast cs
      _ ≤ (d * sin x) * (d * cos y) + (d * cos x) * (d * sin y) := by gcongr
      _ = _ := by ring
  · calc
      _ = (d * sin x) * (d * cos y) + (d * cos x) * (d * sin y) := by ring
      _ ≤ (a.su : ℝ) * b.cu + a.cu * b.su := by gcongr
      _ ≤ _ := by exact_mod_cast ct
  · calc
      _ ≤ (a.cl : ℝ) * b.cl - a.su * b.su := by
        rw [le_sub_iff_add_le]
        exact_mod_cast ck
      _ ≤ (d * cos x) * (d * cos y) - (d * sin x) * (d * sin y) := by gcongr
      _ = _ := by ring
  · calc
      _ = (d * cos x) * (d * cos y) - (d * sin x) * (d * sin y) := by ring
      _ ≤ (a.cu : ℝ) * b.cu - a.sl * b.sl := by gcongr
      _ ≤ _ := by
        rw [sub_le_iff_le_add]
        exact_mod_cast cl

private def grid (i : ℕ) : Box := ⟨lo i, hi i, cosLo i, cosHi i⟩

private theorem grid_checked :
    ∀ k : Fin 298, Check (2 ^ 80) (grid (k.val + 1)) (grid 1) (grid (k.val + 2)) := by
  decide +kernel

/-- Centers for 2^120 times the sine and cosine at successive doublings
of π / (600 * 65536). Only the first seventeen rows are used. -/
private def tinyCenter : ℕ → ℕ × ℕ
  | 0 => (106198448346551816717644800052, 1329227995784911630550175110378896978)
  | 1 => (212396896693102955551022222186, 1329227995784898903489279260701633912)
  | 2 => (424793793386200488027905421053, 1329227995784847995245695862398777524)
  | 3 => (849587586772357591462698656381, 1329227995784644362271362275686485988)
  | 4 => (1699175173544368106180499853547, 1329227995783829830374028032823464101)
  | 5 => (3398350347085959598401820884109, 1329227995780571702784692725149684660)
  | 6 => (6796700694149706285130238407849, 1329227995767539192427378114907496598)
  | 7 => (13593401388121709276874121085031, 1329227995715409150998545601185618113)
  | 8 => (27186802774821792206685273197839, 1329227995506888985290030382247990873)
  | 9 => (54373605538270573637758854557674, 1329227994672808322565006881689682363)
  | 10 => (108747210985557061099170092479971, 1329227991336485673409510882148502720)
  | 11 => (217494421243241433701028629500955, 1329227977991195104701094902534876154)
  | 12 => (434988836663501388654584825929930, 1329227924610033276484517711504032001)
  | 13 => (869977626743151882722021135250692, 1329227711085393109491496144956174758)
  | 14 => (1739954880815526541309842395080278, 1329226856986946775485576803172214377)
  | 15 => (3479906780265793131407844122204008, 1329223440594990782509163121457838374)
  | 16 => (6959789709640157573002401512306213, 1329209775056436273029685474953403713)
  | _ => (0, 0)

private def tiny (i : ℕ) : Box :=
  let (s, c) := tinyCenter i
  let r := (300000000 + 1000000 * i) * 2 ^ i
  ⟨s - r, s + r, c - r, c + r⟩

private theorem tiny_checked :
    ∀ k : Fin 16, Check (2 ^ 120) (tiny k.val) (tiny k.val) (tiny (k.val + 1)) := by
  decide +kernel

private theorem start : Fits (2 ^ 120) (tiny 0) (π / 39321600) := by
  let x := π / 39321600
  let a : ℝ := 3.14159265358979323846 / 39321600
  let b : ℝ := 3.14159265358979323847 / 39321600
  have ha : a ≤ x := div_le_div_of_nonneg_right pi_gt_d20.le (by norm_num)
  have hb : x ≤ b := div_le_div_of_nonneg_right pi_lt_d20.le (by norm_num)
  have hp : 0 ≤ x := by unfold x; positivity
  have small : |x| ≤ 1 := by rw [abs_of_nonneg hp]; exact hb.trans (by norm_num [b])
  have hs := sin_bound small
  have hc := cos_bound small
  rw [abs_of_nonneg hp, abs_le] at hs hc
  have h2l := pow_le_pow_left₀ (show 0 ≤ a by norm_num [a]) ha 2
  have h2u := pow_le_pow_left₀ hp hb 2
  have h3l := pow_le_pow_left₀ (show 0 ≤ a by norm_num [a]) ha 3
  have h3u := pow_le_pow_left₀ hp hb 3
  have h4 := pow_le_pow_left₀ hp hb 4
  change Fits (2 ^ 120) (tiny 0) x
  norm_num only [Fits, tiny, tinyCenter, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_zero,
    Nat.add_zero, pow_zero, mul_one]
  unfold a b at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hs.1, ha, h3u, h4]
  · linarith only [hs.2, hb, h3l, h4]
  · linarith only [hc.1, h2u, h4]
  · linarith only [hc.2, h2l, h4]

private theorem tiny_fits (k : ℕ) (hk : k ≤ 16) :
    Fits (2 ^ 120) (tiny k) (2 ^ k * (π / 39321600)) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have prev := ih (by omega)
    rw [pow_succ (2 : ℝ) k, mul_right_comm, mul_two]
    exact fits_add (by decide) prev prev (tiny_checked ⟨k, hk⟩)

private theorem first : Fits (2 ^ 80) (grid 1) (π / 600) := by
  have h := tiny_fits 16 le_rfl
  rw [show (2 : ℝ) ^ 16 * (π / 39321600) = π / 600 by ring, Fits,
    show (2 : ℕ) ^ 120 = 2 ^ 40 * 2 ^ 80 by decide, Nat.cast_mul, mul_assoc, mul_assoc] at h
  have pos : (0 : ℝ) < ((2 ^ 40 : ℕ) : ℝ) := by positivity
  refine ⟨(mul_le_mul_iff_right₀ pos).mp (le_trans ?_ h.1),
    (mul_le_mul_iff_right₀ pos).mp (h.2.1.trans ?_),
    (mul_le_mul_iff_right₀ pos).mp (le_trans ?_ h.2.2.1),
    (mul_le_mul_iff_right₀ pos).mp (h.2.2.2.trans ?_)⟩
  all_goals
    rw [← Nat.cast_mul, Nat.cast_le]
    decide +kernel

private theorem grid_fits {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ 299) :
    Fits (2 ^ 80) (grid i) (i * π / 600) := by
  induction i, hl using Nat.le_induction with
  | base => simpa using first
  | succ i h ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_div]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact fits_add (by decide) (ih (by omega)) first (grid_checked ⟨k, by omega⟩)

/-- Certified dyadic bounds for the positive quarter of the 1200-site sine grid. -/
theorem sample_bounds {i : ℕ} (hi' : i ∈ Finset.Icc 1 300) :
    (lo i : ℝ) / 2 ^ 80 ≤ Necessity.sample i ∧ Necessity.sample i ≤ (hi i : ℝ) / 2 ^ 80 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi'
  by_cases he : i = 300
  · subst i
    rw [Necessity.sample, show ((300 : ℕ) : ℝ) * π / 600 = π / 2 by push_cast; ring,
      sin_pi_div_two, show lo 300 = 2 ^ 80 by decide +kernel, show hi 300 = 2 ^ 80 by decide +kernel]
    norm_num
  have h := grid_fits hl (by omega)
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm (Necessity.sample i)]
  simpa only [grid, Nat.cast_pow, Nat.cast_ofNat, Necessity.sample] using And.intro h.1 h.2.1

/-- Higher harmonics can fold to zero even at a positive input sample. -/
theorem bounds (i : ℕ) (hi' : i ≤ 300) :
    (lo i : ℝ) / 2 ^ 80 ≤ Necessity.sample i ∧ Necessity.sample i ≤ (hi i : ℝ) / 2 ^ 80 := by
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · simp [Necessity.sample, show lo 0 = 0 by decide +kernel]
  exact sample_bounds (Finset.mem_Icc.mpr ⟨pos, hi'⟩)

end Navier.Analysis.Hall.Grid

/-- info: 'Navier.Analysis.Hall.Grid.sample_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Grid.sample_bounds

/-- info: 'Navier.Analysis.Hall.Grid.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Grid.bounds
