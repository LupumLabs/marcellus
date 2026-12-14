import Navier.Analysis.HallNecessityTrace
import Navier.Analysis.HallRadius442
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Physical weak exclusion through radius 441

The physical trace lower bound keeps the magnetic penalty alone. It
suffices at 1200 sites with rate cap 720000. The only non-combinatorial
certificate premise is a coarse variation upper bound on 222 nodes.
There is no assumed symmetry normalization or Fourier completion.
-/

namespace Navier.Analysis.Hall.Necessity

open Matrix Real Finset Polynomial Frontier
open Stencil (Supported)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {A : Law n} {R : ℕ} {l : ℝ}

theorem weak_of_strict (strict : Stencil.Strict l A) : Weak l A := by
  constructor
  · intro X Y _ _
    rw [dotProduct_comm (A *ᵥ Y), dotProduct_mulVec, ← mulVec_transpose, strict.1]
  intro X hx
  by_cases zero : X = 0
  · subst X
    have hf (r : Fin 4) : Stencil.field (0 : Stencil.Site n → ℝ) r = 0 := rfl
    simp [Stencil.physical, hf]
  exact (strict.2.2 X hx zero).1.le

private theorem magnetic_margin {u h : ℝ} (hl : 0 < l) (hh : 0 < h)
    (lower : 15 / 8 * u ^ 2 ≤ 2 * l * u * h - 1) :
    15 / (32 * l ^ 2) * (1 / h ^ 2) ≤ 2 * l * u * h - 1 := by
  have ge : 1 ≤ 2 * l * u * h := by linarith [sq_nonneg u]
  refine le_trans ?_ lower
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ ge (n := 2)]

/-- Direct signed-rule transfer for an arbitrary supported physical law
on any even cycle. The positive moment here has weight h⁻². -/
theorem physical_rule_bound {ι : Type*} {S : Finset ι} {θ w : ι → ℝ}
    (hn : 2 ∣ n) (hl : 0 < l) (support : Supported A R) (weak : Weak l A)
    (live : ∀ i ∈ S, sin (θ i) ≠ 0)
    (angle : ∀ i ∈ S, ∃ q : ℤ, n * θ i = (q : ℝ) * (2 * π))
    (rule : Reproduces S (fun i => sin (θ i) ^ 2) w (R / 2 + 1)) :
    75 * (∑ i ∈ S, max (w i) 0 * (1 / (sin (θ i) ^ 2) ^ 2)) ≤
      32 * l ^ 2 * (variation S w - 6) := by
  let g := C (2 * l) * extracted A * X
  have deg : g.natDegree ≤ R / 2 + 1 :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (extracted_degree support)) natDegree_X_le
  have bounds (i : ι) (hi : i ∈ S) :
      15 / (32 * l ^ 2) * (1 / (sin (θ i) ^ 2) ^ 2) ≤ g.eval (sin (θ i) ^ 2) - 1 ∧
      g.eval (sin (θ i) ^ 2) ≤ 7 / 5 := by
    obtain ⟨q, hq⟩ := angle i hi
    have trace := physical_gain hn weak (live i hi) hq
    simp only [g, eval_mul, eval_C, eval_X]
    exact ⟨magnetic_margin hl (sq_pos_of_ne_zero (live i hi)) trace.1, trace.2⟩
  have budget := rule.gain_margin deg (by simp [g]) (fun i hi => (bounds i hi).2)
  have lower : 15 / (32 * l ^ 2) * (∑ i ∈ S, max (w i) 0 * (1 / (sin (θ i) ^ 2) ^ 2)) ≤
      ∑ i ∈ S, max (w i) 0 * (g.eval (sin (θ i) ^ 2) - 1) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bounds i hi).1 (le_max_right _ _)
  have combined := (mul_le_mul_of_nonneg_left lower (show (0 : ℝ) ≤ 5 by norm_num)).trans budget
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at combined
  linarith only [combined]

def sample (i : ℕ) : ℝ := sin (i * π / 600)

private theorem sample_angle {i : ℕ} (hi : i ∈ Icc 1 300) :
    0 < i * π / 600 ∧ i * π / 600 ≤ π / 2 := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hi
  have hlo : (1 : ℝ) ≤ i := by exact_mod_cast lo
  have hhi : (i : ℝ) ≤ 300 := by exact_mod_cast hi
  constructor
  · exact div_pos (mul_pos (one_pos.trans_le hlo) pi_pos) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hhi pi_pos.le]

theorem sample_pos {i : ℕ} (hi : i ∈ Icc 1 300) : 0 < sample i :=
  sin_pos_of_pos_of_lt_pi (sample_angle hi).1 ((sample_angle hi).2.trans_lt (by linarith [pi_pos]))

theorem sample_strictMono : StrictMonoOn (fun i => sample i ^ 2) (↑(Icc 1 300 : Finset ℕ)) := by
  intro i hi j hj lt
  have inside {k : ℕ} (hk : k ∈ Icc 1 300) : k * π / 600 ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [(sample_angle hk).1, pi_pos], (sample_angle hk).2⟩
  have inc : sample i < sample j := by
    apply strictMonoOn_sin (inside hi) (inside hj)
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast lt) pi_pos) (by norm_num)
  exact pow_lt_pow_left₀ inc (sample_pos hi).le (by decide : (2 : ℕ) ≠ 0)

theorem sample_inj {S : Finset ℕ} (sub : S ⊆ Icc 1 300) :
    Set.InjOn (fun i => sample i ^ 2) S := sample_strictMono.injOn.mono (coe_subset.mpr sub)

theorem sample_tiny : sample 1 ^ 2 ≤ 1 / 30000 := by
  have small : sample 1 ≤ 3.15 / 600 := by
    rw [sample, Nat.cast_one, one_mul]
    exact (sin_lt (by positivity)).le.trans (div_le_div_of_nonneg_right pi_lt_d2.le (by norm_num))
  exact (pow_le_pow_left₀ (sample_pos (by simp : 1 ∈ Icc 1 300)).le small 2).trans (by norm_num)

/-- A one-node parametric exclusion on this cycle. Retaining the actual
first weight permits sharper bounds than replacing it with one. -/
theorem first_budget {S : Finset ℕ} {A : Law 1200}
    (sub : S ⊆ Icc 1 300) (size : S.card = 222) (mem : 1 ∈ S)
    (radius : R ≤ 441) (hl : 0 < l) (support : Supported A R) (weak : Weak l A) :
    let w := knots S (fun i => sample i ^ 2)
    75 * w 1 ≤ 32 * l ^ 2 * (variation S w - 6) * (sample 1 ^ 2) ^ 2 := by
  let w := knots S (fun i => sample i ^ 2)
  have rule : Reproduces S (fun i => sample i ^ 2) w (R / 2 + 1) :=
    fun p deg => knots_reproduce (sample_inj sub) (d := 221) size p (by omega)
  have bound := physical_rule_bound (θ := fun i : ℕ => i * π / 600)
    (by decide) hl support weak (fun i hi => (sample_pos (sub hi)).ne')
    (fun i _ => ⟨i, by push_cast; ring⟩) rule
  have first : w 1 * (1 / (sample 1 ^ 2) ^ 2) ≤
      ∑ i ∈ S, max (w i) 0 * (1 / (sample i ^ 2) ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left (w 1) 0) (by positivity)).trans ?_
    apply single_le_sum (f := fun i => max (w i) 0 * (1 / (sample i ^ 2) ^ 2)) _ mem
    intro i _
    exact mul_nonneg (le_max_right _ _) (by positivity)
  have le : 75 * (w 1 * (1 / (sample 1 ^ 2) ^ 2)) ≤ 32 * l ^ 2 * (variation S w - 6) :=
    (mul_le_mul_of_nonneg_left first (by norm_num)).trans bound
  have pos := sample_pos (sub mem)
  rwa [← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_iff₀ (by positivity)] at le

/-- Physical weak impossibility below radius 442 at the specified rate
budget. In particular A need not be circulant or preserve live inputs. -/
theorem no_weak_441 {S : Finset ℕ} {R : ℕ} {l : ℝ} {A : Law 1200}
    (sub : S ⊆ Icc 1 300) (size : S.card = 222) (mem : 1 ∈ S)
    (mass : variation S (knots S (fun i => sample i ^ 2)) ≤ 6001 / 1000)
    (radius : R ≤ 441) (hl : 0 < l) (cap : l ≤ 720000)
    (support : Supported A R) : ¬ Weak l A := by
  intro weak
  let w := knots S (fun i => sample i ^ 2)
  have hw : 1 ≤ w 1 := by
    apply Hall.Radius.first_weight (h := fun i => sample i ^ 2) (sq_pos_of_pos (sample_pos (sub mem)))
    intro i hi ne
    exact sample_strictMono (sub mem) (sub hi) (lt_of_le_of_ne (mem_Icc.mp (sub hi)).1 ne.symm)
  have lower : 75 * w 1 ≤ 32 * l ^ 2 * (variation S w - 6) * (sample 1 ^ 2) ^ 2 :=
    first_budget sub size mem radius hl support weak
  have upper : 32 * l ^ 2 * (variation S w - 6) * (sample 1 ^ 2) ^ 2 ≤
      32 * 720000 ^ 2 * (6001 / 1000 - 6) * (1 / 30000 : ℝ) ^ 2 := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ (sq_nonneg _) sample_tiny 2)
      (sq_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub mass le_rfl) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl.le cap 2) (by norm_num)) (by norm_num))
  linarith only [hw, lower, upper]

end
end Navier.Analysis.Hall.Necessity

/-- info: 'Navier.Analysis.Hall.Necessity.weak_of_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.weak_of_strict

/-- info: 'Navier.Analysis.Hall.Necessity.physical_rule_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.physical_rule_bound

/-- info: 'Navier.Analysis.Hall.Necessity.sample_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.sample_pos

/-- info: 'Navier.Analysis.Hall.Necessity.sample_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.sample_strictMono

/-- info: 'Navier.Analysis.Hall.Necessity.sample_inj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.sample_inj

/-- info: 'Navier.Analysis.Hall.Necessity.sample_tiny' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.sample_tiny

/-- info: 'Navier.Analysis.Hall.Necessity.first_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.first_budget

/-- info: 'Navier.Analysis.Hall.Necessity.no_weak_441' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.no_weak_441
