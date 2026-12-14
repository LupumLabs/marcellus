import Navier.Analysis.HallRadiusModal
import Navier.Analysis.HallFrontier
import Navier.Analysis.HallTrial
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Reducing the Hall trial from radius 444 to 442

Use two gains with a common missing zero. The degree-221 gain A supplies
the odd couplings. Mix it with the degree-222 gain B for the even ones.
The velocity correction is a multiple of A, so both even entries have
degree at most 221. The odd entries have degree at most 220 before C.

The final theorem turns finite scalar tests on the specified gain formulas
into modal strictness and the four polynomial bounds. The certificate data
and numerical enclosures are external to this implication.
-/

namespace Navier.Analysis.Hall.Radius

open Polynomial Finset Frontier

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {I S : Finset ι} {s h : ι → ℝ} {g q b : ℝ[X]} {l : ℝ} {d : ℕ}

/-- The four radius bounds and all strict real modal conclusions. The odd
entries are multiplied by the rephased symbol s of C. -/
def Realized (I : Finset ι) (s : ι → ℝ) (l : ℝ) (d : ℕ) : Prop :=
  ∃ c u z f : ℝ[X], c.natDegree ≤ d - 1 ∧ u.natDegree ≤ d ∧ z.natDegree ≤ d ∧
    f.natDegree ≤ d - 1 ∧ ∀ i ∈ I, Strict l (s i)
      (c.eval (s i ^ 2) * s i) (u.eval (s i ^ 2)) (z.eval (s i ^ 2)) (f.eval (s i ^ 2) * s i)

private theorem trial_eval (hl : 0 < l) (zero : g.eval 0 = 0) {x : ℝ} (hx : 0 < x) :
    (trialPoly l g).eval (x ^ 2) = g.eval (x ^ 2) / (2 * l * x ^ 2) := by
  apply (eq_div_iff (by positivity)).mpr
  have eq := congrArg (Polynomial.eval (x ^ 2)) (trial_division hl zero)
  simp only [eval_mul, eval_C, eval_X] at eq
  linarith only [eq]

/-- A general even-radius construction. The two odd gains need only reach
degree d. The magnetic gain may reach degree d+1. -/
theorem realize (hd : 0 < d) (hl : 0 < l) (hs : ∀ i ∈ I, 0 < s i)
    (dg : g.natDegree ≤ d + 1) (dq : q.natDegree ≤ d) (db : b.natDegree ≤ d)
    (zg : g.eval 0 = 0) (zq : q.eval 0 = 0) (zb : b.eval 0 = 0)
    (tests : ∀ i ∈ I, Tests l (s i) (g.eval (s i ^ 2)) (q.eval (s i ^ 2)) (b.eval (s i ^ 2))) :
    Realized I s l d := by
  let c := C (1 / 2) * trialPoly l q
  let u := trialPoly l g
  let z := u - C (8 * l)⁻¹ * (q + b)
  let f := C (-1 / 2) * trialPoly l b
  have du : u.natDegree ≤ d := by
    simpa only [u, Nat.succ_sub_one] using (trial_degrees l (Nat.succ_pos d) dg).1
  refine ⟨c, u, z, f, (natDegree_C_mul_le _ _).trans (trial_degrees l hd dq).1, du,
    (natDegree_sub_le _ _).trans (max_le du ((natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans (max_le dq db)))),
    (natDegree_C_mul_le _ _).trans (trial_degrees l hd db).1, ?_⟩
  intro i hi
  have pos := hs i hi
  apply tests_sound hl pos (tests i hi)
  · rw [show c = C (1 / 2) * trialPoly l q from rfl, eval_mul, eval_C, trial_eval hl zq pos]
    field_simp
    ring
  · exact trial_eval hl zg pos
  · unfold z
    rw [eval_sub, eval_mul, eval_C, eval_add, div_eq_inv_mul]
  unfold f
  rw [eval_mul, eval_C, trial_eval hl zb pos]
  field_simp
  ring

/-- Degree-d ordinary signed-contact gain, normalized at h=0. -/
def ordinary [DecidableEq ι] (S : Finset ι) (h : ι → ℝ) : ℝ[X] :=
  C (6 / 5) * (1 - C (variation S (knots S h))⁻¹ * envelope S h (fun _ => -1) (fun _ => 1))

theorem ordinary_spec [DecidableEq ι] (inj : Set.InjOn h S) (size : S.card = d + 1) :
    (ordinary S h).natDegree ≤ d ∧ (ordinary S h).eval 0 = 0 := by
  have pos : 0 < variation S (knots S h) := by
    have rule := knots_reproduce inj size
    have lower := rule.eval_le (p := 1) (by simp) (fun _ _ => by simp)
    simpa using lt_of_lt_of_le (by simp : (0 : ℝ) < |(1 : ℝ[X]).eval 0|) lower
  have eq : charge S (fun _ => -1) (fun _ => 1) (knots S h) = variation S (knots S h) := by
    refine sum_congr rfl fun i _ => ?_
    rw [contact]
    split
    next hp => rw [abs_of_pos hp, mul_one]
    next hn => rw [abs_of_nonpos (not_lt.mp hn), mul_neg_one]
  unfold ordinary
  constructor
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (envelope_degree inj size _ _))))
  simp only [eval_mul, eval_C, eval_sub, eval_one, envelope_origin, eq,
    inv_mul_cancel₀ pos.ne', sub_self, mul_zero]

/-- Read the external Chebyshev sample polynomial in the h coordinate. -/
def gainSeries (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (a k) * (Chebyshev.T ℝ k).comp (1 - C 2 * X)

theorem gainSeries_spec {n : ℕ} {a : ℕ → ℝ} (zero : ∑ k ∈ range (n + 1), a k = 0) :
    (gainSeries n a).natDegree ≤ n ∧ (gainSeries n a).eval 0 = 0 := by
  have dx : (1 - C (2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  unfold gainSeries
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k dx).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))
  simpa [eval_finsetSum, eval_comp, Chebyshev.T_eval_one] using zero

def mixed (A B : ℝ[X]) : ℝ[X] := C (51 / 100) * A + C (49 / 100) * B
def raised (A : ℝ[X]) : ℝ[X] := C (5013 / 5000) * A
def lowered (A : ℝ[X]) : ℝ[X] := C (1999 / 2000) * A

private theorem mixed_degree {A B : ℝ[X]} (dA : A.natDegree ≤ d) (dB : B.natDegree ≤ d + 1) :
    (mixed A B).natDegree ≤ d + 1 :=
  (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (dA.trans (Nat.le_succ _)))
      ((natDegree_C_mul_le _ _).trans dB))

/-- Check (g,q,b) at the common rate using the two scalar gain values. -/
def Row442 (s A B : ℝ) : Prop :=
  Tests 720000 s (51 / 100 * A + 49 / 100 * B) (5013 / 5000 * A) (1999 / 2000 * A)

/-- A pair of independently supplied polynomials can replace the
interpolant and series, provided both degree caps and zeros hold. -/
theorem of_pair {A B : ℝ[X]} (hs : ∀ i ∈ I, 0 < s i)
    (dA : A.natDegree ≤ 221) (dB : B.natDegree ≤ 222)
    (zA : A.eval 0 = 0) (zB : B.eval 0 = 0)
    (rows : ∀ i ∈ I, Row442 (s i) (A.eval (s i ^ 2)) (B.eval (s i ^ 2))) :
    Realized I s 720000 221 := by
  apply realize (g := mixed A B) (q := raised A) (b := lowered A) (by decide) (by norm_num) hs
  · exact mixed_degree dA dB
  · exact (natDegree_C_mul_le _ _).trans dA
  · exact (natDegree_C_mul_le _ _).trans dA
  · simp [mixed, zA, zB]
  · simp [raised, zA]
  · simp [lowered, zA]
  intro i hi
  simp only [mixed, raised, lowered, eval_add, eval_mul, eval_C]
  exact rows i hi

/-- witness interface, including exact division, degree accounting
and simultaneous strictness. The sample enclosures remain a separate step. -/
theorem radius442 [DecidableEq ι] {a : ℕ → ℝ} (hs : ∀ i ∈ I, 0 < s i)
    (inj : Set.InjOn (fun i => s i ^ 2) S) (size : S.card = 222)
    (zero : ∑ k ∈ range 223, a k = 0)
    (rows : ∀ i ∈ I, Row442 (s i)
      ((ordinary S (fun j => s j ^ 2)).eval (s i ^ 2)) ((gainSeries 222 a).eval (s i ^ 2))) :
    Realized I s 720000 221 := by
  let A := ordinary S (fun j => s j ^ 2)
  let B := gainSeries 222 a
  obtain ⟨dA, zA⟩ : A.natDegree ≤ 221 ∧ A.eval 0 = 0 := ordinary_spec inj size
  obtain ⟨dB, zB⟩ : B.natDegree ≤ 222 ∧ B.eval 0 = 0 := gainSeries_spec zero
  exact of_pair hs dA dB zA zB rows

/-- The first Lagrange weight is at least one on any positive support.
The support is ordered only through the hypothesis on its first point. -/
theorem first_weight [DecidableEq ι] {j : ι} (hj : 0 < h j)
    (first : ∀ i ∈ S, i ≠ j → h j < h i) : 1 ≤ knots S h j := by
  rw [knots, Lagrange.basis, eval_prod]
  apply one_le_prod
  intro i hi
  obtain ⟨ne, mem⟩ := mem_erase.mp hi
  have lt := first i mem ne
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub,
    ← div_eq_inv_mul, le_div_iff_of_neg (sub_neg.mpr lt)]
  linarith

/-- A coarse exclusion suffices at all radii through 441. Only one positive
moment entry and an upper bound on variation need interval verification. -/
theorem no_weak_441 [DecidableEq ι] {j : ι} (sub : S ⊆ I)
    (hs : ∀ i ∈ I, 0 < s i) (inj : Set.InjOn (fun i => s i ^ 2) S) (size : S.card = 222)
    (mem : j ∈ S) (first : ∀ i ∈ S, i ≠ j → s j ^ 2 < s i ^ 2)
    (tiny : s j ^ 2 ≤ 1 / 30000)
    (mass : variation S (knots S (fun i => s i ^ 2)) ≤ 6001 / 1000)
    {R : ℕ} (radius : R ≤ 441) (hl : 0 < l) (cap : l ≤ 720000)
    {u : ℝ[X]} (degree : u.natDegree ≤ R / 2) (c z f : ι → ℝ) :
    ¬ ∀ i ∈ I, Nonneg (residual l (s i) (c i) (u.eval (s i ^ 2)) (z i) (f i)) := by
  intro weak
  let w := knots S (fun i => s i ^ 2)
  have rule : Reproduces S (fun i => s i ^ 2) w (R / 2 + 1) :=
    fun p deg => knots_reproduce inj (d := 221) size p (by omega)
  obtain ⟨surplus, rate⟩ := weak_rule_bound (c := c) (z := z) (f := f) hl
    (fun i hi => hs i (sub hi)) degree rule (fun i hi => weak i (sub hi))
  have pos := hs j (sub mem)
  have hw : 1 ≤ w j := first_weight (h := fun i => s i ^ 2) (sq_pos_of_pos pos) first
  have large : 900000000 ≤ weight (s j) := by
    rw [weight, le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (sq_nonneg (s j)) tiny 2,
      sq_nonneg (max (1 - correction (s j)) 0)]
  have low : 900000000 ≤ positiveMoment S s w := by
    apply le_trans (b := max (w j) 0 * weight (s j))
    · exact large.trans (le_mul_of_one_le_left (by linarith) (hw.trans (le_max_left _ _)))
    apply single_le_sum _ mem
    intro i _
    exact mul_nonneg (le_max_right _ _) (by unfold weight; positivity)
  have bound := (div_le_iff₀ (sub_pos.mpr surplus)).mp rate
  have high : l ^ 2 * (variation S w - 6) ≤ 720000 ^ 2 * (6001 / 1000 - 6) :=
    mul_le_mul (pow_le_pow_left₀ hl.le cap 2) (sub_le_sub mass le_rfl)
      (sub_nonneg.mpr surplus.le) (by norm_num)
  linarith only [bound, high, low]

end
end Navier.Analysis.Hall.Radius

/-- info: 'Navier.Analysis.Hall.Radius.realize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.realize

/-- info: 'Navier.Analysis.Hall.Radius.ordinary_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.ordinary_spec

/-- info: 'Navier.Analysis.Hall.Radius.gainSeries_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.gainSeries_spec

/-- info: 'Navier.Analysis.Hall.Radius.radius442' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.radius442

/-- info: 'Navier.Analysis.Hall.Radius.first_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.first_weight

/-- info: 'Navier.Analysis.Hall.Radius.no_weak_441' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.no_weak_441

/-- info: 'Navier.Analysis.Hall.Radius.of_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Radius.of_pair
