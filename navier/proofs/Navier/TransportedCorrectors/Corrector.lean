import Navier.ReachedBlockOrbit.Blocks
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

/-!
# Finite transported correctors

The sources are injected after their pair transports. The oscillation bounds
allow an arbitrary additive constant at each time. Physical endpoint pins, if
imposed on a proposed corrector, are additional constraints.
-/

namespace Navier.TransportedCorrectors.Corrector

open scoped BigOperators Matrix

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype ι] [DecidableEq ι]

/-- A bound on max minus min, expressed without choosing an anchor. -/
def OscLE (x : ι → K) (R : K) : Prop := ∀ i j, x i - x j ≤ R

omit [DecidableEq ι] in
theorem oscLE_iff_center [Nonempty ι] {x : ι → K} {R : K} :
    OscLE x R ↔ ∃ c : K, ∀ i, |x i - c| ≤ R / 2 := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    refine ⟨x j + R / 2, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hj i (Finset.mem_univ _)]
    · linarith only [h i j]
  · rintro ⟨c, hc⟩ i j
    linarith only [(abs_le.mp (hc i)).2, (abs_le.mp (hc j)).1]

/-- Support of the oscillation ball on a zero-mass row. -/
def allowance (v : ι → K) (R : K) : K := (∑ i, |v i|) * (R / 2)

def ZeroMass (v : ι → K) : Prop := ∑ i, v i = 0

omit [DecidableEq ι] in
theorem abs_dot_le_allowance [Nonempty ι] {v x : ι → K} {R : K}
    (hv : ZeroMass v) (hx : OscLE x R) : |v ⬝ᵥ x| ≤ allowance v R := by
  obtain ⟨c, hc⟩ := oscLE_iff_center.mp hx
  have heq : v ⬝ᵥ x = ∑ i, v i * (x i - c) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      show ∑ i, v i = 0 from hv, zero_mul, sub_zero]
  rw [heq, allowance, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)

omit [DecidableEq ι] in
theorem allowance_attained [Nonempty ι] (v : ι → K) {R : K} (hR : 0 ≤ R) :
    ∃ x : ι → K, OscLE x R ∧ v ⬝ᵥ x = allowance v R := by
  let x : ι → K := fun i => if 0 ≤ v i then R / 2 else -(R / 2)
  have hhalf : 0 ≤ R / 2 := div_nonneg hR (by norm_num)
  refine ⟨x, oscLE_iff_center.mpr ⟨0, fun i => ?_⟩, ?_⟩
  · by_cases h : 0 ≤ v i <;> simp [x, h, abs_of_nonneg hhalf]
  · unfold dotProduct allowance
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ v i
    · simp [x, h, abs_of_nonneg h]
    · simp [x, h, abs_of_neg (lt_of_not_ge h)]

omit [Fintype ι] [DecidableEq ι] in
/-- Subtracting a constant leaves every ordered spatial difference unchanged. -/
theorem oscLE_shift (x : ι → K) (c R : K) :
    OscLE (fun i => x i - c) R ↔ OscLE x R := by
  constructor <;> intro h i j <;> have hij := h i j <;> dsimp at hij ⊢ <;> linarith

/-- One coordinate of each potential may be set to zero. The compensating
constant belongs to the defect, whose oscillation is unchanged. -/
theorem anchor_step (H : Matrix.rowStochastic K ι) {F u w e : ι → K} (a : ι)
    (hc : F = w - H.val *ᵥ u + e) :
    F = (w - fun _ => w a) - H.val *ᵥ (u - fun _ => u a) +
      (e + fun _ => w a - u a) := by
  have hconst (c : K) : H.val *ᵥ (fun _ => c) = fun _ => c := by
    funext i
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic H.property]
  rw [hc, Matrix.mulVec_sub, hconst]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem zeroMass_pull {v : ι → K} (hv : ZeroMass v) (H : Matrix.rowStochastic K ι) :
    ZeroMass (v ᵥ* H.val) := by
  have hone : v ⬝ᵥ (1 : ι → K) = 0 := by simpa [dotProduct, ZeroMass] using hv
  have heq : (v ᵥ* H.val) ⬝ᵥ (1 : ι → K) = 0 := by
    rw [← Matrix.dotProduct_mulVec, Matrix.one_vecMul_of_mem_rowStochastic H.property, hone]
  simpa [dotProduct, ZeroMass] using heq

omit [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K] in
theorem zeroMass_sub {v w : ι → K} (hv : ZeroMass v) (hw : ZeroMass w) :
    ZeroMass (v - w) := by
  change ∑ i, (v i - w i) = 0
  rw [Finset.sum_sub_distrib, hv, hw, sub_zero]

/-- Chronological response of any finite prefix, with an independently chosen input. -/
def run (H : ℕ → Matrix.rowStochastic K ι) (F : ℕ → ι → K) (x : ι → K) :
    ℕ → ι → K
  | 0 => x
  | n + 1 => (H n).val *ᵥ run H F x n + F n

def product (H : ℕ → Matrix.rowStochastic K ι) : ℕ → Matrix.rowStochastic K ι
  | 0 => 1
  | n + 1 => H n * product H n

/-- Starting the time indices at any desired pair gives the reset identity on
that interval. The defect response transports each defect through its suffix. -/
theorem telescope (H : ℕ → Matrix.rowStochastic K ι) (F u e : ℕ → ι → K) (N : ℕ)
    (hc : ∀ n < N, F n = u (n + 1) - (H n).val *ᵥ u n + e n) :
    run H F 0 N = u N - (product H N).val *ᵥ u 0 + run H e 0 N := by
  induction N with
  | zero => simp [run, product]
  | succ n ih =>
    simp only [run, product, Submonoid.coe_mul]
    rw [ih (fun k hk => hc k (Nat.lt_trans hk (Nat.lt_succ_self _))), hc n (Nat.lt_succ_self _),
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel

/-- The normalized source keeps both actual secants fixed and passes both
remaps. Multiplication by the physical duration restores the affine step. -/
theorem actual_pair_step (p : ReachedBlockOrbit.Blocks.Pair ι) (x : ι → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ReachedBlockOrbit.Blocks.run (p.stages h hh) x =
      (ReachedBlockOrbit.Blocks.transport (p.stages h hh)).val *ᵥ x +
      h • ReachedBlockOrbit.Blocks.run (p.stages 1 zero_le_one) 0 := by
  rw [ReachedBlockOrbit.Blocks.run_affine, p.run_eq hh, p.run_eq zero_le_one]
  simp only [Matrix.mulVec_zero, zero_add, one_smul]

section Dual

variable (H : ℕ → Matrix.rowStochastic K ι) (F u e v : ℕ → ι → K)

/-- Collecting coefficients of the same potential before taking absolute
values leaves the mismatch of adjacent probe rows at every interior time. -/
theorem sum_by_parts (N : ℕ)
    (hc : ∀ n ≤ N, F n = u (n + 1) - (H n).val *ᵥ u n + e n) :
    ∑ n ∈ Finset.range (N + 1), v n ⬝ᵥ F n =
      v N ⬝ᵥ u (N + 1) - (v 0 ᵥ* (H 0).val) ⬝ᵥ u 0 +
      (∑ n ∈ Finset.range N, (v n - v (n + 1) ᵥ* (H (n + 1)).val) ⬝ᵥ u (n + 1)) +
      ∑ n ∈ Finset.range (N + 1), v n ⬝ᵥ e n := by
  induction N with
  | zero => simp [hc 0 le_rfl, dotProduct_add, dotProduct_sub, Matrix.dotProduct_mulVec]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => v k ⬝ᵥ F k), ih (fun k hk => hc k (Nat.le_succ_of_le hk)),
      Finset.sum_range_succ (fun k => (v k - v (k + 1) ᵥ* (H (k + 1)).val) ⬝ᵥ u (k + 1)),
      Finset.sum_range_succ (fun k => v k ⬝ᵥ e k) (n + 1), hc (n + 1) le_rfl]
    simp only [dotProduct_add, dotProduct_sub, sub_dotProduct, Matrix.dotProduct_mulVec]
    abel

/-- Dual necessity for a prefix of `N+1` pairs. Each row is free to change
with time. The first and final potential charges both appear. -/
theorem dual_necessary [Nonempty ι] (R ε : ℕ → K) (N : ℕ)
    (hc : ∀ n ≤ N, F n = u (n + 1) - (H n).val *ᵥ u n + e n)
    (hu : ∀ n ≤ N + 1, OscLE (u n) (R n)) (he : ∀ n ≤ N, OscLE (e n) (ε n))
    (hv : ∀ n ≤ N, ZeroMass (v n)) :
    |∑ n ∈ Finset.range (N + 1), v n ⬝ᵥ F n| ≤
      allowance (v N) (R (N + 1)) + allowance (v 0 ᵥ* (H 0).val) (R 0) +
      (∑ n ∈ Finset.range N, allowance (v n - v (n + 1) ᵥ* (H (n + 1)).val) (R (n + 1))) +
      ∑ n ∈ Finset.range (N + 1), allowance (v n) (ε n) := by
  rw [sum_by_parts H F u e v N hc]
  have hend := abs_dot_le_allowance (hv N le_rfl) (hu (N + 1) le_rfl)
  have hstart := abs_dot_le_allowance (zeroMass_pull (hv 0 (Nat.zero_le _)) (H 0))
    (hu 0 (Nat.zero_le _))
  have hpair :
      |v N ⬝ᵥ u (N + 1) - (v 0 ᵥ* (H 0).val) ⬝ᵥ u 0| ≤
        allowance (v N) (R (N + 1)) + allowance (v 0 ᵥ* (H 0).val) (R 0) := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add hend ((abs_neg _).le.trans hstart))
  have hmiddle :
      |∑ n ∈ Finset.range N, (v n - v (n + 1) ᵥ* (H (n + 1)).val) ⬝ᵥ u (n + 1)| ≤
        ∑ n ∈ Finset.range N, allowance (v n - v (n + 1) ᵥ* (H (n + 1)).val) (R (n + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := Finset.mem_range.mp hn
    exact abs_dot_le_allowance (zeroMass_sub (hv n hn'.le)
      (zeroMass_pull (hv (n + 1) hn') _)) (hu (n + 1) (Nat.succ_le_succ hn'.le))
  have herror :
      |∑ n ∈ Finset.range (N + 1), v n ⬝ᵥ e n| ≤
        ∑ n ∈ Finset.range (N + 1), allowance (v n) (ε n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact abs_dot_le_allowance (hv n hn') (he n hn')
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hpair hmiddle)) herror)

end Dual

/-- Endpoint potentials for a single reset interval may be chosen separately
from those used for every other interval. -/
def EndpointFits (H : Matrix.rowStochastic K ι) (C : ι → K) (R S : K) : Prop :=
  ∃ x : ι → K, OscLE x R ∧ OscLE (H.val *ᵥ x + C) S

/-- A step with defect allowance `ε` passes the endpoint test with `ε`
charged at the output. This includes arbitrary constant defects at zero cost. -/
theorem endpointFits_of_step (H : Matrix.rowStochastic K ι) {F u w e : ι → K} {R S ε : K}
    (hc : F = w - H.val *ᵥ u + e) (hu : OscLE u R) (hw : OscLE w S) (he : OscLE e ε) :
    EndpointFits H F R (S + ε) := by
  refine ⟨u, hu, ?_⟩
  have hstep : H.val *ᵥ u + F = w + e := by rw [hc]; abel
  rw [hstep]
  intro i j
  simp only [Pi.add_apply]
  linarith only [hw i j, he i j]

/-- The terminal row may be any zero-mass row, including any spatial dipole. -/
theorem endpoint_test [Nonempty ι] {H : Matrix.rowStochastic K ι} {v C : ι → K}
    {R S : K} (hv : ZeroMass v) (h : EndpointFits H C R S) :
    |v ⬝ᵥ C| ≤ allowance v S + allowance (v ᵥ* H.val) R := by
  obtain ⟨x, hx, hy⟩ := h
  have hrow : v ⬝ᵥ C = v ⬝ᵥ (H.val *ᵥ x + C) + -((v ᵥ* H.val) ⬝ᵥ x) := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec]
    abel
  rw [hrow]
  exact (abs_add_le _ _).trans (add_le_add (abs_dot_le_allowance hv hy)
    ((abs_neg _).le.trans (abs_dot_le_allowance (zeroMass_pull hv H) hx)))

namespace Averaging

/-- These three interior sites may be transported by adjacent pair averages. -/
def left : Matrix.rowStochastic ℚ (Fin 3) :=
  ⟨!![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 1], Matrix.mem_rowStochastic_iff_sum.mpr (by decide +kernel)⟩

def right : Matrix.rowStochastic ℚ (Fin 3) :=
  ⟨!![1, 0, 0; 0, 1/2, 1/2; 0, 1/2, 1/2], Matrix.mem_rowStochastic_iff_sum.mpr (by decide +kernel)⟩

theorem noncommuting : left * right ≠ right * left := by
  intro h
  have heq := congrArg (fun M : Matrix.rowStochastic ℚ (Fin 3) => M.val 0 1) h
  exact (by decide +kernel : (left * right).val 0 1 ≠ (right * left).val 0 1) heq

def transport : ℕ → Matrix.rowStochastic ℚ (Fin 3)
  | 0 => left
  | _ + 1 => right

def source : ℕ → Fin 3 → ℚ
  | 0 => ![0, 1/2, 0]
  | _ + 1 => ![0, 0, 1/2]

def probe : ℕ → Fin 3 → ℚ
  | 0 => ![-1, 1, 0]
  | _ + 1 => ![-1, 0, 1]

/-- These are all three nonempty intervals of the two-step word. Even the
exact endpoint inequality in `endpoint_test` holds for every test row. -/
theorem all_intervals_fit :
    EndpointFits left (source 0) (1/2) (1/2) ∧
    EndpointFits right (source 1) (1/2) (1/2) ∧
    EndpointFits (right * left) (right.val *ᵥ source 0 + source 1) (1/2) (1/2) := by
  refine ⟨⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩, ⟨![0, 0, -1/2], ?_, ?_⟩⟩ <;> simp only [OscLE] <;> decide +kernel

private theorem probe_zero (n : ℕ) : ZeroMass (probe n) := by
  cases n <;> simp only [probe, ZeroMass] <;> decide +kernel

/-- The exact source charge is one. The price of the two endpoints and the
one intervening mismatch is just `3R/2`, even if zero-oscillation defects
are allowed to have arbitrary time-dependent constant values. -/
theorem radius_floor (R : ℚ) (u e : ℕ → Fin 3 → ℚ)
    (hc : ∀ n ≤ 1, source n = u (n + 1) - (transport n).val *ᵥ u n + e n)
    (hu : ∀ n ≤ 2, OscLE (u n) R) (he : ∀ n ≤ 1, OscLE (e n) 0) : 2/3 ≤ R := by
  have h := dual_necessary transport source u e probe (fun _ => R) (fun _ => 0) 1
    hc hu he (fun n _ => probe_zero n)
  have hcharge : |∑ n ∈ Finset.range 2, probe n ⬝ᵥ source n| = 1 := by decide +kernel
  have hfirst : (∑ i, |(probe 0 ᵥ* (transport 0).val) i|) = 0 := by decide +kernel
  have hmiddle : (∑ i, |(probe 0 - probe 1 ᵥ* (transport 1).val) i|) = 1 := by decide +kernel
  have hlast : (∑ i, |probe 1 i|) = 2 := by decide +kernel
  rw [hcharge] at h
  simp only [Finset.sum_range_one, allowance, hfirst, hmiddle, hlast, zero_div,
    mul_zero, Finset.sum_const_zero, zero_mul, one_mul, add_zero] at h
  linarith

/-- The lower bound is attained by one coherent three-time field. -/
theorem radius_attained :
    ∃ x y z : Fin 3 → ℚ, OscLE x (2/3) ∧ OscLE y (2/3) ∧ OscLE z (2/3) ∧
      y = left.val *ᵥ x + source 0 ∧ z = right.val *ᵥ y + source 1 := by
  refine ⟨![0, 0, -1/6], ![0, 1/2, -1/6], ![0, 1/6, 2/3], ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try unfold OscLE) <;> decide +kernel

end Averaging

namespace SingleStep

/-- A passive stencil with fixed physical endpoints and positive diagonal. -/
def stencil : Matrix.rowStochastic ℚ (Fin 3) :=
  ⟨!![1, 0, 0; 1/4, 1/2, 1/4; 0, 0, 1],
    Matrix.mem_rowStochastic_iff_sum.mpr (by decide +kernel)⟩

def source : Fin 3 → ℚ := ![0, 1/2, 0]

def dipole (i j k : Fin 3) : ℚ := (if k = i then 1 else 0) - (if k = j then 1 else 0)

/-- Every pair of sites passes at radius `2/7`, including both orientations. -/
theorem all_dipoles_pass : ∀ i j : Fin 3,
    |dipole i j ⬝ᵥ source| ≤ allowance (dipole i j) (2/7) +
      allowance (dipole i j ᵥ* stencil.val) (2/7) := by decide +kernel

def probe : Fin 3 → ℚ := ![-1/2, 1, -1/2]

/-- A three-site row rejects the same radii even for just one pair. -/
theorem mixed_row_rejects : ¬ EndpointFits stencil source (2/7) (2/7) := by
  intro h
  have hm : ZeroMass probe := by unfold ZeroMass; decide +kernel
  have hbound := endpoint_test hm h
  exact (by decide +kernel : ¬ (|probe ⬝ᵥ source| ≤
    allowance probe (2/7) + allowance (probe ᵥ* stencil.val) (2/7))) hbound

end SingleStep

namespace EndpointPins

/-- Each interior row takes its value from its adjacent wall. Both wall rows
are fixed and the supplied source vanishes at both walls. -/
def stencil : Matrix.rowStochastic ℚ (Fin 4) :=
  ⟨!![1,0,0,0; 1,0,0,0; 0,0,0,1; 0,0,0,1], Matrix.mem_rowStochastic_iff_sum.mpr (by decide +kernel)⟩

def source : Fin 4 → ℚ := ![0, 1/2, -1/2, 0]

theorem unpinned_fits : EndpointFits stencil source (1/2) (1/2) := by
  refine ⟨![0, 0, 1/2, 1/2], ?_, ?_⟩ <;> unfold OscLE <;> decide +kernel

/-- Prescribing both wall values changes the feasible class, even when the
transport fixes those walls and the source is zero there. -/
theorem both_pins_exclude (x : Fin 4 → ℚ) (hl : x 0 = 0) (hr : x 3 = 0) :
    ¬ OscLE (stencil.val *ᵥ x + source) (1/2) := by
  intro h
  have bad := h 1 2
  norm_num [stencil, source, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hl, hr] at bad
  change 0 ≤ x 3 + -(1/2 : ℚ) at bad
  rw [hr] at bad
  norm_num at bad

end EndpointPins

end Navier.TransportedCorrectors.Corrector
