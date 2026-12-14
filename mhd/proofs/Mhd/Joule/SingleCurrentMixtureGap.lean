import Mhd.Joule.SingleCurrentEvidence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-current and mixture heat on three parallel paths

Each path is oriented from junction `a` through its middle vertex to junction `b`.
Resistances and duration are one. Each endpoint receives half of its edge's heat.
-/

namespace Mhd.SingleCurrentMixtureGap

open scoped BigOperators

inductive Owner where
  | a
  | middle (path : Fin 3)
  | b
  deriving DecidableEq, Fintype

/-- The second coordinate is `false` on the first edge and `true` on the second. -/
abbrev Edge := Fin 3 × Bool

abbrev EdgeCurrent := Edge → ℝ
abbrev PathCurrent := Fin 3 → ℝ
abbrev OwnerHeat := Owner → ℝ

/-- Each face deposits equal halves at its charge endpoints. -/
noncomputable def faces (e : Edge) : SingleCurrentEvidence.Face Owner Owner :=
  let tail : Owner := if e.2 then .middle e.1 else .a
  let head : Owner := if e.2 then .b else .middle e.1
  { tail := tail, head := head, tailOwner := tail, headOwner := head
    tailShare := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
    resistance := ⟨1, by norm_num⟩ }

/-- Charge incidence uses inflow minus outflow at each vertex. -/
def charge (i : EdgeCurrent) : Owner → ℝ
  | .a => -(∑ p : Fin 3, i (p, false))
  | .middle p => i (p, false) - i (p, true)
  | .b => ∑ p : Fin 3, i (p, true)

def Conserved (i : EdgeCurrent) : Prop := ∀ v, charge i v = 0

noncomputable def ownerHeat (i : EdgeCurrent) : OwnerHeat
  | .a => (∑ p : Fin 3, (i (p, false)) ^ 2) / 2
  | .middle p => ((i (p, false)) ^ 2 + (i (p, true)) ^ 2) / 2
  | .b => (∑ p : Fin 3, (i (p, true)) ^ 2) / 2

theorem charge_eq_netInflow (i : EdgeCurrent) :
    charge i = SingleCurrentEvidence.netInflow faces i := by
  funext v
  cases v <;>
    simp [charge, SingleCurrentEvidence.netInflow, faces, Fintype.sum_prod_type, Fintype.univ_bool,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

theorem ownerHeat_eq_evidence (i : EdgeCurrent) :
    ownerHeat i = SingleCurrentEvidence.ownerHeat faces 1 i := by
  funext v
  have half : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  cases v <;>
    simp [ownerHeat, SingleCurrentEvidence.ownerHeat, SingleCurrentEvidence.Face.weight, faces,
      Fintype.sum_prod_type, Fintype.univ_bool, half, Finset.sum_add_distrib, Finset.mul_sum,
      div_eq_mul_inv, mul_add, mul_comm, add_comm]

def edgeCurrent (x : PathCurrent) : EdgeCurrent := fun e => x e.1

noncomputable def pathHeat (x : PathCurrent) : OwnerHeat
  | .middle p => (x p) ^ 2
  | .a | .b => (∑ p : Fin 3, (x p) ^ 2) / 2

/-- Conservation copies each path current to both edges and constrains their sum. -/
theorem conserved_iff_pathCurrent (i : EdgeCurrent) :
    Conserved i ↔ ∃ x : PathCurrent, (∑ p, x p) = 0 ∧ i = edgeCurrent x := by
  constructor
  · intro hi
    refine ⟨fun p => i (p, false), neg_eq_zero.mp (hi .a), ?_⟩
    funext e
    obtain ⟨p, endOfPath⟩ := e
    cases endOfPath
    · rfl
    · exact (sub_eq_zero.mp (hi (.middle p))).symm
  · rintro ⟨x, hx, rfl⟩ v
    cases v <;> simp [charge, edgeCurrent, hx]

theorem ownerHeat_edgeCurrent (x : PathCurrent) : ownerHeat (edgeCurrent x) = pathHeat x := by
  funext v
  cases v with
  | a | b => rfl
  | middle p =>
    simp only [ownerHeat, edgeCurrent, pathHeat]
    ring

def SingleRealizes (h : OwnerHeat) : Prop := ∃ i : EdgeCurrent, Conserved i ∧ ownerHeat i = h

theorem singleRealizes_iff_pathHeat (h : OwnerHeat) :
    SingleRealizes h ↔ ∃ x : PathCurrent, (∑ p, x p) = 0 ∧ pathHeat x = h := by
  constructor
  · rintro ⟨i, hi, hh⟩
    obtain ⟨x, hx, rfl⟩ := (conserved_iff_pathCurrent i).mp hi
    exact ⟨x, hx, (ownerHeat_edgeCurrent x).symm.trans hh⟩
  · rintro ⟨x, hx, hh⟩
    exact ⟨edgeCurrent x, (conserved_iff_pathCurrent _).mpr ⟨x, hx, rfl⟩,
      (ownerHeat_edgeCurrent x).trans hh⟩

private theorem squares_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x y z : ℝ, x + y + z = 0 ∧ x ^ 2 = a ∧ y ^ 2 = b ∧ z ^ 2 = c) ↔
      (c - a - b) ^ 2 = 4 * a * b := by
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    rw [show z = -(x + y) by linarith]
    ring
  · intro h
    let u := Real.sqrt a
    let v := Real.sqrt b
    have hu : u ^ 2 = a := Real.sq_sqrt ha
    have hv : v ^ 2 = b := Real.sq_sqrt hb
    have hs : (c - a - b) ^ 2 = (2 * u * v) ^ 2 := by
      rw [h, ← hu, ← hv]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hplus | hminus
    · refine ⟨u, v, -(u + v), by ring, hu, hv, ?_⟩
      calc
        (-(u + v)) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by ring
        _ = c := by
          rw [hu, hv]
          linarith only [hplus]
    · refine ⟨u, -v, -(u - v), by ring, hu, by simpa only [neg_sq] using hv, ?_⟩
      calc
        (-(u - v)) ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v := by ring
        _ = c := by
          rw [hu, hv]
          linarith only [hminus]

/-- The polynomial middle-heat criterion includes zero heats. -/
theorem singleRealizes_iff_middle_heats (h : OwnerHeat) :
    SingleRealizes h ↔
      (∀ p, 0 ≤ h (.middle p)) ∧
      h .a = (∑ p, h (.middle p)) / 2 ∧
      h .b = (∑ p, h (.middle p)) / 2 ∧
      (h (.middle 2) - h (.middle 0) - h (.middle 1)) ^ 2 =
        4 * h (.middle 0) * h (.middle 1) := by
  rw [singleRealizes_iff_pathHeat]
  constructor
  · rintro ⟨x, hx, hh⟩
    have middle (p : Fin 3) : (x p) ^ 2 = h (.middle p) := congr_fun hh (.middle p)
    have nonneg (p : Fin 3) : 0 ≤ h (.middle p) := middle p ▸ sq_nonneg _
    have total : (∑ p, (x p) ^ 2) / 2 = (∑ p, h (.middle p)) / 2 := by
      simp only [middle]
    refine ⟨nonneg, (congr_fun hh .a).symm.trans total, (congr_fun hh .b).symm.trans total, ?_⟩
    exact (squares_iff (nonneg 0) (nonneg 1)).mp
      ⟨x 0, x 1, x 2, by simpa only [Fin.sum_univ_three] using hx, middle 0, middle 1, middle 2⟩
  · rintro ⟨nonneg, ha, hb, hp⟩
    obtain ⟨u, v, w, hsum, hu, hv, hw⟩ := (squares_iff (nonneg 0) (nonneg 1)).mpr hp
    let x : PathCurrent := ![u, v, w]
    have middle (p : Fin 3) : (x p) ^ 2 = h (.middle p) := by
      fin_cases p
      · exact hu
      · exact hv
      · exact hw
    refine ⟨x, ?_, funext fun owner => ?_⟩
    · rwa [Fin.sum_univ_three]
    · cases owner with
      | a => simpa only [pathHeat, middle] using ha.symm
      | b => simpa only [pathHeat, middle] using hb.symm
      | middle p => exact middle p

noncomputable def target : OwnerHeat
  | .middle _ => 1
  | .a | .b => 3 / 2

theorem target_not_single : ¬ SingleRealizes target := by
  intro h
  have polynomial := ((singleRealizes_iff_middle_heats target).mp h).2.2.2
  norm_num [target] at polynomial

noncomputable def weightedHeat {n : ℕ} (i : Fin n → EdgeCurrent) (w : Fin n → ℝ) : OwnerHeat :=
  ∑ k, w k • ownerHeat (i k)

/-- A finite nonnegative weighted sum of heats from conserved currents. -/
def MixtureRealizes (h : OwnerHeat) : Prop :=
  ∃ (n : ℕ) (i : Fin n → EdgeCurrent) (w : Fin n → ℝ),
    (∀ k, Conserved (i k)) ∧ (∀ k, 0 ≤ w k) ∧ weightedHeat i w = h

noncomputable def mixtureCurrent (k : Fin 3) : EdgeCurrent :=
  edgeCurrent (![![1, -1, 0], ![1, 0, -1], ![0, 1, -1]] k)

theorem mixtureCurrent_conserved (k : Fin 3) : Conserved (mixtureCurrent k) := by
  apply (conserved_iff_pathCurrent _).mpr
  refine ⟨_, ?_, rfl⟩
  fin_cases k <;> norm_num [mixtureCurrent, Fin.sum_univ_three, Matrix.cons_val_two]

theorem mixture_heat_eq_target : weightedHeat mixtureCurrent (fun _ => 1 / 2) = target := by
  funext owner
  simp only [weightedHeat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mixtureCurrent,
    ownerHeat_edgeCurrent]
  cases owner with
  | a | b => norm_num [target, pathHeat, Fin.sum_univ_three, Matrix.cons_val_two]
  | middle p =>
    fin_cases p <;> norm_num [target, pathHeat, Fin.sum_univ_three, Matrix.cons_val_two]

theorem target_mixture_realizes : MixtureRealizes target :=
  ⟨3, mixtureCurrent, fun _ => 1 / 2, mixtureCurrent_conserved, fun _ => by norm_num,
    mixture_heat_eq_target⟩

/-- A linear functional nonnegative on all single-current heats stays nonnegative on a mixture. -/
theorem MixtureRealizes.linear_nonneg {h : OwnerHeat} (hm : MixtureRealizes h)
    (score : OwnerHeat →ₗ[ℝ] ℝ)
    (nonneg : ∀ i : EdgeCurrent, Conserved i → 0 ≤ score (ownerHeat i)) : 0 ≤ score h := by
  obtain ⟨n, i, w, hi, hw, rfl⟩ := hm
  rw [weightedHeat, map_sum]
  apply Finset.sum_nonneg
  intro k _
  simpa only [map_smul, smul_eq_mul] using mul_nonneg (hw k) (nonneg (i k) (hi k))

private theorem abs_eq_add_abs_of_zero_sum {x y z : ℝ} (h : x + y + z = 0) :
    |x| = |y| + |z| ∨ |y| = |x| + |z| ∨ |z| = |x| + |y| := by
  rcases le_total x 0 with hx | hx <;>
    rcases le_total y 0 with hy | hy <;>
    rcases le_total z 0 with hz | hz <;>
    simp only [abs_of_nonpos, abs_of_nonneg, *] <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl (by linarith))
    | exact Or.inr (Or.inr (by linarith))

/-- A radius that covers all three middle heats is already at least `3/5`. -/
theorem middle_error_lower (x : PathCurrent) (hx : (∑ p, x p) = 0) {ε : ℝ}
    (bounded : ∀ p, |(x p) ^ 2 - 1| ≤ ε) : 3 / 5 ≤ ε := by
  by_contra! small
  let m := Real.sqrt (1 - ε)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm_sq : m ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have lower (p : Fin 3) : m ≤ |x p| := by
    have hs : m ^ 2 ≤ (x p) ^ 2 := by linarith only [hm_sq, (abs_le.mp (bounded p)).1]
    simpa only [abs_of_nonneg hm] using sq_le_sq.mp hs
  have upper (p : Fin 3) : (x p) ^ 2 ≤ 1 + ε := by
    linarith only [(abs_le.mp (bounded p)).2]
  have impossible (p q r : Fin 3) (h : |x p| = |x q| + |x r|) : False := by
    have twice : 2 * m ≤ |x p| := by linarith only [lower q, lower r, h]
    have hs : (2 * m) ^ 2 ≤ (x p) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (by norm_num) hm)])
    rw [mul_pow, hm_sq] at hs
    linarith only [upper p, hs, small]
  rw [Fin.sum_univ_three] at hx
  rcases abs_eq_add_abs_of_zero_sum hx with h | h | h
  · exact impossible 0 1 2 h
  · exact impossible 1 0 2 h
  · exact impossible 2 0 1 h

theorem singleCurrent_error_lower (i : EdgeCurrent) (hi : Conserved i) :
    3 / 5 ≤ ‖ownerHeat i - target‖ := by
  obtain ⟨x, hx, rfl⟩ := (conserved_iff_pathCurrent i).mp hi
  rw [ownerHeat_edgeCurrent]
  apply middle_error_lower x hx
  intro p
  simpa only [Pi.sub_apply, pathHeat, target, Real.norm_eq_abs] using
    norm_le_pi_norm (pathHeat x - target) (.middle p)

/-- Two equal forward path currents and one reverse current of twice their magnitude. -/
noncomputable def sharpWitness : EdgeCurrent :=
  let t := Real.sqrt (2 / 5)
  edgeCurrent ![t, t, -2 * t]

theorem sharpWitness_conserved : Conserved sharpWitness := by
  refine (conserved_iff_pathCurrent _).mpr ⟨_, ?_, rfl⟩
  rw [Fin.sum_univ_three]
  let t := Real.sqrt (2 / 5)
  change t + t + -2 * t = 0
  ring

theorem sharpWitness_heat :
    ownerHeat sharpWitness = fun
      | .middle p => (![2 / 5, 2 / 5, 8 / 5] : PathCurrent) p
      | .a | .b => 6 / 5 := by
  rw [sharpWitness, ownerHeat_edgeCurrent]
  let t := Real.sqrt (2 / 5)
  have ht : t ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hlast : (-2 * t) ^ 2 = 8 / 5 := by
    rw [mul_pow, ht]
    norm_num
  have hjunction : (t ^ 2 + t ^ 2 + (-2 * t) ^ 2) / 2 = 6 / 5 := by
    rw [ht, hlast]
    norm_num
  funext owner
  cases owner with
  | a | b =>
    rw [pathHeat, Fin.sum_univ_three]
    exact hjunction
  | middle p =>
    fin_cases p
    · exact ht
    · exact ht
    · exact hlast

theorem sharpWitness_error : ‖ownerHeat sharpWitness - target‖ = 3 / 5 := by
  refine le_antisymm ?_ (singleCurrent_error_lower _ sharpWitness_conserved)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun owner => ?_
  rw [Pi.sub_apply, sharpWitness_heat, Real.norm_eq_abs]
  cases owner with
  | a | b => norm_num [target, abs_of_nonpos]
  | middle p => fin_cases p <;> norm_num [target, Matrix.cons_val_two, abs_of_nonpos, abs_of_nonneg]

theorem minimum_owner_error :
    IsLeast {e : ℝ | ∃ i : EdgeCurrent, Conserved i ∧ ‖ownerHeat i - target‖ = e} (3 / 5) := by
  refine ⟨⟨sharpWitness, sharpWitness_conserved, sharpWitness_error⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact singleCurrent_error_lower i hi

/-- info: 'Mhd.SingleCurrentMixtureGap.charge_eq_netInflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms charge_eq_netInflow

/-- info: 'Mhd.SingleCurrentMixtureGap.ownerHeat_eq_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ownerHeat_eq_evidence

/-- info: 'Mhd.SingleCurrentMixtureGap.conserved_iff_pathCurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conserved_iff_pathCurrent

/-- info: 'Mhd.SingleCurrentMixtureGap.singleRealizes_iff_middle_heats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleRealizes_iff_middle_heats

/-- info: 'Mhd.SingleCurrentMixtureGap.target_not_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_not_single

/-- info: 'Mhd.SingleCurrentMixtureGap.target_mixture_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_mixture_realizes

/-- info: 'Mhd.SingleCurrentMixtureGap.MixtureRealizes.linear_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MixtureRealizes.linear_nonneg

/-- info: 'Mhd.SingleCurrentMixtureGap.middle_error_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms middle_error_lower

/-- info: 'Mhd.SingleCurrentMixtureGap.sharpWitness_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharpWitness_heat

/-- info: 'Mhd.SingleCurrentMixtureGap.minimum_owner_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimum_owner_error

end Mhd.SingleCurrentMixtureGap
