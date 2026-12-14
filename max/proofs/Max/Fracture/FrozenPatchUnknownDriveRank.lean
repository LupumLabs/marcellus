import Max.Fracture.FrozenPatchReachableSummary
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin

/-! # Unknown signed drives of a frozen parallel patch

Finite candidates can have different face counts and repeat a drive. The union
of their drive sets gives one Vandermonde system for the aggregate conductances.
For at most `m` unknown drives, the sharp uniform measurement count is `2*m`
moments starting at order zero.

On `2*m` increasing rational nodes, alternating Lagrange weights give two
positive `m`-atom candidates. Their moment difference at degree `2*m` is the sum
of the nodes. On the interior unit grid this yields an exact nonzero gap in the
next zero-drop heat for every insufficient capture horizon.
-/

namespace Max.FrozenPatchUnknownDriveRank

open scoped BigOperators
open FrozenPatchReachableSummary
set_option autoImplicit false

section Identification

variable {K ι κ : Type*} [DecidableEq K] [Fintype ι] [Fintype κ]

/-- The candidate's distinct oriented drive values, counting repeated faces once. -/
def driveSet (e : ι → K) : Finset K := Finset.univ.image e

theorem mem_driveSet (e : ι → K) (i : ι) : e i ∈ driveSet e :=
  Finset.mem_image_of_mem e (Finset.mem_univ i)

variable [Field K]

/-- Total conductance assigned to a drive value. An absent value has total zero. -/
def massAt (e w : ι → K) (x : K) : K := ∑ i, if e i = x then w i else 0

private theorem massAt_of_absent (e w : ι → K) {x : K} (hx : x ∉ driveSet e) :
    massAt e w x = 0 := by
  have absent (i : ι) : e i ≠ x := fun eq => hx (eq ▸ mem_driveSet e i)
  simp [massAt, absent]

private theorem sum_massAt (e w : ι → K) (s : Finset K) (he : ∀ i, e i ∈ s) (k : ℕ) :
    ∑ x ∈ s, massAt e w x * x ^ k = ∑ i, w i * (e i) ^ k := by
  simp only [massAt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul, he i]

/-- On the actual union of the two candidate supports, its first `card` moments
identify every aggregate weight. The field may be rational or real, and the two
face lists may contain repeats, use different orders, or have different lengths. -/
theorem identify_on_union (e w : ι → K) (f u : κ → K)
    (observed : ∀ k < (driveSet e ∪ driveSet f).card,
      ∑ i, w i * (e i) ^ k = ∑ j, u j * (f j) ^ k) :
    massAt e w = massAt f u := by
  let s := driveSet e ∪ driveSet f
  let E := (Fintype.equivFin s).symm
  let x (i : Fin (Fintype.card s)) : K := (E i : s).val
  let d (a : K) := massAt e w a - massAt f u a
  have inj : Function.Injective x := Subtype.val_injective.comp E.injective
  have moments (k : ℕ) (hk : k < s.card) : ∑ a ∈ s, d a * a ^ k = 0 := by
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    rw [sum_massAt e w s (fun i => Finset.mem_union_left _ (mem_driveSet e i)),
        sum_massAt f u s (fun i => Finset.mem_union_right _ (mem_driveSet f i))]
    exact sub_eq_zero.mpr (observed k hk)
  have null : (fun i => d (x i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro j
    change ∑ i, (fun a : s => d a * (a : K) ^ (j : ℕ)) (E i) = 0
    rw [E.sum_comp (fun a : s => d a * (a : K) ^ (j : ℕ)),
      Finset.sum_coe_sort s (fun a => d a * a ^ (j : ℕ))]
    exact moments j (by simpa using j.isLt)
  funext a
  by_cases ha : a ∈ s
  · obtain ⟨i, hi⟩ := E.surjective ⟨a, ha⟩
    have same : x i = a := congrArg Subtype.val hi
    exact sub_eq_zero.mp (by simpa only [same, Pi.zero_apply, d] using congrFun null i)
  · have he : a ∉ driveSet e := fun ha' => ha (Finset.mem_union_left _ ha')
    have hf : a ∉ driveSet f := fun ha' => ha (Finset.mem_union_right _ ha')
    rw [massAt_of_absent e w he, massAt_of_absent f u hf]

/-- At most `m` unknown distinct signed locations on each side require only orders
`k < 2*m` (ending at `2*m-1` when `0 < m`). Each candidate supplies its own support. -/
theorem identify_of_moments {m : ℕ} (e w : ι → K) (f u : κ → K)
    (he : (driveSet e).card ≤ m) (hf : (driveSet f).card ≤ m)
    (observed : ∀ k < 2*m, ∑ i, w i * (e i) ^ k = ∑ j, u j * (f j) ^ k) :
    massAt e w = massAt f u := by
  apply identify_on_union
  intro k hk
  have := Finset.card_union_le (driveSet e) (driveSet f)
  exact observed k (by omega)

theorem all_moments_of_massAt (e w : ι → K) (f u : κ → K) (same : massAt e w = massAt f u)
    (k : ℕ) : ∑ i, w i * (e i) ^ k = ∑ j, u j * (f j) ^ k := by
  let s := driveSet e ∪ driveSet f
  rw [← sum_massAt e w s (fun i => Finset.mem_union_left _ (mem_driveSet e i)),
      ← sum_massAt f u s (fun i => Finset.mem_union_right _ (mem_driveSet f i)), same]

/-- For positive weights the unknown drive set itself can be read from aggregate
mass, even when several faces share a signed drive. -/
theorem massAt_pos_iff [LinearOrder K] [IsStrictOrderedRing K]
    (e w : ι → K) (pos : ∀ i, 0 < w i) (x : K) : 0 < massAt e w x ↔ x ∈ driveSet e := by
  constructor
  · intro h
    by_contra absent
    rw [massAt_of_absent e w absent] at h
    exact h.false
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have weight_nonneg (j : ι) : 0 ≤ (if e j = e i then w j else 0) := by
      split <;> first | exact (pos j).le | exact le_rfl
    exact Finset.sum_pos' (fun j _ => weight_nonneg j) ⟨i, Finset.mem_univ i, by simpa using pos i⟩

theorem driveSet_eq_of_massAt [LinearOrder K] [IsStrictOrderedRing K]
    (e w : ι → K) (f u : κ → K) (pw : ∀ i, 0 < w i) (pu : ∀ i, 0 < u i)
    (same : massAt e w = massAt f u) : driveSet e = driveSet f := by
  ext x
  rw [← massAt_pos_iff e w pw, ← massAt_pos_iff f u pu, same]

end Identification

/-- At the uniform capture horizon, the complete reading history identifies aggregate mass. -/
theorem through_identifies {ι κ : Type*} [Fintype ι] [Fintype κ] {m r : ℕ}
    (e g : ι → ℚ) (f u : κ → ℚ) (he : (driveSet e).card ≤ m) (hf : (driveSet f).card ≤ m)
    (enough : m ≤ r + 1) : Through e g f u r ↔ massAt e g = massAt f u := by
  constructor
  · intro obs
    apply identify_of_moments e g f u he hf
    intro k hk
    exact (through_iff_moments ..).mp obs k (by omega)
  · intro same
    exact (through_iff_moments ..).mpr (fun k _ => all_moments_of_massAt e g f u same k)

theorem all_future_of_history {ι κ : Type*} [Fintype ι] [Fintype κ] {m r : ℕ}
    (e g : ι → ℚ) (f u : κ → ℚ) (he : (driveSet e).card ≤ m) (hf : (driveSet f).card ≤ m)
    (enough : m ≤ r+1) (observed : Through e g f u r) (t : ℕ) : Through e g f u t := by
  have same := (through_identifies e g f u he hf enough).mp observed
  exact (through_iff_moments ..).mpr (fun k _ => all_moments_of_massAt e g f u same k)

section Weights

open Polynomial

/-- The signed Lagrange weights extract the highest coefficient of a polynomial
of degree less than the number of nodes. -/
theorem nodal_moment {n k : ℕ} (x : Fin n → ℚ) (hx : Function.Injective x) (hk : k < n) :
    moment x (Lagrange.nodalWeight Finset.univ x) k = if n-1 = k then 1 else 0 := by
  have deg : ((X : ℚ[X]) ^ k).degree < (Finset.univ : Finset (Fin n)).card := by
    simpa only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_lt] using hk
  have coeff := Lagrange.coeff_eq_sum hx.injOn deg
  simpa only [moment, Lagrange.nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm,
    Finset.card_univ, Fintype.card_fin, coeff_X_pow, eval_pow, eval_X] using coeff.symm

/-- For the first degree above the interpolation space, the signed moment is the
sum of the nodes. This is the coefficient that enters the next zero-drop heat. -/
theorem nodal_moment_next {n : ℕ} (hn : 0 < n) (x : Fin n → ℚ) (hx : Function.Injective x) :
    moment x (Lagrange.nodalWeight Finset.univ x) n = ∑ i, x i := by
  let s : Finset (Fin n) := Finset.univ
  let P := (X : ℚ[X]) ^ n - Lagrange.nodal s x
  have card : s.card = n := by simp [s]
  have deg : P.degree < s.card := by
    have drop : P.degree < ((X : ℚ[X]) ^ n).degree :=
      degree_sub_lt (by simp [Lagrange.degree_nodal, card]) (pow_ne_zero _ X_ne_zero)
        ((monic_X_pow _).trans (Lagrange.nodal_monic (s := s) (v := x)).symm)
    simpa only [card, degree_X_pow] using drop
  have values (i : Fin n) : P.eval (x i) = x i ^ n := by
    simp only [P, eval_sub, eval_pow, eval_X, Lagrange.eval_nodal_at_node (Finset.mem_univ i),
      sub_zero, s]
  have nextCoeff := prod_X_sub_C_coeff_card_pred s x (by rwa [card])
  have coeff : P.coeff (s.card - 1) = ∑ i, x i := by
    rw [show P = (X : ℚ[X]) ^ n - ∏ i ∈ s, (X - C (x i)) from rfl, coeff_sub,
      coeff_X_pow, if_neg (by omega : s.card - 1 ≠ n), nextCoeff]
    simp [s]
  have interp := Lagrange.coeff_eq_sum hx.injOn deg
  rw [coeff] at interp
  simpa only [values, s, moment, div_eq_mul_inv, mul_comm, Lagrange.nodalWeight,
    Finset.prod_inv_distrib] using interp.symm

private theorem denominator_sign {n : ℕ} (x : Fin n → ℚ) (inc : StrictMono x) (i : Fin n) :
    ∃ a : ℚ, 0 < a ∧ (∏ j ∈ Finset.univ.erase i, (x i - x j)) =
      (-1 : ℚ) ^ (n-1-(i : ℕ)) * a := by
  let lo := ∏ j ∈ Finset.Iio i, (x i - x j)
  let hi := ∏ j ∈ Finset.Ioi i, (x j - x i)
  have hlo : 0 < lo := Finset.prod_pos (fun j hj => sub_pos.mpr (inc (Finset.mem_Iio.mp hj)))
  have hhi : 0 < hi := Finset.prod_pos (fun j hj => sub_pos.mpr (inc (Finset.mem_Ioi.mp hj)))
  have split : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Ioi, Finset.mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') (fun h => h.ne)⟩
  have upper : ∏ j ∈ Finset.Ioi i, (x i - x j) = (-1 : ℚ) ^ (n-1-(i : ℕ)) * hi := by
    simpa only [neg_sub, Fin.card_Ioi, hi] using
      (Finset.prod_neg (s := Finset.Ioi i) (fun j => x j - x i))
  refine ⟨hi * lo, mul_pos hhi hlo, ?_⟩
  rw [split, Finset.prod_union (Finset.disjoint_Ioi_Iio i), upper, mul_assoc]

/-- Restrict the ordered node list to its even or odd indices. -/
def alternatingDrive {m : ℕ} (x : Fin (m*2) → ℚ) (p : Fin 2) (i : Fin m) : ℚ :=
  x (finProdFinEquiv (i, p))

/-- Magnitudes of the signed interpolation weights on the chosen parity. -/
def alternatingWeight {m : ℕ} (x : Fin (m*2) → ℚ) (p : Fin 2) (i : Fin m) : ℚ :=
  |Lagrange.nodalWeight Finset.univ x (finProdFinEquiv (i, p))|

theorem alternating_drive_eq_iff {m : ℕ} (x : Fin (m*2) → ℚ) (hx : Function.Injective x)
    (i j : Fin m) (p q : Fin 2) :
    alternatingDrive x p i = alternatingDrive x q j ↔ i = j ∧ p = q := by
  simp only [alternatingDrive, hx.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

theorem alternating_drive_card {m : ℕ} (x : Fin (m*2) → ℚ) (hx : Function.Injective x)
    (p : Fin 2) : (driveSet (alternatingDrive x p)).card = m := by
  have inj : Function.Injective (alternatingDrive x p) := fun i j eq =>
    ((alternating_drive_eq_iff x hx i j p p).mp eq).1
  simp only [driveSet, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

theorem alternating_weight_pos {m : ℕ} (x : Fin (m*2) → ℚ) (hx : Function.Injective x)
    (p : Fin 2) (i : Fin m) : 0 < alternatingWeight x p i :=
  abs_pos.mpr (Lagrange.nodalWeight_ne_zero hx.injOn (Finset.mem_univ _))

private theorem parity_signs {m : ℕ} (x : Fin (m*2) → ℚ) (inc : StrictMono x) (i : Fin m) :
    0 < Lagrange.nodalWeight Finset.univ x (finProdFinEquiv (i, (1 : Fin 2))) ∧
    Lagrange.nodalWeight Finset.univ x (finProdFinEquiv (i, (0 : Fin 2))) < 0 := by
  have even : Even (m*2-1-(finProdFinEquiv (i, (1 : Fin 2))).val) := by
    refine ⟨m-1-i, ?_⟩
    change m*2-1-(1+2*i.val) = _
    omega
  have odd : Odd (m*2-1-(finProdFinEquiv (i, (0 : Fin 2))).val) := by
    refine ⟨m-1-i, ?_⟩
    change m*2-1-(0+2*i.val) = _
    omega
  constructor
  · obtain ⟨a, ha, den⟩ := denominator_sign x inc (finProdFinEquiv (i, (1 : Fin 2)))
    rw [Lagrange.nodalWeight, Finset.prod_inv_distrib, inv_pos, den, even.neg_one_pow, one_mul]
    exact ha
  · obtain ⟨a, ha, den⟩ := denominator_sign x inc (finProdFinEquiv (i, (0 : Fin 2)))
    rw [Lagrange.nodalWeight, Finset.prod_inv_distrib, inv_lt_zero, den, odd.neg_one_pow, neg_one_mul]
    exact neg_neg_of_pos ha

/-- The odd-indexed and even-indexed nodes carry the positive and negative parts
of the interpolation formula, with exactly `m` strictly positive weights each. -/
theorem alternating_moment_sub {m : ℕ} (x : Fin (m*2) → ℚ) (inc : StrictMono x) (k : ℕ) :
    moment (alternatingDrive x 1) (alternatingWeight x 1) k -
      moment (alternatingDrive x 0) (alternatingWeight x 0) k =
      moment x (Lagrange.nodalWeight Finset.univ x) k := by
  let term (i : Fin (m*2)) := Lagrange.nodalWeight Finset.univ x i * x i ^ k
  change (∑ i, _) - (∑ i, _) = ∑ i, term i
  rw [← Finset.sum_sub_distrib, ← finProdFinEquiv.sum_comp term, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp only [alternatingDrive, alternatingWeight, term, abs_of_pos (parity_signs x inc i).1,
    abs_of_neg (parity_signs x inc i).2]
  ring

end Weights

/-- Transport only needs the lower moments of matching parity. A zero-drop heat uses
the transported second moment, so each retained exponent in that row is even. -/
theorem first_unmatched_parity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e g : ι → ℚ) (f u : κ → ℚ) (n k : ℕ)
    (lower : ∀ j < n, moment e g (k+2*j) = moment f u (k+2*j)) :
    moment e (evolve e g n) k - moment f (evolve f u n) k =
      (-1/2 : ℚ)^n * (moment e g (k+2*n) - moment f u (k+2*n)) := by
  induction n generalizing g u with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve, evolve, ih (step e g) (step f u) (by
      intro j hj
      rw [moment_step, moment_step, lower j (by omega),
        show k+2*j+2 = k+2*(j+1) by omega, lower (j+1) (by omega)])]
    rw [moment_step, moment_step, lower n (by omega), show k+2*(n+1) = k+2*n+2 by omega,
      pow_succ]
    ring

section Sharpness

/-- The two candidates have positive weights on interleaved rational nodes. They match through order
`2*m-2`, differ by one at `2*m-1`, and differ by the node sum at `2*m`. -/
theorem alternating_moment_frontier {m : ℕ} (hm : 0 < m)
    (x : Fin (m*2) → ℚ) (inc : StrictMono x) :
    (∀ k < 2*m-1,
      moment (alternatingDrive x 1) (alternatingWeight x 1) k =
      moment (alternatingDrive x 0) (alternatingWeight x 0) k) ∧
    moment (alternatingDrive x 1) (alternatingWeight x 1) (2*m-1) -
      moment (alternatingDrive x 0) (alternatingWeight x 0) (2*m-1) = 1 ∧
    moment (alternatingDrive x 1) (alternatingWeight x 1) (2*m) -
      moment (alternatingDrive x 0) (alternatingWeight x 0) (2*m) = ∑ i, x i := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [← sub_eq_zero, alternating_moment_sub x inc, nodal_moment x inc.injective (by omega),
      if_neg (by omega)]
  · rw [alternating_moment_sub x inc, nodal_moment x inc.injective (by omega), if_pos (by omega)]
  · rw [alternating_moment_sub x inc, Nat.mul_comm 2 m, nodal_moment_next (by omega) x inc.injective]

/-- At capture `r` each alternating candidate has exactly `r+2` drives
and positive initial weights. The next zero-drop heat depends on the *even* gap of order `2*r+4`. -/
theorem alternating_prefix_and_heat (r : ℕ) (x : Fin ((r+2)*2) → ℚ) (inc : StrictMono x) :
    Through (alternatingDrive x 1) (alternatingWeight x 1)
      (alternatingDrive x 0) (alternatingWeight x 0) r ∧
    (read (alternatingDrive x 1) (evolve (alternatingDrive x 1) (alternatingWeight x 1) (r+1)) 0).heat -
      (read (alternatingDrive x 0) (evolve (alternatingDrive x 0) (alternatingWeight x 0) (r+1)) 0).heat =
      (-1/2 : ℚ)^(r+1) * ∑ i, x i := by
  obtain ⟨low, _, next⟩ := alternating_moment_frontier (by omega) x inc
  refine ⟨(through_iff_moments ..).mpr (fun k hk => low k (by omega)), ?_⟩
  have gap := first_unmatched_parity (alternatingDrive x 1) (alternatingWeight x 1)
    (alternatingDrive x 0) (alternatingWeight x 0) (r+1) 2 (fun j hj => low _ (by omega))
  rw [show 2+2*(r+1) = 2*(r+2) by omega, next] at gap
  simpa only [FrozenPatchReachableSummary.read, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using gap

/-- Equally spaced interior rational nodes. -/
def unitGrid (n : ℕ) (i : Fin n) : ℚ := ((i : ℚ) + 1) / ((n : ℚ) + 1)

theorem unitGrid_strictMono (n : ℕ) : StrictMono (unitGrid n) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℚ)+1)).mpr
  exact_mod_cast Nat.add_lt_add_right (show i.val < j.val from hij) 1

theorem unitGrid_bounds {n : ℕ} (i : Fin n) : 0 < unitGrid n i ∧ unitGrid n i < 1 := by
  have den : (0 : ℚ) < n+1 := by positivity
  constructor
  · exact div_pos (by positivity) den
  · apply (div_lt_one₀ den).mpr
    exact_mod_cast Nat.add_lt_add_right i.isLt 1

/-- Reflection of the grid pairs nodes whose sum is exactly one. -/
theorem unitGrid_sum (n : ℕ) : ∑ i, unitGrid n i = (n : ℚ) / 2 := by
  have pair (i : Fin n) : unitGrid n (Fin.rev i) + unitGrid n i = 1 := by
    have natSum : (Fin.rev i).val + i.val + 1 = n := by
      change n - (i.val+1) + i.val + 1 = n
      omega
    have sum : ((Fin.rev i).val : ℚ) + (i.val : ℚ) + 1 = (n : ℚ) := by exact_mod_cast natSum
    rw [unitGrid, unitGrid, ← add_div, div_eq_one_iff_eq (by positivity)]
    linarith
  have total := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => pair i)
  have sumRev : ∑ i : Fin n, unitGrid n (Fin.rev i) = ∑ i, unitGrid n i :=
    Equiv.sum_comp Fin.revPerm (unitGrid n)
  rw [Finset.sum_add_distrib, sumRev] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at total
  linarith

/-- The `m` grid nodes of the chosen parity. -/
abbrev gridDrive (m : ℕ) (p : Fin 2) := alternatingDrive (unitGrid (m*2)) p

/-- Positive conductances on the `m` grid nodes of the chosen parity. -/
abbrev gridWeight (m : ℕ) (p : Fin 2) := alternatingWeight (unitGrid (m*2)) p

theorem grid_admissible (m : ℕ) (p : Fin 2) :
    (driveSet (gridDrive m p)).card = m ∧
    (∀ i, 0 < gridDrive m p i ∧ gridDrive m p i < 1) ∧
    ∀ t i, 0 < evolve (gridDrive m p) (gridWeight m p) t i := by
  have loc (i : Fin m) := unitGrid_bounds (finProdFinEquiv (i, p))
  refine ⟨alternating_drive_card _ (unitGrid_strictMono _).injective p, loc, ?_⟩
  apply positive_evolve _ _ (alternating_weight_pos _ (unitGrid_strictMono _).injective p)
  intro i
  obtain ⟨lo, hi⟩ := loc i
  change (unitGrid _ (finProdFinEquiv (i,p))) ^ 2 < 2
  nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < 1 + unitGrid _ (finProdFinEquiv (i,p)) by linarith)]

theorem grid_disjoint (m : ℕ) : Disjoint (driveSet (gridDrive m 0)) (driveSet (gridDrive m 1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hy
  have both := (alternating_drive_eq_iff _ (unitGrid_strictMono _).injective j i 1 0).mp eq
  exact one_ne_zero both.2

/-- Explicit positive rational atoms, valid through every later update. Their
matching measured histories diverge at the next zero-drop heat by the displayed
nonzero rational. The alternating sign records which parity has the larger heat. -/
theorem grid_next_heat (r : ℕ) :
    Through (gridDrive (r+2) 1) (gridWeight (r+2) 1)
      (gridDrive (r+2) 0) (gridWeight (r+2) 0) r ∧
    (read (gridDrive (r+2) 1) (evolve (gridDrive (r+2) 1) (gridWeight (r+2) 1) (r+1)) 0).heat -
      (read (gridDrive (r+2) 0) (evolve (gridDrive (r+2) 0) (gridWeight (r+2) 0) (r+1)) 0).heat =
      (-1/2 : ℚ)^(r+1) * ((r : ℚ)+2) := by
  obtain ⟨history, gap⟩ := alternating_prefix_and_heat r _ (unitGrid_strictMono _)
  refine ⟨history, gap.trans ?_⟩
  rw [unitGrid_sum]
  push_cast
  ring

/-- A positive finite candidate on the signed unit interval. -/
def Admissible {ι : Type*} (e g : ι → ℚ) : Prop := ∀ i, 0 < g i ∧ e i ∈ Set.Icc (-1) 1

theorem grid_fits (m : ℕ) (p : Fin 2) : Admissible (gridDrive m p) (gridWeight m p) := by
  intro i
  obtain ⟨_, loc, pos⟩ := grid_admissible m p
  obtain ⟨lo, hi⟩ := loc i
  exact ⟨pos 0 i, by constructor <;> linarith⟩

/-- Sharp uniform moment count, including zero observations and the zero-atom case.
The two candidates may have different finite face counts. -/
theorem moments_determine_iff (m rows : ℕ) :
    (∀ {a b : ℕ} (e g : Fin a → ℚ) (f u : Fin b → ℚ),
      (driveSet e).card ≤ m → (driveSet f).card ≤ m → Admissible e g → Admissible f u →
      (∀ k < rows, moment e g k = moment f u k) → massAt e g = massAt f u) ↔ 2*m ≤ rows := by
  constructor
  · intro identify
    by_contra! short
    have hm : 0 < m := by omega
    obtain ⟨low, gap, _⟩ := alternating_moment_frontier hm _ (unitGrid_strictMono _)
    have count (p : Fin 2) : (driveSet (gridDrive m p)).card ≤ m := (grid_admissible m p).1.le
    have same := identify _ _ _ _ (count 1) (count 0) (grid_fits m 1) (grid_fits m 0)
      (fun k hk => low k (by omega))
    have eq : moment (gridDrive m 1) (gridWeight m 1) (2*m-1) =
        moment (gridDrive m 0) (gridWeight m 0) (2*m-1) :=
      all_moments_of_massAt _ _ _ _ same _
    exact zero_ne_one ((sub_eq_zero.mpr eq).symm.trans gap)
  · intro enough a b e g f u he hf _ _ obs
    exact identify_of_moments e g f u he hf (fun k hk => obs k (hk.trans_le enough))

/-- For the class with at most `m` unknown drives on the signed unit interval,
the next zero-drop heat is uniformly determined by capture `r` exactly when
`m ≤ r+1`. This includes the empty and one-atom boundary cases. -/
theorem next_heat_determined_iff (m r : ℕ) :
    (∀ {a b : ℕ} (e g : Fin a → ℚ) (f u : Fin b → ℚ),
      (driveSet e).card ≤ m → (driveSet f).card ≤ m →
      Admissible e g → Admissible f u →
      Through e g f u r →
      (read e (evolve e g (r+1)) 0).heat = (read f (evolve f u (r+1)) 0).heat) ↔ m ≤ r+1 := by
  constructor
  · intro forecast
    by_contra! small
    have enough : r+2 ≤ m := by omega
    have count (p : Fin 2) : (driveSet (gridDrive (r+2) p)).card ≤ m :=
      (grid_admissible (r+2) p).1.le.trans enough
    obtain ⟨history, gap⟩ := grid_next_heat r
    have same := forecast _ _ _ _ (count 1) (count 0) (grid_fits (r+2) 1) (grid_fits (r+2) 0) history
    rw [same, sub_self] at gap
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) gap.symm
  · intro enough a b e g f u he hf _ _ obs
    have future := all_future_of_history e g f u he hf enough obs (r+1)
    exact congrArg Reading.heat (future (r+1) le_rfl 0)

end Sharpness

end Max.FrozenPatchUnknownDriveRank
