import Navier.Analysis.ShearSchurStep
import Navier.Analysis.ShearStoragePivot

/-!
# Recursive conservative Schur certificate

The checker materializes the matrix once in elimination order. Removing a
pivot drops the first column of each remaining row. When the corresponding
pivot row entry vanishes the checker shares that entire row tail. Otherwise
it updates the row and subtracts its total error charge on the diagonal.
In a symmetric matrix evaluating both orientations charges each endpoint
once, including a single charge for a diagonal remainder.
-/

namespace Navier.Shear.Joint.Schur

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι]

private def cell (step : Step) (p x y z : ℤ) : Option (ℤ × ℤ) :=
  if y = 0 then some (z, 0) else step p x y z

private def update (step : Step) (p x : ℤ) :
    List ℤ → List ℤ → Option (List ℤ × ℤ)
  | [], [] => some ([], 0)
  | y :: ys, z :: zs => do
    let (w, e) ← cell step p x y z
    let (ws, cost) ← update step p x ys zs
    some (w :: ws, e + cost)
  | _, _ => none

private def charge (i : ι) (cost : ℤ) : List ι → List ℤ → Option (List ℤ)
  | [], [] => some []
  | j :: js, z :: zs => do
    let w := z - if i = j then cost else 0
    if i = j ∧ ¬ Fits w then none
    else some (w :: (← charge i cost js zs))
  | _, _ => none

private def row (step : Step) (p : ℤ) (ids : List ι) (v : List ℤ)
    (i : ι) (x : ℤ) (zs : List ℤ) : Option (List ℤ) := do
  if x = 0 then some zs
  else
    let (ws, cost) ← update step p x v zs
    charge i cost ids ws

private def block (step : Step) (p : ℤ) (ids : List ι) (v : List ℤ) :
    List ι → List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [], [] => some []
  | i :: is, x :: xs, (_ :: zs) :: rows => do
    let ws ← row step p ids v i x zs
    let rest ← block step p ids v is xs rows
    some (ws :: rest)
  | _, _, _ => none

private def run (step : Step) : List ι → List (List ℤ) → Bool
  | [], [] => true
  | _ :: ids, (p :: v) :: rows =>
    if 0 < p ∧ Fits p then
      match block step p ids v ids v rows with
      | some rest => run step ids rest
      | none => false
    else false
  | _, _ => false

/-- Test all pivots of the symmetric integer matrix in the specified order.
The caller proves symmetry and that the enumeration has no duplicates. -/
def check (step : Step) (ids : List ι) (entry : ι → ι → ℤ) : Bool :=
  run step ids (ids.map fun i => ids.map (entry i))

private def cost (p x y : ℤ) : ℤ := if (x*y).tmod p = 0 then 0 else 1

private def reduced (s : Finset ι) (p : ℤ) (v : ι → ℤ)
    (a : ι → ι → ℤ) (i j : ι) : ℤ :=
  a i j - (v i*v j).tdiv p - if i = j then ∑ k ∈ s, cost p (v i) (v k) else 0

private theorem update_eq {step : Step} (spec : Exact step) {p : ℤ} (hp : 0 < p)
    (x : ℤ) (v z : ι → ℤ) (ids : List ι) (nd : ids.Nodup) {out : List ℤ × ℤ}
    (h : update step p x (ids.map v) (ids.map z) = some out) :
    out = (ids.map fun j => z j - (x*v j).tdiv p,
      ∑ j ∈ ids.toFinset, cost p x (v j)) := by
  induction ids generalizing out with
  | nil => simpa [update] using h.symm
  | cons i ids ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have fresh' : i ∉ ids.toFinset := by simpa
    simp only [List.map_cons, update] at h
    obtain ⟨⟨w, e⟩, he, ht'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ws, c⟩, ht, ho⟩ := Option.bind_eq_some_iff.mp ht'
    have hw : w = z i - (x*v i).tdiv p ∧ e = cost p x (v i) := by
      unfold cell at he
      split at he
      · rename_i zero
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        simp [cost, zero]
      · exact spec _ _ _ _ _ _ hp he
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert fresh']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ih nd ht)
    rw [← Option.some.inj ho, hw.1, hw.2]

private theorem charge_eq (i : ι) (c : ℤ) (ids : List ι) (z : ι → ℤ)
    {out : List ℤ} (h : charge i c ids (ids.map z) = some out) :
    out = ids.map fun j => z j - if i = j then c else 0 := by
  induction ids generalizing out with
  | nil => simpa [charge] using h.symm
  | cons j ids ih =>
    simp only [List.map_cons, charge] at h
    by_cases hg : i = j ∧ ¬ Fits (z j - if i = j then c else 0)
    · rw [if_pos hg] at h
      contradiction
    · rw [if_neg hg] at h
      obtain ⟨ws, ht, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj ho, ih ht, List.map_cons]

private theorem row_eq {step : Step} (spec : Exact step) {p : ℤ} (hp : 0 < p)
    (v : ι → ℤ) (a : ι → ι → ℤ) (ids : List ι) (nd : ids.Nodup) (i : ι)
    {out : List ℤ} (h : row step p ids (ids.map v) i (v i) (ids.map (a i)) = some out) :
    out = ids.map (reduced ids.toFinset p v a i) := by
  unfold row at h
  split at h
  · rename_i zero
    rw [← Option.some.inj h]
    apply List.map_congr_left
    intro j _
    simp [reduced, cost, zero]
  · obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
    rw [update_eq spec hp _ _ _ _ nd hu] at ht
    exact charge_eq _ _ ids (fun j => a i j - (v i*v j).tdiv p) ht

private theorem block_eq {step : Step} (spec : Exact step) {p : ℤ} (hp : 0 < p)
    (v : ι → ℤ) (a : ι → ι → ℤ) (ids : List ι) (nd : ids.Nodup) (k : ι)
    (is : List ι) {out : List (List ℤ)}
    (h : block step p ids (ids.map v) is (is.map v)
      (is.map fun i => (k :: ids).map (a i)) = some out) :
    out = is.map fun i => ids.map (reduced ids.toFinset p v a i) := by
  induction is generalizing out with
  | nil => simpa [block] using h.symm
  | cons i is ih =>
    simp only [List.map_cons, block] at h
    obtain ⟨ws, hw, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, ho⟩ := Option.bind_eq_some_iff.mp ht
    rw [← Option.some.inj ho, row_eq spec hp v a ids nd i hw, ih hr, List.map_cons]

private theorem error_le {p : ℤ} (hp : 0 < p) (x y : ℤ) :
    |(x : ℝ)*y/p - ((x*y).tdiv p : ℝ)| ≤ (cost p x y : ℝ) := by
  have pos : (0 : ℝ) < p := by exact_mod_cast hp
  have eq : (x : ℝ)*y/p - ((x*y).tdiv p : ℝ) = ((x*y).tmod p : ℝ)/p := by
    rw [Int.tmod_def, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    field_simp
  rw [eq, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  unfold cost
  split
  · rename_i h
    simp [h]
  · simp only [Int.cast_one, one_mul, abs_le]
    exact ⟨by exact_mod_cast (Int.lt_tmod_of_pos (x*y) hp).le,
      by exact_mod_cast (Int.tmod_lt_of_pos (x*y) hp).le⟩

private theorem lower_bound (s : Finset ι) (p : ℤ) (v : ι → ℤ) (a : ι → ι → ℤ)
    (x : ι → ℝ) (psd : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (reduced s p v a i j : ℝ)*x i*x j) :
    (∑ i ∈ s, ∑ j ∈ s, ((v i*v j).tdiv p : ℝ)*x i*x j) +
      ∑ i ∈ s, (∑ j ∈ s, (cost p (v i) (v j) : ℝ))*x i^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (a i j : ℝ)*x i*x j := by
  have row_sum (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, (reduced s p v a i j : ℝ)*x i*x j) =
        (∑ j ∈ s, (a i j : ℝ)*x i*x j) - (∑ j ∈ s, ((v i*v j).tdiv p : ℝ)*x i*x j) -
          (∑ j ∈ s, (cost p (v i) (v j) : ℝ))*x i^2 := by
    simp only [reduced, Int.cast_sub, Int.cast_ite, Int.cast_zero, Int.cast_sum,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi]
    ring
  rw [Finset.sum_congr rfl row_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at psd
  linarith only [psd]

private theorem restore (s : Finset ι) (k : ι) (fresh : k ∉ s)
    (a : ι → ι → ℤ) (hp : 0 < a k k) (sym : ∀ i ∈ s, a i k = a k i)
    (x : ι → ℝ)
    (psd : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (reduced s (a k k) (a k) a i j : ℝ)*x i*x j) :
    0 ≤ ∑ i ∈ insert k s, ∑ j ∈ insert k s, (a i j : ℝ)*x i*x j := by
  have bound := rounded_pivot s (a k k : ℝ) (fun i => (a k i : ℝ))
    (fun i j => ((a k i*a k j).tdiv (a k k) : ℝ))
    (fun i j => (cost (a k k) (a k i) (a k j) : ℝ))
    (by exact_mod_cast hp) (by intro i j; unfold cost; rw [mul_comm (a k i)])
    (fun i j => error_le hp _ _) x (x k) _ (lower_bound s _ _ _ _ psd)
  have left :
      (∑ j ∈ s, (a k j : ℝ)*x k*x j) = x k * ∑ j ∈ s, (a k j : ℝ)*x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have right :
      (∑ i ∈ s, (a i k : ℝ)*x i*x k) = x k * ∑ i ∈ s, (a k i : ℝ)*x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [sym i hi]; ring
  simp_rw [Finset.sum_insert fresh]
  rw [Finset.sum_add_distrib, left, right]
  linarith only [bound]

/-- Successful full elimination certifies the real quadratic form on the
enumerated indices. The scalar implementation may reject on overflow. -/
theorem check_sound {step : Step} (spec : Exact step) (ids : List ι)
    (entry : ι → ι → ℤ) (nd : ids.Nodup)
    (sym : ∀ i ∈ ids.toFinset, ∀ j ∈ ids.toFinset, entry i j = entry j i)
    (ok : check step ids entry = true) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ ids.toFinset, ∑ j ∈ ids.toFinset, (entry i j : ℝ)*x i*x j := by
  induction ids generalizing entry with
  | nil => simp
  | cons k ids ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have fresh' : k ∉ ids.toFinset := by simpa
    rw [List.toFinset_cons] at sym ⊢
    simp only [check, List.map_cons, run] at ok
    split at ok
    · rename_i hp
      split at ok
      · rename_i rest h
        have eq := block_eq spec hp.1 (entry k) entry ids nd k ids h
        rw [eq] at ok
        refine restore ids.toFinset k fresh' entry hp.1
          (fun i hi => sym i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self _ _)) x ?_
        refine ih _ nd ?_ ok
        intro i hi j hj
        have hs := sym i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
        by_cases hij : i = j
        · rw [hij]
        · simp only [reduced, hs, mul_comm (entry k i) (entry k j),
            if_neg hij, if_neg (Ne.symm hij)]
      · contradiction
    · contradiction

end Navier.Shear.Joint.Schur

/-- info: 'Navier.Shear.Joint.Schur.check_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Schur.check_sound

namespace Navier.Shear.Joint.Schur.Regression

set_option autoImplicit false

/-- The two indefinite matrices from the Rust storage regression. -/
theorem rejects_indefinite :
    check integerStep [0,1] (fun i j => if i = j then 1 else 2) = false ∧
    check integerStep [0,1,2] (fun i j =>
      if i = j then (if i = 1 then 1 else 2) else if i+j = 3 then -1 else 1) = false := by
  decide

/-- This matrix has determinant -2. Charging just the diagonal remainders
would leave the positive block with rows (1,-2) and (-2,5). -/
theorem rejects_missing_off_diagonal_debit :
    check integerStep [0,1,2] (fun i j =>
      ([[4,2,1], [2,2,-2], [1,-2,6]].getD i []).getD j 0) = false := by
  decide

/-- A diagonal remainder must be charged once. A second charge would
produce a zero pivot in the last row. -/
theorem accepts_single_debit :
    check integerStep [0,1] (fun i j => if i = j then 2 else -1) = true := by
  decide

theorem signed_boundary_cases :
    integerStep 4 (-3) 2 7 = some (8, 1) ∧
    integerStep 4 (-4) 2 7 = some (9, 0) ∧
    integerStep 1 (-9223372036854775808) (-1) 0 = none ∧
    integerStep 1 1 1 (-9223372036854775808) = none ∧
    check integerStep [0] (fun _ _ => 0) = false := by
  decide

end Navier.Shear.Joint.Schur.Regression
