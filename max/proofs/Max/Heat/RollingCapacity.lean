import Max.Heat.HarmonicLiftRollingFits

/-! Invert positive rolling schedules by overhead. A row lists the largest
feasible tentative heights for gaps in increasing order. Scanning gaps in
reverse makes a single traversal of the preceding row sufficient. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

namespace Capacity

/-- Upper bound on outer height from the triangular test at width d. -/
def bound (q d : ℕ) : ℕ :=
  let e := q-1-d
  e*(e-1)/2

/-- Exhaustive specification. The head of the list is the capacity at
gap d with one less unit of overhead. -/
def scan (q g d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    if d+g+2 ≤ q then max (min (d+a) (bound q d-g)) (scan q g (d+1) rest)
    else 0

private theorem scan_le (q g d : ℕ) (rest : List ℕ) :
    scan q g d rest ≤ bound q d-g := by
  induction rest generalizing d with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan]
    split
    · have mono : bound q (d+1) ≤ bound q d :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      have := ih (d+1)
      omega
    · omega

/-- Sweep gaps from count-1 down to zero. All widths below d have
passed both tests and attain their full successor scores for every
remaining gap. Keep only the best such score. Each iteration consumes
one width or emits one gap, so count + rest.length steps suffice. -/
def sweep (q : ℕ) : (fuel count d best : ℕ) → (rest acc : List ℕ) → List ℕ
  | 0, _, _, _, _, acc => acc
  | _+1, 0, _, _, _, acc => acc
  | fuel+1, g+1, d, best, [], acc => sweep q fuel g d best [] (best :: acc)
  | fuel+1, g+1, d, best, a :: rest, acc =>
    if d+g+2 ≤ q then
      if d+a+g ≤ bound q d then
        sweep q fuel (g+1) (d+1) (max best (d+a)) rest acc
      else
        sweep q fuel g d best (a :: rest) (max best (bound q d-g) :: acc)
    else
      sweep q fuel g d best (a :: rest) (best :: acc)

theorem sweep_eq (q fuel count d best : ℕ) (rest acc : List ℕ)
    (enough : count + rest.length ≤ fuel) :
    sweep q fuel count d best rest acc =
      (List.range count).map (fun i => max best (scan q i d rest)) ++ acc := by
  induction fuel generalizing count d best rest acc with
  | zero =>
    have : count = 0 := by omega
    simp [this, sweep]
  | succ fuel ih =>
    cases count with
    | zero => simp [sweep]
    | succ g =>
      cases rest with
      | nil =>
        rw [sweep, ih _ _ _ _ _ (by simp at enough; omega), List.range_succ]
        simp [scan]
      | cons a rest =>
        simp only [List.length_cons] at enough
        rw [sweep]
        split
        · split
          · rw [ih _ _ _ _ _ (by omega)]
            congr 1
            refine List.map_congr_left ?_
            intro i hi
            rw [List.mem_range] at hi
            rw [scan, if_pos (by omega)]
            omega
          · have le := scan_le q g d (a :: rest)
            rw [scan, if_pos (by omega)] at le
            have hit : scan q g d (a :: rest) = bound q d-g := by
              rw [scan, if_pos (by omega)]
              omega
            rw [ih _ _ _ _ _ (by simp; omega), List.range_succ, List.map_append]
            simp [hit]
        · have blocked : scan q g d (a :: rest) = 0 := by
            rw [scan, if_neg (by omega)]
          rw [ih _ _ _ _ _ (by simp; omega), List.range_succ, List.map_append]
          simp [blocked]

/-- Extend the table by one row, given the row for overhead q. -/
def advance (q : ℕ) (prev : List ℕ) : List ℕ :=
  sweep (q+1) (2*(q+1)) (q-1+1) 1 0 prev.tail []

/-- For q ≥ 2 index the row by gaps 0 through q-2. At q = 0 or 1
only the empty word at gap zero fits. -/
def row : ℕ → List ℕ
  | 0 => [0]
  | q+1 => advance q (row q)

theorem row_length (q : ℕ) : (row q).length = q-2+1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [row, advance, sweep_eq _ _ _ _ _ _ _ (by rw [List.length_tail, ih]; omega)]
    simp

theorem row_get {q g : ℕ} (inRow : g = 0 ∨ g+2 ≤ q+1) :
    (row (q+1))[g]? = some (scan (q+1) g 1 (row q).tail) := by
  rw [row, advance, sweep_eq _ _ _ _ _ _ _ (by rw [List.length_tail, row_length]; omega),
    List.append_nil, List.getElem?_map, List.getElem?_range (by omega)]
  simp

private theorem scan_iff {q g d h : ℕ} {rest : List ℕ} (pos : 0 < h) :
    h ≤ scan q g d rest ↔
      ∃ i a, rest[i]? = some a ∧ d+i+g+2 ≤ q ∧ h+g ≤ bound q (d+i) ∧ h ≤ d+i+a := by
  induction rest generalizing d with
  | nil => simp [scan]; omega
  | cons a rest ih =>
    constructor
    · rw [scan]
      split
      · intro fits
        by_cases top : h ≤ min (d+a) (bound q d-g)
        · exact ⟨0, a, rfl, by omega, by rw [Nat.add_zero]; omega, by omega⟩
        obtain ⟨i, x, get, room, tri, le⟩ := (ih (d := d+1)).mp (by omega)
        exact ⟨i+1, x, get, by omega, by rwa [show d+(i+1) = d+1+i by omega], by omega⟩
      · omega
    · rintro ⟨i, x, get, room, tri, le⟩
      rw [scan, if_pos (by omega)]
      cases i with
      | zero =>
        rw [Nat.add_zero] at tri
        simp only [List.getElem?_cons_zero, Option.some.injEq] at get
        omega
      | succ i =>
        have tail := (ih (d := d+1)).mpr
          ⟨i, x, get, by omega, by rwa [show d+1+i = d+i.succ by omega], by omega⟩
        omega

end Capacity

/-- Exact upper endpoint at the given overhead and gap.
The empty feasible set is represented by none. -/
def capacity (q g : ℕ) : Option ℕ := (Capacity.row q)[g]?

open Capacity

theorem capacity_domain {q g : ℕ} :
    (∃ a, capacity q g = some a) ↔ g = 0 ∨ g+2 ≤ q := by
  unfold capacity
  rw [show (g = 0 ∨ g+2 ≤ q) ↔ g < (row q).length by rw [row_length]; omega]
  constructor
  · rintro ⟨_, get⟩
    obtain ⟨ok, _⟩ := List.getElem?_eq_some_iff.mp get
    exact ok
  · exact fun ok => ⟨_, List.getElem?_eq_getElem ok⟩

private theorem Fits.gap_bound {h g q : ℕ} (plan : Fits (h+g) h (h+q)) :
    g = 0 ∨ g+2 ≤ q := by
  generalize hm : h+g = m, hk : h+q = k at plan
  cases plan <;> omega

theorem fits_positive {h g q : ℕ} (pos : 0 < h) :
    Fits (h+g) h (h+(q+1)) ↔
      ∃ d, 1 ≤ d ∧ d ≤ h ∧ d+g+2 ≤ q+1 ∧ h+g ≤ bound (q+1) d ∧
        Fits ((h-d)+d) (h-d) ((h-d)+q) := by
  constructor
  · intro plan
    generalize hm : h+g = m, hk : h+(q+1) = k at plan
    cases plan with
    | stop | last => omega
    | @step m h k d e dp le tri outer inner next =>
      refine ⟨d, dp, le, by omega, ?_, ?_⟩
      · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        rw [Nat.mul_comm]
        exact Nat.le_trans tri (Nat.mul_le_mul (by omega) (by omega))
      · rwa [show h-d+d = h by omega, show h-d+q = k-d-1 by omega]
  · rintro ⟨d, dp, le, outer, tri, next⟩
    refine .step dp le (e := q+1-1-d) ?_ (by omega) (by omega) ?_
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp tri
    · rwa [show h-d+d = h by omega, show h-d+q = h+(q+1)-d-1 by omega] at next

/-- Exact inversion of the budget. If an endpoint comes from a width
greater than the requested positive height, truncate that first width
to the height itself. The old successor gap budget pays the final check. -/
theorem fits_iff_capacity {h g q : ℕ} :
    Fits (h+g) h (h+q) ↔ ∃ a, capacity q g = some a ∧ h ≤ a := by
  induction q generalizing h g with
  | zero =>
    by_cases zero : g = 0
    · subst g
      have start : capacity 0 0 = some 0 := rfl
      simp only [start, Option.some.injEq, Nat.add_zero]
      constructor
      · intro plan
        generalize hm : h = m at plan
        cases plan <;> exact ⟨0, rfl, by omega⟩
      · rintro ⟨a, rfl, le⟩
        rw [show h = 0 by omega]
        exact .stop
    · constructor
      · intro plan
        have := plan.gap_bound
        omega
      · rintro ⟨a, get, _⟩
        have := capacity_domain.mp ⟨a, get⟩
        omega
  | succ q ih =>
    by_cases zero : h = 0
    · subst h
      simp only [Nat.zero_add, Nat.zero_le, and_true, capacity_domain]
      constructor
      · rintro plan
        cases plan <;> omega
      · rintro (rfl | le)
        · exact .stop
        · exact .last le
    have pos : 0 < h := by omega
    rw [fits_positive pos]
    constructor
    · rintro ⟨d, dp, le, outer, tri, next⟩
      obtain ⟨a, get, size⟩ := ih.mp next
      refine ⟨_, row_get (.inr (by omega)), (scan_iff pos).mpr ?_⟩
      refine ⟨d-1, a, ?_, by omega, ?_, by omega⟩
      · rw [List.getElem?_tail, show d-1+1 = d by omega]
        exact get
      · rwa [show 1+(d-1) = d by omega]
    · rintro ⟨a, get, size⟩
      have inRow := capacity_domain.mp ⟨a, get⟩
      unfold capacity at get
      rw [row_get inRow, Option.some.injEq] at get
      subst a
      obtain ⟨i, x, prev, outer, tri, score⟩ := (scan_iff pos).mp size
      rw [List.getElem?_tail, Nat.add_comm i] at prev
      by_cases le : 1+i ≤ h
      · exact ⟨1+i, by omega, le, outer, tri, ih.mpr ⟨x, prev, by omega⟩⟩
      have gap := capacity_domain.mp ⟨x, prev⟩
      refine ⟨h, pos, le_rfl, by omega, ?_, ?_⟩
      · exact Nat.le_trans tri (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
      · rw [Nat.sub_self, Nat.zero_add, Nat.zero_add]
        exact .last (by omega)

theorem capacity_25 : capacity 25 0 = some 98 := by decide +kernel

theorem capacity_26 : capacity 26 0 = some 106 := by decide +kernel

theorem not_fits_100_125 : ¬ Fits 100 100 125 := by
  intro plan
  obtain ⟨a, get, le⟩ := (fits_iff_capacity (h := 100) (g := 0) (q := 25)).mp plan
  rw [capacity_25, Option.some.injEq] at get
  omega

theorem fits_100_126 : Fits 100 100 126 :=
  (fits_iff_capacity (h := 100) (g := 0) (q := 26)).mpr ⟨106, capacity_26, by decide⟩

end Max.HarmonicLiftRolling
