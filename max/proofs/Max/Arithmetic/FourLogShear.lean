import Max.Arithmetic.FourLogReduction

/-!
. Minimize the weighted cost of v + k u in a bounded number of steps.

Each coordinate has at most one zero crossing. Away from its two adjacent
integers the absolute value is affine on the three consecutive integers
centered at k. Thus a cost minimizer closest to zero is either zero or one
of the at most eight integers adjacent to a crossing.
-/

namespace Max.Arithmetic.FourLogShear

open FourLogProjection FourLogDescent

set_option autoImplicit false

/-- A positive denominator ensures Euclidean division rounds down for
either sign of the slope. Constant coordinates need no candidates. -/
def adjacent (a b : ℤ) : List ℤ :=
  if a = 0 then [] else
    let q := if 0 < a then -b / a else b / -a
    [q, q + 1]

def candidates (u v : Vector4) : List ℤ :=
  0 :: (List.finRange 4).flatMap fun i => adjacent (u i) (v i)

/-- Choose the first cheapest candidate, preferring no change on a tie.
The search uses at most four divisions and eight cost comparisons. -/
def shear (h : Fin 4 → ℕ) (u v : Vector4) : ℤ :=
  (candidates u v).minOn (fun k => cost h (combine u v k 1)) (List.cons_ne_nil _ _)

private lemma away_pos {a b k : ℤ} (ha : 0 < a) (hl : k ≠ -b / a)
    (hr : k ≠ -b / a + 1) : a.natAbs ≤ (k * a + b).natAbs := by
  rcases (show k + 1 ≤ -b / a ∨ -b / a < k - 1 by omega) with hk | hk
  · have hh := (Int.le_ediv_iff_mul_le ha).mp hk
    rw [add_mul, one_mul] at hh
    omega
  · have hh := (Int.ediv_lt_iff_lt_mul ha).mp hk
    rw [sub_mul, one_mul] at hh
    omega

private lemma away {a b k : ℤ} (hk : k ∉ adjacent a b) : a.natAbs ≤ (k * a + b).natAbs := by
  rcases lt_trichotomy 0 a with ha | ha | ha
  · simp [adjacent, ha, ha.ne'] at hk
    exact away_pos ha hk.1 hk.2
  · rw [← ha]; simp
  · simp [adjacent, ha.ne, not_lt.mpr ha.le] at hk
    have hh := away_pos (a := -a) (b := -b) (k := k) (by omega)
      (by simpa using hk.1) (by simpa using hk.2)
    rwa [Int.natAbs_neg, mul_neg, ← neg_add, Int.natAbs_neg] at hh

lemma midpoint {h : Fin 4 → ℕ} {u v : Vector4} {k : ℤ}
    (hk : k ∉ candidates u v) :
    cost h (combine u v (k - 1) 1) + cost h (combine u v (k + 1) 1) =
      2 * cost h (combine u v k 1) := by
  have each (i) :
      (combine u v (k - 1) 1 i).natAbs * h i + (combine u v (k + 1) 1 i).natAbs * h i =
        2 * ((combine u v k 1 i).natAbs * h i) := by
    have hi : k ∉ adjacent (u i) (v i) := fun hmem =>
      hk (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hmem⟩))
    have hh := away hi
    rw [← add_mul, ← mul_assoc]
    apply congrArg (· * h i)
    simp only [combine, sub_mul, add_mul, one_mul]
    omega
  unfold cost
  linarith only [each 0, each 1, each 2, each 3]

/-- The absolute value tie break is needed only for the proof. It also
handles flat intervals, a zero shear direction and vanishing weights. -/
lemma closest_minimum (f : ℤ → ℕ) :
    ∃ k, (∀ j, f k ≤ f j) ∧ (∀ j, f j = f k → k.natAbs ≤ j.natAbs) := by
  obtain ⟨a, _, ha⟩ := (measure f).wf.has_min Set.univ ⟨0, Set.mem_univ _⟩
  have hf (j) : f a ≤ f j := le_of_not_gt (ha j (Set.mem_univ _))
  obtain ⟨k, hk, hh⟩ := (measure Int.natAbs).wf.has_min {j | f j = f a} ⟨a, rfl⟩
  change f k = f a at hk
  exact ⟨k, fun j => hk.le.trans (hf j), fun j hj => le_of_not_gt (hh j (hj.trans hk))⟩

/-- Every integer shear costs at least as much as the chosen candidate. -/
theorem shear_min (h : Fin 4 → ℕ) (u v : Vector4) (k : ℤ) :
    cost h (combine u v (shear h u v) 1) ≤ cost h (combine u v k 1) := by
  let f := fun j => cost h (combine u v j 1)
  obtain ⟨m, hm, hclose⟩ := closest_minimum f
  have hmem : m ∈ candidates u v := by
    by_contra hn
    have hz : m ≠ 0 := fun he => hn (List.mem_cons.mpr (Or.inl he))
    have hh : f (m - 1) + f (m + 1) = 2 * f m := midpoint hn
    have hl := hm (m - 1)
    have hr := hm (m + 1)
    have h₁ := hclose (m - 1) (by omega)
    have h₂ := hclose (m + 1) (by omega)
    omega
  exact (List.apply_minOn_le_of_mem (f := f) hmem).trans (hm k)

/-- The shear leaves any already minimal second column unchanged. -/
theorem shear_eq_zero_of_min {h : Fin 4 → ℕ} {u v : Vector4}
    (hm : ∀ k, cost h v ≤ cost h (combine u v k 1)) : shear h u v = 0 := by
  unfold shear
  apply List.minOn_eq_head
  intro k _
  change cost h (combine u v 0 1) ≤ _
  rw [show combine u v 0 1 = v by funext i; simp [combine]]
  exact hm k

/-- The last crossing can force a jump of over a hundred digits.
Both signs are tested, with a zero weight and a constant coordinate. -/
theorem shear_large :
    let n : ℤ := 10 ^ 100
    let h : Fin 4 → ℕ := ![1, 0, 1, 2]
    let v : Vector4 := ![0, 5, 11, 3 * n + 2]
    shear h ![1, 1, 0, -3] v = n + 1 ∧ shear h ![1, 1, 0, 3] v = -(n + 1) := by
  decide

end Max.Arithmetic.FourLogShear
