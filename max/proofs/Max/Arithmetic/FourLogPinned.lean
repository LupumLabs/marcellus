import Max.Arithmetic.FourLogShear

/-!. Minimize a product of weighted costs on a common integer line. -/

namespace Max.Arithmetic.FourLogPinned

open FourLogProjection FourLogDescent FourLogShear

set_option autoImplicit false

/-- Try zero first, then both integers bracketing each coordinate crossing. -/
def shifts (A B U V : Vector4) : List ℤ :=
  0 :: ((candidates U A).tail ++ (candidates V B).tail)

theorem shifts_length (A B U V : Vector4) : (shifts A B U V).length ≤ 17 := by
  have bound (u v : Vector4) : (candidates u v).tail.length ≤ 8 := by
    have each (i : Fin 4) : (adjacent (u i) (v i)).length ≤ 2 := by
      unfold adjacent
      split <;> simp
    simp only [candidates, List.tail_cons, show List.finRange 4 = [0, 1, 2, 3] by decide,
      List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
    linarith only [each 0, each 1, each 2, each 3]
  simp only [shifts, List.length_cons, List.length_append]
  exact Nat.succ_le_succ (Nat.add_le_add (bound _ _) (bound _ _))

/-- The first least product wins, so ties at zero leave both columns unchanged. -/
def bestShift (h : Fin 4 → ℕ) (A B U V : Vector4) : ℤ :=
  (shifts A B U V).minOn (fun k =>
    cost h (combine U A k 1) * cost h (combine V B k 1)) (List.cons_ne_nil _ _)

private lemma midpoint_square {a b c : ℕ} (he : a + c = 2 * b) : a * c ≤ b * b := by
  have hc : (c : ℤ) = 2 * b - a := by omega
  have hl : (a : ℤ) * c ≤ b * (b : ℤ) := by
    rw [hc]
    nlinarith only [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast hl

/-- The product of the two neighboring values is at most the square
of the middle value. Thus a minimum here extends to both neighbors. -/
private lemma flat {a b c d e f : ℕ} (ha : a + c = 2 * b) (hd : d + f = 2 * e)
    (hl : b * e ≤ a * d) (hr : b * e ≤ c * f) :
    a * d = b * e ∧ c * f = b * e := by
  by_cases hz : b * e = 0
  · rcases Nat.mul_eq_zero.mp hz with hb | he
    · simp [hb, show a = 0 by omega, show c = 0 by omega]
    · simp [he, show d = 0 by omega, show f = 0 by omega]
  have hp := Nat.pos_of_ne_zero hz
  have hprod : a * d * (c * f) ≤ b * e * (b * e) := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm b e]
    exact Nat.mul_le_mul (midpoint_square ha) (midpoint_square hd)
  exact ⟨le_antisymm (Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ hr).trans hprod) hp) hl,
    le_antisymm (Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ hl).trans hprod) hp) hr⟩

/-- On a restricted set of shifts it suffices to add feasible boundary
points to the coordinate crossings. The set can have holes. -/
theorem restricted (h : Fin 4 → ℕ) (A B U V : Vector4)
    (P : ℤ → Prop) (edges : List ℤ)
    (inside : ∀ m, P m → m ∉ edges → P (m - 1) ∧ P (m + 1)) {k : ℤ} (hk : P k) :
    ∃ m ∈ shifts A B U V ++ edges, P m ∧
      cost h (combine U A m 1) * cost h (combine V B m 1) ≤
      cost h (combine U A k 1) * cost h (combine V B k 1) := by
  let p := fun j => cost h (combine U A j 1) * cost h (combine V B j 1)
  obtain ⟨a, ha, hmin⟩ := (measure p).wf.has_min {j | P j} ⟨k, hk⟩
  obtain ⟨m, ⟨hp, eq⟩, near⟩ := (measure Int.natAbs).wf.has_min
    {j | P j ∧ p j = p a} ⟨a, ha, rfl⟩
  have hm (j) (hj : P j) : p m ≤ p j := eq.le.trans (le_of_not_gt (hmin j hj))
  have hclose (j) (hj : P j) (he : p j = p m) : m.natAbs ≤ j.natAbs :=
    le_of_not_gt (near j ⟨hj, he.trans eq⟩)
  refine ⟨m, ?_, hp, hm _ hk⟩
  by_contra hn
  rw [List.mem_append, not_or] at hn
  obtain ⟨hl, hr⟩ := inside m hp hn.2
  have hn' := hn.1
  simp only [shifts, candidates, List.tail_cons, List.mem_cons, List.mem_append, not_or] at hn'
  have h₁ : m ∉ candidates U A := fun hx => (List.mem_cons.mp hx).elim hn'.1 hn'.2.1
  have h₂ : m ∉ candidates V B := fun hx => (List.mem_cons.mp hx).elim hn'.1 hn'.2.2
  obtain ⟨el, er⟩ := flat (midpoint (h := h) h₁) (midpoint (h := h) h₂)
    (hm _ hl) (hm _ hr)
  have hleft := hclose _ hl el
  have hright := hclose _ hr er
  omega

/-- A global minimum among all integer shifts, allowing vanishing weights,
constant coordinates and unrelated step vectors. -/
theorem bestShift_min (h : Fin 4 → ℕ) (A B U V : Vector4) (k : ℤ) :
    cost h (combine U A (bestShift h A B U V) 1) * cost h (combine V B (bestShift h A B U V) 1) ≤
      cost h (combine U A k 1) * cost h (combine V B k 1) := by
  obtain ⟨m, hm, _, le⟩ := restricted h A B U V (fun _ => True) []
    (fun _ _ _ => ⟨trivial, trivial⟩) (k := k) trivial
  rw [List.append_nil] at hm
  exact (List.apply_minOn_le_of_mem
    (f := fun j => cost h (combine U A j 1) * cost h (combine V B j 1)) hm).trans le

/-- In particular, flat products and identically zero factors require no shift. -/
theorem bestShift_eq_zero_of_min {h : Fin 4 → ℕ} {A B U V : Vector4}
    (hm : ∀ k, cost h A * cost h B ≤ cost h (combine U A k 1) * cost h (combine V B k 1)) :
    bestShift h A B U V = 0 := by
  unfold bestShift
  apply List.minOn_eq_head
  intro k _
  change cost h (combine U A 0 1) * cost h (combine V B 0 1) ≤ _
  rw [show combine U A 0 1 = A by funext i; simp [combine],
    show combine V B 0 1 = B by funext i; simp [combine]]
  exact hm k

/-- With unrestricted columns, testing just the two individual minimizers
can miss the strict product improvement at a different crossing. -/
theorem individual_minima_miss :
    let h : Fin 4 → ℕ := fun _ => 1
    let A : Vector4 := ![0, 0, -2, 1]
    let B : Vector4 := ![-4, -4, -2, 1]
    let U : Vector4 := ![1, 1, 1, 0]
    let p := fun k => cost h (combine U A k 1) * cost h (combine U B k 1)
    shear h U A = 0 ∧ shear h U B = 4 ∧ bestShift h A B U U = 2 ∧
      p 0 = 33 ∧ p 4 = 33 ∧ p 2 = 25 := by
  decide

-- The final crossing on the second column wins among all 17 candidates.
#guard
  let n : ℤ := 10 ^ 100
  let h : Fin 4 → ℕ := ![1, 1, 1, 10]
  let A : Vector4 := ![n ^ 2, -(n ^ 2), n ^ 2, 0]
  let B : Vector4 := ![0, 0, 0, 3 * n + 2]
  let U : Vector4 := ![1, 1, 1, 1]
  let V : Vector4 := ![1, 1, 1, -3]
  (shifts A B U V).length == 17 && bestShift h A B U V == n + 1 &&
    bestShift h A B (-U) (-V) == -(n + 1)

-- Vanishing weights and a flat interval containing zero.
#guard
  let h : Fin 4 → ℕ := ![1, 0, 1, 0]
  let A : Vector4 := ![0, 7, -7, 0]
  let U : Vector4 := ![1, 2, 1, 0]
  bestShift h A A U U == 0 && bestShift h A 0 U 0 == 0

end Max.Arithmetic.FourLogPinned
