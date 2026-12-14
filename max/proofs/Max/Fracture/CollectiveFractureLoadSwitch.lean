import Max.Fracture.CollectiveFractureLoadSimplex
import Mathlib.Algebra.BigOperators.Fin

/-! A two-direction load control with an interior change of minimizing crack. -/

namespace Max.CollectiveFracture.LoadSwitch

set_option autoImplicit false

private def pin (x y : ℚ) (i : Fin 3) : ℚ :=
  if i = 0 then 0 else if i = 1 then x else y

/-- The center is free. Each of the three leaves is pinned, and each spring
has stiffness two and rupture charge one fifth. -/
def star (x y : ℚ) : Instance (Option (Fin 3)) (Fin 3) where
  source _ := none
  target := some
  stiffness _ := 2
  cost _ := 1 / 5
  stiffness_pos _ := by norm_num
  cost_pos _ := by norm_num
  current := Finset.univ
  anchor := Option.map (pin x y)

def inSimplex (a b : ℚ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1

def inInterior (a b : ℚ) : Prop := 0 < a ∧ 0 < b ∧ a + b < 1

/-- The first barycentric coordinate is one minus the other two. -/
def atLoad (a b : ℚ) : Instance (Option (Fin 3)) (Fin 3) :=
  star ((1 + a) / 2) (b / 2)

private def displacement (x y : ℚ) (center : ℝ) : Option (Fin 3) → ℝ
  | none => center
  | some i => pin x y i

private theorem displacement_feasible (x y : ℚ) (z : ℝ) :
    (star x y).Feasible (displacement x y z) := by
  rintro (_ | i) a ha
  · simp [star] at ha
  · simpa [star, displacement] using congrArg (fun q : ℚ => (q : ℝ)) (Option.some.inj ha)

private theorem prescribed {x y : ℚ} {u : Option (Fin 3) → ℝ}
    (h : (star x y).Feasible u) (i : Fin 3) : u (some i) = (pin x y i : ℝ) :=
  h (some i) _ rfl

private theorem charge_eq (x y : ℚ) (crack : Finset (Fin 3)) :
    (star x y).charge crack = (crack.card : ℝ) / 5 := by
  simp [Instance.charge, star, div_eq_mul_inv]

private theorem elastic_nonneg (x y : ℚ) (S : Finset (Fin 3)) (u : Option (Fin 3) → ℝ) :
    0 ≤ (star x y).elastic S u := by
  unfold Instance.elastic
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ (↑(2 : ℚ) : ℝ) * _ ^ 2 / 2
  positivity

private theorem intact_energy {x y : ℚ} {u : Option (Fin 3) → ℝ}
    (h : (star x y).Feasible u) :
    (star x y).energy ∅ u = (u none) ^ 2 + (u none - x) ^ 2 + (u none - y) ^ 2 := by
  rw [Instance.energy, charge_eq]
  simp [Instance.elastic, Instance.drop, star, Fin.sum_univ_three, prescribed h, pin]

private theorem pair_elastic {x y : ℚ} {u : Option (Fin 3) → ℝ}
    (h : (star x y).Feasible u) {i j : Fin 3} (diff : i ≠ j) :
    (star x y).elastic {i, j} u =
      (u none - (pin x y i : ℝ)) ^ 2 + (u none - (pin x y j : ℝ)) ^ 2 := by
  unfold Instance.elastic
  rw [Finset.sum_insert (by simpa using diff), Finset.sum_singleton]
  norm_num [Instance.drop, star, prescribed h]

/-- The shared threshold uses only the intact and nonempty crack classes. -/
theorem threshold (x y : ℚ) (hx : 1 / 2 ≤ x) :
    (star x y).LowerBound Context.root (1 / 8 : ℝ) := by
  intro crack u _ feasible
  by_cases empty : crack = ∅
  · subst crack
    rw [intact_energy feasible]
    have hx' : (1 / 2 : ℝ) ≤ x := by
      have h := Rat.cast_le (K := ℝ).mpr hx
      norm_num at h ⊢
      exact h
    have square : (1 / 4 : ℝ) ≤ (x : ℝ) ^ 2 := by
      calc
        _ = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx' 2
    nlinarith only [square, sq_nonneg (u none - (x : ℝ) / 2), sq_nonneg (u none - (y : ℝ))]
  · unfold Instance.energy
    rw [charge_eq]
    have card : (1 : ℝ) ≤ crack.card := by
      exact_mod_cast Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr empty)
    linarith only [card, elastic_nonneg x y ((star x y).current \ crack) u]

theorem threshold_onSimplex {a b : ℚ} (load : inSimplex a b) :
    (atLoad a b).LowerBound Context.root (1 / 8 : ℝ) :=
  threshold _ _ (by linarith only [load.1])

theorem control_loads :
    (inSimplex 0 (1 / 2) ∧ atLoad 0 (1 / 2) = star (1 / 2) (1 / 4)) ∧
    (inInterior (1 / 10) (1 / 10) ∧
      atLoad (1 / 10) (1 / 10) = star (11 / 20) (1 / 20)) ∧
    (inInterior (7 / 10) (1 / 10) ∧
      atLoad (7 / 10) (1 / 10) = star (17 / 20) (1 / 20)) := by
  norm_num [inSimplex, inInterior, atLoad]

/-- At the load with barycentric coordinates (1/2, 0, 1/2) the intact
configuration attains the threshold. -/
theorem threshold_attained :
    ∃ u : Option (Fin 3) → ℝ, (star (1 / 2) (1 / 4)).Feasible u ∧
      (star (1 / 2) (1 / 4)).energy (∅ : Finset (Fin 3)) u = 1 / 8 := by
  let u := displacement (1 / 2) (1 / 4) (1 / 4)
  have h := displacement_feasible (1 / 2) (1 / 4) (1 / 4)
  refine ⟨u, h, ?_⟩
  rw [intact_energy h]
  norm_num [u, displacement]

/-- At the first interior load the intact witness beats every nonempty crack. -/
theorem first_load_intact :
    ∃ u : Option (Fin 3) → ℝ, (star (11 / 20) (1 / 20)).Feasible u ∧
      (star (11 / 20) (1 / 20)).energy (∅ : Finset (Fin 3)) u = 37 / 200 ∧
      ∀ crack : Finset (Fin 3), crack.Nonempty → ∀ w : Option (Fin 3) → ℝ,
        (37 / 200 : ℝ) < (star (11 / 20) (1 / 20)).energy crack w := by
  let u := displacement (11 / 20) (1 / 20) (1 / 5)
  have h := displacement_feasible (11 / 20) (1 / 20) (1 / 5)
  refine ⟨u, h, ?_, ?_⟩
  · rw [intact_energy h]
    norm_num [u, displacement]
  · intro crack nonempty w
    unfold Instance.energy
    rw [charge_eq]
    have card : (1 : ℝ) ≤ crack.card := by exact_mod_cast nonempty.card_pos
    linarith only [card, elastic_nonneg (11 / 20) (1 / 20) ((star (11 / 20) (1 / 20)).current \ crack) w]

/-- At the second interior load deleting the spring to x is uniquely optimal
among the crack topologies. -/
theorem second_load_breaks :
    ∃ u : Option (Fin 3) → ℝ, (star (17 / 20) (1 / 20)).Feasible u ∧
      (star (17 / 20) (1 / 20)).energy ({1} : Finset (Fin 3)) u = 161 / 800 ∧
      ∀ crack : Finset (Fin 3), crack ≠ {1} → ∀ w : Option (Fin 3) → ℝ,
        (star (17 / 20) (1 / 20)).Feasible w →
        (161 / 800 : ℝ) < (star (17 / 20) (1 / 20)).energy crack w := by
  let u := displacement (17 / 20) (1 / 20) (1 / 40)
  have h := displacement_feasible (17 / 20) (1 / 20) (1 / 40)
  have twoZero : (2 : Fin 3) ≠ 0 := by decide
  have twoOne : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨u, h, ?_, ?_⟩
  · have retained : (star (17 / 20) (1 / 20)).current \ ({1} : Finset (Fin 3)) = {0, 2} := by
      decide
    rw [Instance.energy, retained, charge_eq, pair_elastic h (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [u, displacement, pin, twoZero, twoOne]
  · intro crack other w feasible
    by_cases empty : crack = ∅
    · subst crack
      rw [intact_energy feasible]
      push_cast
      nlinarith only [sq_nonneg (w none - (17 / 40 : ℝ)), sq_nonneg (w none - (1 / 20 : ℝ))]
    by_cases single : crack.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp single
      have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases i with rfl | rfl | rfl
      · have keep : (star (17 / 20) (1 / 20)).current \ ({0} : Finset (Fin 3)) = {1, 2} := by
          decide
        rw [Instance.energy, keep, charge_eq, pair_elastic feasible (by decide : (1 : Fin 3) ≠ 2)]
        norm_num [pin, twoZero, twoOne]
        nlinarith only [sq_nonneg (w none - (9 / 20 : ℝ))]
      · exact (other rfl).elim
      · have keep : (star (17 / 20) (1 / 20)).current \ ({2} : Finset (Fin 3)) = {0, 1} := by
          decide
        rw [Instance.energy, keep, charge_eq, pair_elastic feasible (by decide : (0 : Fin 3) ≠ 1)]
        norm_num [pin]
        nlinarith only [sq_nonneg (w none - (17 / 40 : ℝ))]
    · unfold Instance.energy
      rw [charge_eq]
      have positive := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr empty)
      have card : (2 : ℝ) ≤ crack.card := by exact_mod_cast (show 2 ≤ crack.card by omega)
      linarith only [card, elastic_nonneg (17 / 20) (1 / 20) ((star (17 / 20) (1 / 20)).current \ crack) w]

end Max.CollectiveFracture.LoadSwitch
