import Max.Fracture.CollectiveFractureLoadSimplex
import Mathlib.Tactic

/-! At the equality control, the intact curvature correction fails on every
cell containing the minimizer with any first-coordinate variation. -/

namespace Max.CollectiveFracture.LoadEquality

open scoped BigOperators

set_option autoImplicit false
noncomputable section

abbrev Load := ℝ × ℝ

def admissible (z : Load) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1

def minimizer : Load := (1 / 3, 1 / 3)

def optimum (z : Load) : ℝ :=
  1 / 5 + (z.1 - minimizer.1) ^ 2 + (z.2 - minimizer.2) ^ 2

/-- A fully pinned star with center zero and stiffness two on each edge.
The three bits select deletion of the corresponding leaf spring. -/
def energy (z : Load) (cut : Fin 3 → Bool) : ℝ :=
  (if cut 0 then 2 else (z.1 - minimizer.1) ^ 2) +
    (if cut 1 then 2 else (z.2 - minimizer.2) ^ 2) +
    (if cut 2 then 1 / 5 else (1 + z.1) ^ 2)

/-- The first two springs are retained and the third is ruptured throughout
the load triangle. The value is attained at each load. -/
theorem star_optimum {z : Load} (domain : admissible z) :
    IsLeast (Set.range (energy z)) (optimum z) := by
  rcases domain with ⟨x₀, y₀, xy⟩
  have bounded (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1) : (v - 1 / 3) ^ 2 ≤ 2 := by
    nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have third : (1 / 5 : ℝ) ≤ (1 + z.1) ^ 2 := by
    nlinarith [sq_nonneg z.1]
  refine ⟨⟨fun e => decide (e = 2), ?_⟩, ?_⟩
  · have zero : (0 : Fin 3) ≠ 2 := by decide
    have one : (1 : Fin 3) ≠ 2 := by decide
    simp [energy, optimum, zero, one]
    ring
  rintro _ ⟨cut, rfl⟩
  unfold energy optimum minimizer
  have h₀ : (z.1 - 1 / 3) ^ 2 ≤ (if cut 0 then 2 else (z.1 - 1 / 3) ^ 2) := by
    split
    · exact bounded z.1 x₀ (by linarith)
    · rfl
  have h₁ : (z.2 - 1 / 3) ^ 2 ≤ (if cut 1 then 2 else (z.2 - 1 / 3) ^ 2) := by
    split
    · exact bounded z.2 y₀ (by linarith)
    · rfl
  have h₂ : (1 / 5 : ℝ) ≤ (if cut 2 then 1 / 5 else (1 + z.1) ^ 2) := by
    split
    · rfl
    · exact third
  linarith only [h₀, h₁, h₂]

theorem star_threshold (z : Load) : (1 / 5 : ℝ) ≤ optimum z := by
  unfold optimum
  linarith only [sq_nonneg (z.1 - minimizer.1), sq_nonneg (z.2 - minimizer.2)]

theorem star_minimum : admissible minimizer ∧ optimum minimizer = 1 / 5 := by
  norm_num [admissible, optimum, minimizer]

theorem retained_third_lower {z : Load} (x₀ : 0 ≤ z.1) {cut : Fin 3 → Bool}
    (retained : cut 2 = false) : 1 ≤ energy z cut := by
  have spring (b : Bool) (v : ℝ) : 0 ≤ (if b then 2 else v ^ 2) := by
    cases b <;> simp [sq_nonneg]
  have third : (1 : ℝ) ≤ (1 + z.1) ^ 2 := by
    nlinarith only [x₀, sq_nonneg z.1]
  have first := spring (cut 0) (z.1 - minimizer.1)
  have second := spring (cut 1) (z.2 - minimizer.2)
  simp only [energy, retained, Bool.false_eq_true, if_false]
  linarith only [first, second, third]

variable {ι : Type*} [Fintype ι]

def average (w v : ι → ℝ) : ℝ := ∑ i, w i * v i

def load (w : ι → ℝ) (v : ι → Load) : Load :=
  (average w (fun i => (v i).1), average w (fun i => (v i).2))

def variance (w v : ι → ℝ) : ℝ := average w (fun i => v i ^ 2) - (average w v) ^ 2

private theorem average_shift_square (w v : ι → ℝ) (sum : ∑ i, w i = 1) (c : ℝ) :
    average w (fun i => (v i - c) ^ 2) = (average w v - c) ^ 2 + variance w v := by
  unfold variance
  simp_rw [sub_sq, average, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, mul_assoc, sum, one_mul]
  have cross : (∑ i, w i * (2 * v i)) = 2 * ∑ i, w i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [cross]
  ring

private theorem variance_nonneg (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    0 ≤ variance w v := by
  have h : 0 ≤ average w (fun i => (v i - average w v) ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  rw [average_shift_square _ _ sum] at h
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] using h

/-- The intact star charges two copies of first-coordinate curvature and
one of second-coordinate curvature against its exact vertex minima. -/
def rootCorrection (w : ι → ℝ) (v : ι → Load) : ℝ :=
  average w (fun i => optimum (v i)) - 2 * variance w (fun i => (v i).1) -
    variance w (fun i => (v i).2)

theorem rootCorrection_eq (w : ι → ℝ) (v : ι → Load) (sum : ∑ i, w i = 1) :
    rootCorrection w v = optimum (load w v) - variance w (fun i => (v i).1) := by
  have blend : average w (fun i => optimum (v i)) =
      1 / 5 + average w (fun i => ((v i).1 - minimizer.1) ^ 2) +
        average w (fun i => ((v i).2 - minimizer.2) ^ 2) := by
    simp_rw [optimum, average, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum, one_mul]
  rw [rootCorrection, blend, average_shift_square _ _ sum, average_shift_square _ _ sum]
  unfold optimum load
  ring

/-- Forcing the third edge deleted removes its variance from the correction. -/
theorem deleted_context_exact (w : ι → ℝ) (v : ι → Load) (sum : ∑ i, w i = 1) :
    rootCorrection w v + variance w (fun i => (v i).1) = optimum (load w v) := by
  rw [rootCorrection_eq _ _ sum, sub_add_cancel]

private def toward [DecidableEq ι] (w : ι → ℝ) (j : ι) (t : ℝ) (i : ι) :=
  (1 - t) * w i + if i = j then t else 0

private theorem average_toward [DecidableEq ι] (w v : ι → ℝ) (j : ι) (t : ℝ) :
    average (toward w j t) v = (1 - t) * average w v + t * v j := by
  simp [average, toward, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul]

/-- Any cell that contains the minimizer and has a vertex with a different
first coordinate has a strict refusal for the root correction. No bound on
cell diameter or condition on how the minimizer is represented is needed. -/
theorem rootCorrection_refuses_cell (v : ι → Load) (w : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) (center : load w v = minimizer)
    (j : ι) (different : (v j).1 ≠ minimizer.1) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧
      rootCorrection w' v < 1 / 5 := by
  classical
  let x := fun i : ι => (v i).1
  let y := fun i : ι => (v i).2
  have mx : average w x = minimizer.1 := congrArg Prod.fst center
  have my : average w y = minimizer.2 := congrArg Prod.snd center
  let a := (x j - minimizer.1) ^ 2
  let b := a + (y j - minimizer.2) ^ 2
  have a₀ : 0 < a := sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  have b₀ : 0 < b := add_pos_of_pos_of_nonneg a₀ (sq_nonneg _)
  let t := a / (2 * (a + b))
  have den : 0 < 2 * (a + b) := by positivity
  have t₀ : 0 < t := div_pos a₀ den
  have t₁ : t < 1 := (div_lt_one den).mpr (by linarith only [a₀, b₀])
  let w' := toward w j t
  have sum' : ∑ i, w' i = 1 := by
    simpa [average, sum] using average_toward w (fun _ => (1 : ℝ)) j t
  refine ⟨w', fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t₁.le) (nonneg i))
    (by split <;> linarith only [t₀]), sum', ?_⟩
  have change_x : average w' x = (1 - t) * minimizer.1 + t * x j := by
    rw [average_toward, mx]
  have change_y : average w' y = (1 - t) * minimizer.2 + t * y j := by
    rw [average_toward, my]
  have change_var : variance w' x = (1 - t) * variance w x + t * (1 - t) * a := by
    rw [variance, average_toward, change_x]
    dsimp only [variance, a]
    rw [mx]
    ring
  have change_optimum : optimum (load w' v) = 1 / 5 + t ^ 2 * b := by
    change 1 / 5 + (average w' x - minimizer.1) ^ 2 + (average w' y - minimizer.2) ^ 2 = _
    rw [change_x, change_y]
    dsimp only [b, a]
    ring
  have dominated : 0 ≤ (1 - t) * variance w x :=
    mul_nonneg (sub_nonneg.mpr t₁.le) (variance_nonneg w x nonneg sum)
  have scaled : t * (a + b) = a / 2 := by
    dsimp only [t]
    field_simp [(add_pos a₀ b₀).ne']
  have strict : t ^ 2 * b < t * (1 - t) * a := by
    have positive := mul_pos t₀ a₀
    nlinarith only [congrArg (t * ·) scaled, positive]
  rw [rootCorrection_eq _ _ sum', change_optimum]
  change 1 / 5 + t ^ 2 * b - variance w' x < 1 / 5
  rw [change_var]
  linarith only [dominated, strict]

abbrev Vertex := Option (Fin 3)

/-- The center is pinned at zero. The leaves use the base load shifts. -/
def star : Instance Vertex (Fin 3) where
  source _ := none
  target := some
  stiffness _ := 2
  cost i := if i = 2 then 1 / 5 else 2
  stiffness_pos _ := by norm_num
  cost_pos i := by split <;> norm_num
  current := Finset.univ
  anchor
    | none => some 0
    | some i => some (if i = 2 then 1 else -1 / 3)

/-- The first and third leaves advance in the first load direction. -/
def lift (v : ℚ × ℚ) : Vertex → ℚ
  | none => 0
  | some i => if i = 1 then v.2 else v.1

def realLoad (v : ℚ × ℚ) : Load := (v.1, v.2)

private theorem prescribed (v : ι → ℚ × ℚ) (w : ι → ℝ) (u : Vertex → ℝ)
    (feasible : LoadSimplex.FeasibleAt star (fun i => lift (v i)) w u) :
    u none = 0 ∧ u (some 0) = (load w (realLoad ∘ v)).1 - 1 / 3 ∧
      u (some 1) = (load w (realLoad ∘ v)).2 - 1 / 3 ∧
      u (some 2) = 1 + (load w (realLoad ∘ v)).1 := by
  have oneZero : (0 : Fin 3) ≠ 1 := by decide
  have twoZero : (0 : Fin 3) ≠ 2 := by decide
  have oneTwo : (1 : Fin 3) ≠ 2 := by decide
  have twoOne : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [lift] using feasible none 0 rfl
  · have pin := feasible (some 0) (if (0 : Fin 3) = 2 then 1 else -1 / 3) rfl
    simp [lift, oneZero, twoZero, load, average, realLoad] at pin ⊢
    linarith only [pin]
  · have pin := feasible (some 1) (if (1 : Fin 3) = 2 then 1 else -1 / 3) rfl
    simp [lift, oneTwo, load, average, realLoad] at pin ⊢
    linarith only [pin]
  · simpa [lift, twoOne, load, average, realLoad] using feasible (some 2) 1 rfl

theorem star_energy_eq (v : ι → ℚ × ℚ) (w : ι → ℝ) (u : Vertex → ℝ)
    (feasible : LoadSimplex.FeasibleAt star (fun i => lift (v i)) w u)
    (cut : Finset (Fin 3)) :
    star.energy cut u = energy (load w (realLoad ∘ v)) (fun e => decide (e ∈ cut)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := prescribed v w u feasible
  have hsum : star.energy cut u = ∑ i : Fin 3, if i ∈ cut then (star.cost i : ℝ)
      else (star.stiffness i : ℝ) * star.drop u i ^ 2 / 2 := by
    change star.energy cut u = ∑ i ∈ star.current, cut.piecewise
      (fun i => (star.cost i : ℝ)) (fun i => (star.stiffness i : ℝ) * star.drop u i ^ 2 / 2) i
    rw [Finset.sum_piecewise, Instance.energy, Instance.elastic, Instance.charge, add_comm]
    have current : star.current = Finset.univ := rfl
    rw [current, Finset.univ_inter]
  have zeroTwo : (0 : Fin 3) ≠ 2 := by decide
  have oneTwo : (1 : Fin 3) ≠ 2 := by decide
  rw [hsum, Fin.sum_univ_three]
  simp [energy, Instance.drop, star, minimizer, h₀, h₁, h₂, h₃, zeroTwo, oneTwo]
  split_ifs <;> ring

/-- The exact vertex minima used by the correction are attained by deleting
the third spring, uniformly over the closed load simplex. -/
theorem star_response (v : ι → ℚ × ℚ) (w : ι → ℝ)
    (domain : admissible (load w (realLoad ∘ v))) :
    IsLeast {q : ℝ | ∃ (cut : Finset (Fin 3)) (u : Vertex → ℝ),
      LoadSimplex.FeasibleAt star (fun i => lift (v i)) w u ∧ star.energy cut u = q}
      (optimum (load w (realLoad ∘ v))) := by
  classical
  have local_opt := star_optimum domain
  constructor
  · let u : Vertex → ℝ := fun port => ((star.anchor port).getD 0 : ℝ) +
      ∑ i, w i * (lift (v i) port : ℝ)
    have feasible : LoadSimplex.FeasibleAt star (fun i => lift (v i)) w u := by
      intro port base fixed
      simp [u, fixed]
    obtain ⟨chosen, chosen_eq⟩ := local_opt.1
    let cut := Finset.univ.filter (fun i => chosen i = true)
    have code : (fun i => decide (i ∈ cut)) = chosen := by
      funext i
      cases h : chosen i <;> simp [cut, h]
    refine ⟨cut, u, feasible, ?_⟩
    rw [star_energy_eq v w u feasible, code, chosen_eq]
  · rintro q ⟨cut, u, feasible, rfl⟩
    rw [star_energy_eq v w u feasible]
    exact local_opt.2 (Set.mem_range_self _)

/-- The shifted instance at an admissible vertex attains its advertised
root lower bound. -/
theorem shifted_star_response (v : ℚ × ℚ) (domain : admissible (realLoad v)) :
    IsLeast {q : ℝ | ∃ (cut : Finset (Fin 3)) (u : Vertex → ℝ),
      (Context.root : Context (Fin 3)).Covers star.current cut ∧
        (LoadInterval.shifted star (lift v) 1).Feasible u ∧
        (LoadInterval.shifted star (lift v) 1).energy cut u = q} (optimum (realLoad v)) := by
  have load_eq : load (fun _ : Unit => 1) (realLoad ∘ fun _ => v) = realLoad v := by
    simp [load, average]
  have response := star_response (fun _ : Unit => v) (fun _ => 1) (load_eq ▸ domain)
  rw [load_eq] at response
  have feasible_eq (u : Vertex → ℝ) :
      (LoadInterval.shifted star (lift v) 1).Feasible u ↔
        LoadSimplex.FeasibleAt star (fun _ : Unit => lift v) (fun _ => 1) u := by
    constructor
    · intro feasible port base anchor
      have pin := feasible port (base + lift v port) (by simp [LoadInterval.shifted, anchor])
      simpa using pin
    · intro feasible port base anchor
      cases original : star.anchor port with
      | none => simp [LoadInterval.shifted, original] at anchor
      | some a =>
        have pin := feasible port a original
        simp [LoadInterval.shifted, original] at anchor
        simpa [← anchor] using pin
  have root_covers (cut : Finset (Fin 3)) :
      (Context.root : Context (Fin 3)).Covers star.current cut := by
    simp [Context.root, Context.Covers, star]
  have energy_eq (cut : Finset (Fin 3)) (u : Vertex → ℝ) :
      (LoadInterval.shifted star (lift v) 1).energy cut u = star.energy cut u := rfl
  simpa only [feasible_eq, energy_eq, root_covers, true_and] using response

private theorem average_centered_square (w x : ι → ℝ) (sum : ∑ i, w i = 1) :
    average w (fun i => (x i - average w x) ^ 2) = variance w x := by
  rw [average_shift_square _ _ sum, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]

/-- The intact correction of the repository model charges one extra copy of
the first-coordinate variance for the leaf that the optimum deletes. -/
theorem centered_elastic_eq (v : ι → ℚ × ℚ) (w : ι → ℝ) (sum : ∑ i, w i = 1) :
    let h (i : ι) (port : Vertex) : ℝ := lift (v i) port
    (∑ i, w i * star.elastic (star.current \ (Context.root : Context (Fin 3)).broken)
        (fun port => h i port - LoadSimplex.meanLift w h port)) =
      2 * variance w (fun i => (v i).1) + variance w (fun i => (v i).2) := by
  let x : ι → ℝ := fun i => (v i).1
  let y : ι → ℝ := fun i => (v i).2
  let h (i : ι) (port : Vertex) : ℝ := lift (v i) port
  change (∑ i, w i * star.elastic Finset.univ
      (fun port => h i port - LoadSimplex.meanLift w h port)) =
    2 * variance w x + variance w y
  have oneZero : (0 : Fin 3) ≠ 1 := by decide
  have twoOne : (2 : Fin 3) ≠ 1 := by decide
  have elastic (i : ι) : star.elastic Finset.univ
      (fun port => h i port - LoadSimplex.meanLift w h port) =
      2 * (x i - average w x) ^ 2 + (y i - average w y) ^ 2 := by
    simp [Instance.elastic, Instance.drop, star, h, lift, LoadSimplex.meanLift,
      Fin.sum_univ_three, average, x, y, oneZero, twoOne]
    ring
  simp_rw [elastic, mul_add, Finset.sum_add_distrib, mul_left_comm (w _) (2 : ℝ),
    ← Finset.mul_sum]
  change 2 * average w (fun i => (x i - average w x) ^ 2) +
    average w (fun i => (y i - average w y) ^ 2) = _
  rw [average_centered_square _ _ sum, average_centered_square _ _ sum]

/-- The root correction in `LoadSimplex.correctedBound` falls below the true
minimum on any such cell, even with the exact vertex values. -/
theorem simplex_corrected_bound_refuses_cell (v : ι → ℚ × ℚ) (w : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1)
    (center : load w (realLoad ∘ v) = minimizer) (j : ι) (different : ((v j).1 : ℝ) ≠ minimizer.1) :
    let h (i : ι) (port : Vertex) : ℝ := lift (v i) port
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧
      average w' (fun i => optimum (realLoad (v i))) -
        (∑ i, w' i * star.elastic (star.current \ (Context.root : Context (Fin 3)).broken)
          (fun port => h i port - LoadSimplex.meanLift w' h port)) < 1 / 5 := by
  obtain ⟨w', positive, total, failed⟩ :=
    rootCorrection_refuses_cell (realLoad ∘ v) w nonneg sum center j different
  refine ⟨w', positive, total, ?_⟩
  have eq := centered_elastic_eq v w' total
  dsimp only at eq ⊢
  rw [eq]
  dsimp only [rootCorrection, Function.comp_apply, realLoad] at failed ⊢
  linarith only [failed]

end

end Max.CollectiveFracture.LoadEquality

/-- info: 'Max.CollectiveFracture.LoadEquality.simplex_corrected_bound_refuses_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.LoadEquality.simplex_corrected_bound_refuses_cell
