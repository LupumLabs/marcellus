import Max.BackwardEuler.BackwardEulerLaplaceMixture
import Max.BackwardEuler.BackwardEulerMixture
import Max.Remeshing.RemeshingProjectionContraction

/-! # Exact-flow read caps for chronological backward Euler words

Fix the initial state and the read. The admissible final states form a convex
set. Pulling that set back through the remaining linear steps lets us replace
each step by a convex combination of exact flows. The exact durations can be
restricted independently at each occurrence of the replayed word.
-/

namespace Max.LossRelative

open Set
open scoped InnerProductSpace NNReal

open Max.RemeshingProjectionPowers (drop)
open Max.RemeshingProjectionContraction (read_sq_le_segment)

set_option autoImplicit false
noncomputable section

variable {ι M : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace the duration at each occurrence while retaining the replayed mode. -/
def exactScheduleWord (w : List (M × ℝ≥0)) (t : Fin w.length → ℝ≥0) : List (M × ℝ≥0) :=
  List.ofFn fun i => ((w.get i).1, t i)

private theorem exactScheduleWord_modes (w : List (M × ℝ≥0)) (t : Fin w.length → ℝ≥0) :
    (exactScheduleWord w t).map Prod.fst = w.map Prod.fst := by
  calc
    _ = (List.ofFn w.get).map Prod.fst := by
      simp only [exactScheduleWord, List.map_ofFn, Function.comp_def]
    _ = _ := by rw [List.ofFn_get]

private theorem word_mem_of_step_mem (G : M → Matrix ι ι ℝ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s) (x : EuclideanSpace ℝ ι)
    (w : List (M × ℝ≥0)) (domain : Fin w.length → Set ℝ≥0)
    (stepMem : ∀ i : Fin w.length, implicitEuler (G (w.get i).1) (w.get i).2 ∈
      convexHull ℝ (exactFlow (G (w.get i).1) '' domain i))
    (exactMem : ∀ t : (i : Fin w.length) → domain i,
      wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2)
        (exactScheduleWord w fun i => (t i).1) x ∈ s) :
    wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w x ∈ s := by
  let exactStep := fun k : M × ℝ≥0 => exactFlow (G k.1) k.2
  let eulerStep := fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2
  induction w generalizing x with
  | nil =>
      simpa only [exactScheduleWord, List.ofFn_zero, wordMap, LinearMap.id_apply] using
        exactMem (fun i => i.elim0)
  | cons k tail ih =>
      let finish := (wordMap eulerStep tail).comp (LinearMap.applyₗ (R := ℝ) x)
      have exactStepsInPreimage : exactFlow (G k.1) '' domain 0 ⊆ finish ⁻¹' s := by
        rintro _ ⟨t, ht, rfl⟩
        refine ih (exactStep (k.1, t) x) (fun i => domain i.succ) (fun i => stepMem i.succ) ?_
        intro u
        simpa only [exactScheduleWord, List.ofFn_succ, List.get_cons_zero, List.get_cons_succ',
          Fin.cons_zero, Fin.cons_succ, wordMap, LinearMap.comp_apply, exactStep] using
          exactMem (Fin.cons ⟨t, ht⟩ u)
      exact convexHull_min exactStepsInPreimage (hs.linear_preimage finish) (stepMem 0)

omit [DecidableEq ι] in
private theorem readCap_convex (g x : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {y | ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2)} := by
  refine convex_iff_add_mem.mpr ?_
  intro a ha b hb t u ht hu htu
  have hu' : u = 1 - t := by linarith
  subst u
  exact read_sq_le_segment g x a b hc ht (by linarith) ha hb

/-- Per-occurrence mixtures in the closed windows `[0, H i]` put the replayed
Euler endpoint in the convex hull of exact endpoints from independent choices
of durations in those windows. A finite normalized mixture gives `stepMem i`
by `mem_convexHull_of_exists_fintype`. -/
theorem implicitEuler_word_apply_mem_convexHull_exactFlow_bounded (G : M → Matrix ι ι ℝ)
    (w : List (M × ℝ≥0)) (H : Fin w.length → ℝ≥0) (x : EuclideanSpace ℝ ι)
    (stepMem : ∀ i : Fin w.length, implicitEuler (G (w.get i).1) (w.get i).2 ∈
      convexHull ℝ (exactFlow (G (w.get i).1) '' Iic (H i))) :
    wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w x ∈ convexHull ℝ
      (range fun t : (i : Fin w.length) → Iic (H i) =>
        wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2)
          (exactScheduleWord w fun i => (t i).1) x) := by
  refine word_mem_of_step_mem G (convex_convexHull ℝ _) x w (fun i => Iic (H i)) stepMem ?_
  intro t
  exact subset_convexHull ℝ _ (mem_range_self t)

/-- A squared-read cap for every exact schedule in the closed windows of a
replayed word also holds at its backward Euler endpoint. -/
theorem implicitEuler_word_read_sq_le_of_bounded_exactCap (G : M → Matrix ι ι ℝ)
    (g x : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c)
    (w : List (M × ℝ≥0)) (H : Fin w.length → ℝ≥0)
    (stepMem : ∀ i : Fin w.length, implicitEuler (G (w.get i).1) (w.get i).2 ∈
      convexHull ℝ (exactFlow (G (w.get i).1) '' Iic (H i)))
    (exactCap : ∀ t : (i : Fin w.length) → Iic (H i),
      let A := wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2)
        (exactScheduleWord w fun i => (t i).1)
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x) :
    let B := wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w
    ⟪g, B x - x⟫_ℝ ^ 2 ≤ c * drop B x := by
  refine convexHull_min ?_ (readCap_convex g x hc)
    (implicitEuler_word_apply_mem_convexHull_exactFlow_bounded G w H x stepMem)
  rintro _ ⟨t, rfl⟩
  exact exactCap t

/-- A backward Euler word lands in the convex hull of exact-flow endpoints
with the same ordered modes and arbitrary nonnegative durations. -/
theorem implicitEuler_word_apply_mem_convexHull_exactFlow (G : M → Matrix ι ι ℝ)
    (psd : ∀ m, (G m).PosSemidef) (w : List (M × ℝ≥0)) (x : EuclideanSpace ℝ ι) :
    wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w x ∈ convexHull ℝ
      {y | ∃ u : List (M × ℝ≥0), u.map Prod.fst = w.map Prod.fst ∧
        wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2) u x = y} := by
  refine word_mem_of_step_mem G (convex_convexHull ℝ _) x w (fun _ => univ) ?_ ?_
  · intro i
    rw [image_univ]
    exact implicitEuler_mem_convexHull_exactFlow (psd (w.get i).1) (w.get i).2
  · intro t
    exact subset_convexHull ℝ _ ⟨_, exactScheduleWord_modes w _, rfl⟩

/-- For positive semidefinite generators, a squared-read cap for all exact
durations of a given mode sequence also holds for the backward Euler word. -/
theorem implicitEuler_word_read_sq_le_of_exactCap (G : M → Matrix ι ι ℝ)
    (psd : ∀ m, (G m).PosSemidef) (g x : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c)
    (w : List (M × ℝ≥0))
    (exactCap : ∀ u : List (M × ℝ≥0), u.map Prod.fst = w.map Prod.fst →
      let A := wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2) u
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x) :
    let B := wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w
    ⟪g, B x - x⟫_ℝ ^ 2 ≤ c * drop B x := by
  refine convexHull_min ?_ (readCap_convex g x hc)
    (implicitEuler_word_apply_mem_convexHull_exactFlow G psd w x)
  rintro _ ⟨u, sameModes, rfl⟩
  exact exactCap u sameModes

/-- A cap at the specified initial state for every exact-flow word of the supplied
modes and arbitrary nonnegative durations transfers unchanged to every chronological
backward Euler word. Each generator is positive semidefinite and has rank at most two. -/
theorem implicitEuler_word_read_sq_le_of_exactFlow (G : M → Matrix ι ι ℝ)
    (psd : ∀ m, (G m).PosSemidef) (rank : ∀ m, (G m).rank ≤ 2)
    (g x : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c)
    (exactCap : ∀ u : List (M × ℝ≥0),
      let A := wordMap (fun k : M × ℝ≥0 => exactFlow (G k.1) k.2) u
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x)
    (w : List (M × ℝ≥0)) :
    let B := wordMap (fun k : M × ℝ≥0 => implicitEuler (G k.1) k.2) w
    ⟪g, B x - x⟫_ℝ ^ 2 ≤ c * drop B x := by
  refine word_mem_of_step_mem G (readCap_convex g x hc) x w (fun _ => univ) ?_
    (fun t => exactCap (exactScheduleWord w fun i => (t i).1))
  intro i
  rw [image_univ]
  let m := (w.get i).1
  let h := (w.get i).2
  exact convexHull_mono (image_subset_range (exactFlow (G m)) (Iic (2 * h)))
    (implicitEuler_mem_convexHull_exactFlow_of_rank_le_two_within_twice_step (psd m) (rank m) h)

/-- info: 'Max.LossRelative.implicitEuler_word_read_sq_le_of_exactFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_word_read_sq_le_of_exactFlow

/-- info: 'Max.LossRelative.implicitEuler_word_read_sq_le_of_exactCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_word_read_sq_le_of_exactCap

/-- info: 'Max.LossRelative.implicitEuler_word_apply_mem_convexHull_exactFlow_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_word_apply_mem_convexHull_exactFlow_bounded

/-- info: 'Max.LossRelative.implicitEuler_word_read_sq_le_of_bounded_exactCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_word_read_sq_le_of_bounded_exactCap

end

end Max.LossRelative
