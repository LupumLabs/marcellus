import Max.Arithmetic.DirectedRedistribution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Count barriers for atomic directed redistribution

A nonzero subvector of the reduced firing counts can rule out every finite legal
word. Its comparison inventory is computed from the registered target. The barrier
can be checked independently of any legal history leading to that comparison.
-/
namespace Max.DirectedRedistribution.Network
open Finset
open scoped BigOperators
set_option autoImplicit false

variable {V : Type*} [Fintype V]

/-- The registered positive period generates the full integer kernel. -/
structure PeriodRegistration (G : Network V) where
  period : V → ℕ
  positive : ∀ v, 0 < period v
  laplacian_zero : G.laplacian (fun v => (period v : ℤ)) = 0
  generates : ∀ z : V → ℤ, G.laplacian z = 0 → ∃ k : ℤ, ∀ v, z v = k * period v

private theorem lap_add (G : Network V) (x y : V → ℤ) (v : V) :
    G.laplacian (fun j => x j + y j) v = G.laplacian x v + G.laplacian y v := by
  simp only [laplacian, mul_add, sum_add_distrib]
  ring

private theorem lap_sub (G : Network V) (x y : V → ℤ) (v : V) :
    G.laplacian (fun j => x j - y j) v = G.laplacian x v - G.laplacian y v := by
  simp only [laplacian, mul_sub, sum_sub_distrib]
  ring

/-- A reduced nonnegative script is least among all nonnegative scripts for its
displacement. A positive entry below the period is sufficient for reduction. -/
theorem PeriodRegistration.reduced_le {G : Network V} (P : G.PeriodRegistration)
    (r w : V → ℕ) (reduced : ∃ j, r j < P.period j)
    (same : ∀ j, G.laplacian (fun u => (w u : ℤ)) j = G.laplacian (fun u => (r u : ℤ)) j) :
    ∀ v, r v ≤ w v := by
  let z (u : V) := (w u : ℤ) - r u
  have hz : G.laplacian z = 0 := by
    funext j
    simp [z, lap_sub, same j]
  obtain ⟨k, hk⟩ := P.generates z hz
  have nonneg : 0 ≤ k := by
    by_contra! neg
    obtain ⟨j, hj⟩ := reduced
    have val := hk j
    change (w j : ℤ) - r j = k * P.period j at val
    have bound : k * (P.period j : ℤ) ≤ - (P.period j : ℤ) := by
      calc
        _ ≤ (-1 : ℤ) * P.period j := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
        _ = _ := by ring
    omega
  intro v
  have eq := hk v
  have pos := mul_nonneg nonneg (Int.natCast_nonneg (P.period v))
  change (w v : ℤ) - r v = k * P.period v at eq
  omega

private theorem lap_scale (G : Network V) (k : ℤ) (z : V → ℤ) (v : V) :
    G.laplacian (fun u => k * z u) v = k * G.laplacian z v := by
  have incoming : (∑ u, (G.amount u v : ℤ) * (k * z u)) =
      k * ∑ u, (G.amount u v : ℤ) * z u := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  simp only [laplacian, incoming]
  ring

/-- Shift a signed script by a large enough period, then minimize the sum of
counts among its nonnegative representatives. Removing a period from an
unreduced minimizer would strictly lower that sum. -/
theorem PeriodRegistration.exists_reduced [Nonempty V] {G : Network V} (P : G.PeriodRegistration)
    (z : V → ℤ) : ∃ r : V → ℕ,
      (∀ v, G.laplacian (fun u => (r u : ℤ)) v = G.laplacian z v) ∧
        ∃ j, r j < P.period j := by
  classical
  obtain ⟨m, _, least⟩ := univ.exists_min_image z univ_nonempty
  let k : ℤ := max 0 (-z m)
  let lift (v : V) := (z v + k * P.period v).toNat
  have lift_cast : (fun v => (lift v : ℤ)) = fun v => z v + k * P.period v := by
    funext v
    apply Int.toNat_of_nonneg
    have one : (1 : ℤ) ≤ P.period v := by exact_mod_cast P.positive v
    have growth : k ≤ k * P.period v := by
      simpa using (mul_le_mul_of_nonneg_left one (show 0 ≤ k from le_max_left ..))
    have lowest := least v (mem_univ v)
    have covers : -z m ≤ k := le_max_right ..
    omega
  let good (n : ℕ) : Prop := ∃ a : V → ℕ, (∑ v, a v) = n ∧
    ∀ v, G.laplacian (fun u => (a u : ℤ)) v = G.laplacian z v
  have any : ∃ n, good n := by
    refine ⟨_, lift, rfl, fun v => ?_⟩
    rw [lift_cast, lap_add, lap_scale, congrFun P.laplacian_zero v]
    simp
  obtain ⟨r, size, balance⟩ := Nat.find_spec any
  refine ⟨r, balance, ?_⟩
  by_contra! large
  let q (v : V) := r v - P.period v
  have castq : (fun v => (q v : ℤ)) = fun v => (r v : ℤ) - P.period v := by
    funext v
    exact_mod_cast Nat.cast_sub (large v)
  have less : (∑ v, q v) < ∑ v, r v := by
    apply sum_lt_sum (fun v _ => Nat.sub_le _ _)
    exact ⟨m, mem_univ _, Nat.sub_lt (lt_of_lt_of_le (P.positive m) (large m)) (P.positive m)⟩
  have another : good (∑ v, q v) := by
    refine ⟨q, rfl, fun v => ?_⟩
    rw [castq, lap_sub, congrFun P.laplacian_zero v, balance]
    simp
  have minimal := Nat.find_min' any another
  omega

variable [DecidableEq V]

private theorem lap_unit (G : Network V) (a v : V) :
    G.laplacian (fun u => if u = a then 1 else 0) v = - G.displacement a v := by
  simp only [laplacian, displacement, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
  by_cases h : v = a
  · subst v
    simp
  · simp [h]

/-- Final inventory is the initial inventory minus the Laplacian of the word's
actual counts, for every finite word. -/
theorem run_eq_sub_laplacian_counts (G : Network V) (s : V → ℤ) (word : List V) (v : V) :
    G.run s word v = s v - G.laplacian (fun u => (word.count u : ℤ)) v := by
  induction word generalizing s with
  | nil => simp [run, laplacian]
  | cons a word ih =>
    have counts : (fun u => ((a :: word).count u : ℤ)) =
        fun u => (word.count u : ℤ) + (if u = a then 1 else 0) := by
      funext u
      by_cases h : u = a <;> simp [h, Ne.symm]
    rw [run, ih, counts, lap_add, lap_unit]
    change s v + G.displacement a v - _ = _
    omega

/-- A subvector of the actual counts of any nonempty legal execution has an
enabled pending vertex in its comparison inventory. The induction finds the
first firing whose removal would leave too few copies of its own vertex. -/
theorem legal_word_pending_enabled (G : Network V) (s : V → ℤ) (word : List V)
    (legal : G.Legal s word) (t : V → ℕ) (nonzero : ∃ v, 0 < t v)
    (bounds : ∀ v, t v ≤ word.count v) :
    ∃ v, 0 < t v ∧ (G.degree v : ℤ) ≤
      G.run s word v + G.laplacian (fun u => (t u : ℤ)) v := by
  induction word generalizing s with
  | nil =>
    obtain ⟨v, positive⟩ := nonzero
    have zero := bounds v
    simp at zero
    omega
  | cons a word ih =>
    by_cases fits : t a ≤ word.count a
    · have tailBounds (v : V) : t v ≤ word.count v := by
        by_cases h : v = a
        · simpa [h] using fits
        · simpa [List.count_cons, h, Ne.symm h] using bounds v
      exact ih (G.step s a) legal.2 tailBounds
    · have own : t a = (a :: word).count a := by
        have lim := bounds a
        simp only [List.count_cons_self] at lim ⊢
        omega
      have tailIncoming : (∑ u, (G.amount u a : ℤ) * t u) ≤
          ∑ u, (G.amount u a : ℤ) * ((a :: word).count u : ℕ) := by
        apply sum_le_sum
        intro u _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast bounds u) (Int.natCast_nonneg _)
      have lapBound : G.laplacian (fun u => ((a :: word).count u : ℤ)) a ≤
          G.laplacian (fun u => (t u : ℤ)) a := by
        simp only [laplacian]
        rw [own]
        omega
      refine ⟨a, by omega, ?_⟩
      rw [run_eq_sub_laplacian_counts]
      linarith [legal.1]

/-- The pending quota fits in the reduced script, and every pending vertex is
strictly below threshold in the signed comparison inventory. -/
def PendingBarrier (G : Network V) (target : V → ℤ) (r t : V → ℕ) : Prop :=
  (∃ v, 0 < t v) ∧ (∀ v, t v ≤ r v) ∧
  ∀ v, 0 < t v → target v + G.laplacian (fun u => (t u : ℤ)) v < G.degree v

instance (G : Network V) (target : V → ℤ) (r t : V → ℕ) :
    Decidable (G.PendingBarrier target r t) :=
  inferInstanceAs (Decidable ((∃ v, 0 < t v) ∧ (∀ v, t v ≤ r v) ∧
    ∀ v, 0 < t v → target v + G.laplacian (fun u => (t u : ℤ)) v < G.degree v))

/-- A checked barrier rules out legal words of every length, including words
whose counts add positive multiples of the registered kernel period. -/
theorem pendingBarrier_unreachable (G : Network V) (P : G.PeriodRegistration)
    (s target : V → ℤ) (r t : V → ℕ)
    (balance : ∀ v, G.laplacian (fun u => (r u : ℤ)) v = s v - target v)
    (reduced : ∃ j, r j < P.period j) (barrier : G.PendingBarrier target r t) :
    ¬ G.Reachable s target := by
  rintro ⟨word, legal, ends⟩
  have same (v : V) : G.laplacian (fun u => (word.count u : ℤ)) v =
      G.laplacian (fun u => (r u : ℤ)) v := by
    have endpoint := G.run_eq_sub_laplacian_counts s word v
    rw [ends] at endpoint
    rw [balance]
    omega
  have countBound := P.reduced_le r word.count reduced same
  obtain ⟨v, pending, enabled⟩ := G.legal_word_pending_enabled s word legal t barrier.1
    (fun u => (barrier.2.1 u).trans (countBound u))
  rw [ends] at enabled
  exact (not_le_of_gt (barrier.2.2 v pending)) enabled

/-- Finite-coordinate check over the original unreserved endpoints, named
reserve, reduced script, and nonzero remaining counts. -/
def checkBarrier {n : ℕ} (G : Network (Fin n)) (P : G.PeriodRegistration)
    (x y reserve r t : Fin n → ℕ) : Bool :=
  decide ((∀ v, G.laplacian (fun u => (r u : ℤ)) v = (x v : ℤ) - y v) ∧
    (∃ j, r j < P.period j) ∧ G.PendingBarrier (inventory y reserve) r t)

/-- A full copy of the registered period is never a reduced script. -/
theorem checkBarrier_whole_period {n : ℕ} (G : Network (Fin n)) (P : G.PeriodRegistration)
    (x y reserve t : Fin n → ℕ) : G.checkBarrier P x y reserve P.period t = false := by
  simp [checkBarrier]

theorem checkBarrier_sound {n : ℕ} (G : Network (Fin n)) (P : G.PeriodRegistration)
    (x y reserve r t : Fin n → ℕ) (passes : G.checkBarrier P x y reserve r t = true) :
    ¬ G.Reachable (inventory x reserve) (inventory y reserve) := by
  simp only [checkBarrier, decide_eq_true_eq] at passes
  apply G.pendingBarrier_unreachable P _ _ r t _ passes.2.1 passes.2.2
  intro v
  rw [passes.1 v]
  simp [inventory]

theorem checkBarrier_not_universal {n : ℕ} (G : Network (Fin n)) (P : G.PeriodRegistration)
    (x y reserve r t : Fin n → ℕ) (passes : G.checkBarrier P x y reserve r t = true) :
    ¬ G.Universal reserve := by
  have failure := G.checkBarrier_sound P x y reserve r t passes
  simp only [checkBarrier, decide_eq_true_eq] at passes
  intro universal
  exact failure (universal x y ⟨fun u => (r u : ℤ), funext passes.1⟩)

/-- Bounded greedy replay either realizes the exact requested counts or leaves
a nonzero blocked remainder. The number of pending firings decreases at each step. -/
theorem schedule_or_pendingBarrier (G : Network V) (target : V → ℤ) (r : V → ℕ) :
    (∃ word : List V, G.Legal (fun v => target v + G.laplacian (fun u => (r u : ℤ)) v) word ∧
      G.run (fun v => target v + G.laplacian (fun u => (r u : ℤ)) v) word = target ∧
      ∀ v, word.count v = r v) ∨ ∃ t, G.PendingBarrier target r t := by
  classical
  let state (q : V → ℕ) (v : V) := target v + G.laplacian (fun u => (q u : ℤ)) v
  suffices rec : ∀ n (q : V → ℕ), (∑ u, q u) = n →
      (∃ word : List V, G.Legal (state q) word ∧ G.run (state q) word = target ∧
        ∀ v, word.count v = q v) ∨ ∃ t, G.PendingBarrier target q t from rec _ r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q mass
    by_cases nonzero : ∃ v, 0 < q v
    · by_cases enabled : ∃ v, 0 < q v ∧ (G.degree v : ℤ) ≤ state q v
      · obtain ⟨a, pending, mayFire⟩ := enabled
        let remaining (u : V) := if u = a then q u - 1 else q u
        have count_eq (u : V) : q u = remaining u + (if u = a then 1 else 0) := by
          by_cases eq : u = a
          · subst u
            simp only [remaining, if_true]
            omega
          · simp [remaining, eq]
        have count_cast : (fun u => (q u : ℤ)) = fun u =>
            (remaining u : ℤ) + (if u = a then 1 else 0) := by
          funext u
          by_cases eq : u = a <;> simpa [eq] using
            congrArg (fun k : ℕ => (k : ℤ)) (count_eq u)
        have drop : (∑ u, remaining u) < n := by
          have one : (∑ u, q u) = (∑ u, remaining u) + 1 := by
            calc
              _ = ∑ u, (remaining u + if u = a then 1 else 0) :=
                sum_congr rfl (fun u _ => count_eq u)
              _ = _ := by simp [sum_add_distrib]
          omega
        have stepState : G.step (state q) a = state remaining := by
          funext v
          change target v + G.laplacian (fun u => (q u : ℤ)) v + G.displacement a v =
            target v + G.laplacian (fun u => (remaining u : ℤ)) v
          rw [count_cast, lap_add, lap_unit]
          omega
        rcases ih _ drop remaining rfl with ⟨word, legal, ends, counts⟩ | ⟨t, pos, bounds, blocked⟩
        · left
          refine ⟨a :: word, ⟨mayFire, ?_⟩, ?_, ?_⟩
          · rw [stepState]
            exact legal
          · simpa only [run, stepState] using ends
          · intro v
            by_cases eq : v = a
            · subst v
              simpa [counts] using (count_eq a).symm
            · simpa [eq, Ne.symm eq, counts] using (count_eq v).symm
        · right
          refine ⟨t, pos, ?_, blocked⟩
          intro v
          exact (bounds v).trans (by have := count_eq v; omega)
      · exact Or.inr ⟨q, nonzero, fun _ => le_rfl, fun v pos =>
          lt_of_not_ge (fun ready => enabled ⟨v, pos, ready⟩)⟩
    · have all_zero (v : V) : q v = 0 := by
        have not_pos : ¬ 0 < q v := fun h => nonzero ⟨v, h⟩
        omega
      have emptyState : state q = target := by
        funext v
        simp [state, all_zero, laplacian]
      exact Or.inl ⟨[], trivial, emptyState, fun v => by simp [all_zero]⟩

/-- Every reachable reduced transfer has a legal word with exactly its reduced
counts. The bounded replay and all-word barrier prove this without altering the
given physical execution. -/
theorem reachable_iff_reduced_word (G : Network V) (P : G.PeriodRegistration)
    (s target : V → ℤ) (r : V → ℕ)
    (balance : ∀ v, G.laplacian (fun u => (r u : ℤ)) v = s v - target v)
    (reduced : ∃ j, r j < P.period j) :
    G.Reachable s target ↔ ∃ word, G.Legal s word ∧ G.run s word = target ∧
      ∀ v, word.count v = r v := by
  constructor
  · intro reachable
    rcases G.schedule_or_pendingBarrier target r with ⟨w, legal, ends, counts⟩ | ⟨t, barrier⟩
    · have initial : (fun v => target v + G.laplacian (fun u => (r u : ℤ)) v) = s := by
        funext v
        rw [balance v]
        omega
      rw [initial] at legal ends
      exact ⟨w, legal, ends, counts⟩
    · exact (G.pendingBarrier_unreachable P s target r t balance reduced barrier reachable).elim
  · rintro ⟨w, legal, ends, _⟩
    exact ⟨w, legal, ends⟩

/-- Once the original balance and reduced coordinate are fixed, the negative
receipt is complete for the named ordered transfer. -/
theorem checkBarrier_exists_iff_unreachable {n : ℕ} (G : Network (Fin n))
    (P : G.PeriodRegistration) (x y reserve r : Fin n → ℕ)
    (balance : ∀ v, G.laplacian (fun u => (r u : ℤ)) v = (x v : ℤ) - y v)
    (reduced : ∃ j, r j < P.period j) :
    (∃ t, G.checkBarrier P x y reserve r t = true) ↔
      ¬ G.Reachable (inventory x reserve) (inventory y reserve) := by
  constructor
  · rintro ⟨t, passes⟩
    exact G.checkBarrier_sound P x y reserve r t passes
  · intro unreachable
    rcases G.schedule_or_pendingBarrier (inventory y reserve) r with ⟨w, legal, ends, _⟩ | ⟨t, barrier⟩
    · have initial : (fun v => inventory y reserve v + G.laplacian (fun u => (r u : ℤ)) v) =
          inventory x reserve := by
        funext v
        rw [balance]
        simp only [inventory]
        omega
      rw [initial] at legal ends
      exact (unreachable ⟨w, legal, ends⟩).elim
    · refine ⟨t, ?_⟩
      simpa only [checkBarrier, decide_eq_true_eq] using And.intro balance (And.intro reduced barrier)

/-- Existence of an accepted reduced script and remainder is equivalent to
algebraic equivalence together with failure of the original reserved transfer. -/
theorem checkBarrier_complete {n : ℕ} (G : Network (Fin n)) (P : G.PeriodRegistration)
    (x y reserve : Fin n → ℕ) :
    (∃ r t, G.checkBarrier P x y reserve r t = true) ↔
      G.Equivalent x y ∧ ¬ G.Reachable (inventory x reserve) (inventory y reserve) := by
  constructor
  · rintro ⟨r, t, passes⟩
    have failed := G.checkBarrier_sound P x y reserve r t passes
    simp only [checkBarrier, decide_eq_true_eq] at passes
    exact ⟨⟨fun v => (r v : ℤ), funext passes.1⟩, failed⟩
  · rintro ⟨⟨z, hz⟩, failed⟩
    by_cases inhabited : Nonempty (Fin n)
    · letI := inhabited
      obtain ⟨r, balance, reduced⟩ := P.exists_reduced z
      have original (v : Fin n) : G.laplacian (fun u => (r u : ℤ)) v = (x v : ℤ) - y v :=
        (balance v).trans (congrFun hz v)
      exact ⟨r, (G.checkBarrier_exists_iff_unreachable P x y reserve r original reduced).mpr failed⟩
    · have same : inventory x reserve = inventory y reserve := by
        funext v
        exact (inhabited ⟨v⟩).elim
      exact (failed ⟨[], trivial, same⟩).elim

/-- A single named transfer suffices to witness failure of universality, and
every insufficient reserve has such a barrier. -/
theorem checkBarrier_exists_iff_not_universal {n : ℕ} (G : Network (Fin n))
    (P : G.PeriodRegistration) (reserve : Fin n → ℕ) :
    (∃ x y r t, G.checkBarrier P x y reserve r t = true) ↔ ¬ G.Universal reserve := by
  constructor
  · rintro ⟨x, y, r, t, checked⟩
    exact G.checkBarrier_not_universal P x y reserve r t checked
  · intro failure
    by_contra! none
    apply failure
    intro x y equivalent
    by_contra missing
    obtain ⟨r, t, accepted⟩ := (G.checkBarrier_complete P x y reserve).mpr ⟨equivalent, missing⟩
    exact (none x y r t) accepted

namespace BarrierControls

/-- Vertex zero sends three chips to vertex one, which sends five back. -/
def spentNetwork : Network (Fin 2) where
  amount := ![![0, 3], ![5, 0]]
  loopless := by decide +kernel

def spentReserve : Fin 2 → ℕ := ![0, 5]
def spentStart : Fin 2 → ℕ := ![0, 1]
def spentTarget : Fin 2 → ℕ := ![1, 0]
def spentReduced : Fin 2 → ℕ := ![3, 2]
def spentRemainder : Fin 2 → ℕ := ![2, 1]

/-- In the integer kernel, 3z₀ = 5z₁. The scalar 2z₁ − z₀ recovers the
coefficient of the period (5, 3). -/
def spentPeriod : spentNetwork.PeriodRegistration where
  period := ![5, 3]
  positive := by decide +kernel
  laplacian_zero := by decide +kernel
  generates := by
    intro z hz
    have row0 := congrFun hz 0
    norm_num [laplacian, degree, spentNetwork, Fin.sum_univ_succ] at row0
    refine ⟨2 * z 1 - z 0, fun v => ?_⟩
    fin_cases v <;> norm_num <;> omega

/-- Every nonzero script has an enabled pending first firing at its canonical
source plus reserve, even before restricting to reduced scripts. -/
theorem spent_first_move (r : Fin 2 → ℕ) (nonzero : ∃ v, 0 < r v) :
    ∃ v, 0 < r v ∧ (spentNetwork.degree v : ℤ) ≤
      max (spentNetwork.laplacian (fun u => (r u : ℤ)) v) 0 + spentReserve v := by
  by_cases one : 0 < r 1
  · refine ⟨1, one, ?_⟩
    have degree1 : spentNetwork.degree 1 = 5 := by decide +kernel
    rw [degree1]
    change (5 : ℤ) ≤ max _ 0 + 5
    omega
  · have off : r 1 = 0 := by omega
    have still : 0 < r 0 := by
      obtain ⟨v, pos⟩ := nonzero
      fin_cases v
      · exact pos
      · exact (one pos).elim
    refine ⟨0, still, ?_⟩
    have degree0 : spentNetwork.degree 0 = 3 := by decide +kernel
    have action : spentNetwork.laplacian (fun u => (r u : ℤ)) 0 = 3 * r 0 := by
      norm_num [laplacian, degree, spentNetwork, Fin.sum_univ_succ, off]
    rw [degree0, action]
    change (3 : ℤ) ≤ max (3 * (r 0 : ℤ)) 0 + 0
    omega

theorem spent_barrier :
    spentNetwork.checkBarrier spentPeriod spentStart spentTarget spentReserve
      spentReduced spentRemainder = true ∧
    spentNetwork.checkBarrier spentPeriod spentStart spentTarget spentReserve
      spentReduced spentReduced = false ∧
    spentNetwork.checkBarrier spentPeriod spentStart spentTarget spentReserve
      spentReduced (fun _ => 0) = false := by
  decide +kernel

theorem spent_reserve_not_universal : ¬ spentNetwork.Universal spentReserve :=
  spentNetwork.checkBarrier_not_universal spentPeriod spentStart spentTarget spentReserve
    spentReduced spentRemainder spent_barrier.1

/-- The actual replay ends below the reserve on vertex one. Restoring the
canonical residual source allows the named suffix to run. -/
theorem spent_trajectory :
    spentNetwork.Legal (inventory spentStart spentReserve) [1, 0] ∧
    spentNetwork.run (inventory spentStart spentReserve) [1] = ![5, 1] ∧
    spentNetwork.run (inventory spentStart spentReserve) [1, 0] = ![2, 4] ∧
    spentNetwork.run (inventory spentStart spentReserve) [1, 0] 1 < spentReserve 1 ∧
    spentNetwork.Reachable (inventory ![1, 0] spentReserve) (inventory ![0, 1] spentReserve) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ⟨[1, 0, 0], ?_, ?_⟩⟩
  · simp only [Legal]
    decide +kernel
  · simp only [Legal]
    decide +kernel
  · decide +kernel

end BarrierControls

end Max.DirectedRedistribution.Network
