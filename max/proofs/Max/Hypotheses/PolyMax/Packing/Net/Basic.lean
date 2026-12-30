import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Nested dyadic nets in finite metric sets

Start below every pairwise distance. At each doubling, retain a maximal
separated subset of the preceding net. This gives simultaneous nets for
all integer scales, with strict separation and covering radius less
than twice the separation scale.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Filter Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X]

def scale (k : ℤ) : ℝ := (2 : ℝ)^k

theorem scale_pos (k : ℤ) : 0 < scale k := zpow_pos (by norm_num : (0:ℝ) < 2) _

theorem scale_mono : StrictMono scale := zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)

theorem scale_succ (k : ℤ) : scale (k+1) = 2 * scale k := by
  unfold scale
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm]

def Separated (s : Finset X) (k : ℤ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → scale k < dist x y

structure Net (P : Finset X) (S : ℤ → Finset X) : Prop where
  nested : Antitone S
  sub : ∀ k, S k ⊆ P
  separated : ∀ k, Separated (S k) k
  cover : ∀ k, ∀ x ∈ P, ∃ y ∈ S k, dist x y < 2 * scale k

theorem Net.nonempty {P : Finset X} {S : ℤ → Finset X} (h : Net P S)
    (ne : P.Nonempty) (k : ℤ) : (S k).Nonempty := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy, _⟩ := h.cover k x hx
  exact ⟨y, hy⟩

private theorem separated_below (P : Finset X) : ∃ k : ℤ, Separated P k := by
  suffices ∀ᶠ k in (atBot : Filter ℤ), Separated P k from this.exists
  unfold Separated
  refine (eventually_all_finset P).mpr fun x _ => (eventually_all_finset P).mpr fun y _ => ?_
  by_cases e : x = y
  · simp [e]
  obtain ⟨k, lo, _⟩ := exists_mem_Ico_zpow (dist_pos.mpr e) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_lt_atBot k] with j hj _ using (scale_mono hj).trans_le lo

private theorem coarsen (s : Finset X) (k : ℤ) :
    ∃ t ⊆ s, Separated t k ∧ ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ scale k := by
  classical
  let A := s.powerset.filter fun t => Separated t k
  have ne : A.Nonempty := ⟨∅, by simp [A, Separated]⟩
  obtain ⟨t, ht, best⟩ := A.exists_max_image Finset.card ne
  obtain ⟨sub, sep⟩ := mem_filter.mp ht
  have st := mem_powerset.mp sub
  refine ⟨t, st, sep, fun x hx => ?_⟩
  by_contra! far
  have out : x ∉ t := fun h => (far x h).not_ge (by simpa using (scale_pos k).le)
  have add : Separated (insert x t) k := by
    intro a hA b hB diff
    rcases mem_insert.mp hA with rfl | ha
    · rcases mem_insert.mp hB with rfl | hb
      · exact (diff rfl).elim
      exact far _ hb
    rcases mem_insert.mp hB with rfl | hb
    · rw [dist_comm]
      exact far _ ha
    exact sep a ha b hb diff
  have h := best (insert x t)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx st), add⟩)
  rw [card_insert_of_notMem out] at h
  omega

/-- The construction uses only finite maximality, with no assumption on
the geometry or the number of sites. -/
theorem exists_net (P : Finset X) : ∃ S, Net P S := by
  obtain ⟨k, init⟩ := separated_below P
  choose next hn using (coarsen (X := X))
  let T : ℕ → Finset X := Nat.rec P (fun i t => next t (k + (i:ℤ) + 1))
  have step (i : ℕ) : T (i+1) = next (T i) (k + (i:ℤ) + 1) := rfl
  have dec : Antitone T := antitone_nat_of_succ_le fun i => (hn (T i) (k + i + 1)).1
  have sep (i : ℕ) : Separated (T i) (k+i) := by
    cases i with
    | zero => simpa [T] using init
    | succ j =>
      rw [step, Int.natCast_succ, ← add_assoc]
      exact (hn _ _).2.1
  have cov (i : ℕ) : ∀ x ∈ P, ∃ y ∈ T i, dist x y < 2 * scale (k+i) := by
    induction i with
    | zero =>
      intro x hx
      exact ⟨x, hx, by rw [dist_self]; exact mul_pos (by norm_num) (scale_pos _)⟩
    | succ i ih =>
      intro x hx
      obtain ⟨y, hy, near⟩ := ih x hx
      obtain ⟨z, hz, small⟩ := (hn (T i) (k+i+1)).2.2 y hy
      refine ⟨z, hz, ?_⟩
      rw [Int.natCast_succ, ← add_assoc, scale_succ]
      rw [scale_succ] at small
      linarith [dist_triangle x y z]
  refine ⟨fun j => T (j-k).toNat, fun _ _ h => dec (by omega),
    fun _ => dec (Nat.zero_le _), ?_, ?_⟩
  · intro j x hx y hy ne
    exact lt_of_le_of_lt (scale_mono.monotone (show j ≤ k + ((j-k).toNat : ℤ) by omega))
      (sep _ x hx y hy ne)
  intro j x hx
  by_cases h : k ≤ j
  · have eq : k + ((j-k).toNat : ℤ) = j := by omega
    simpa only [eq] using cov (j-k).toNat x hx
  rw [show (j-k).toNat = 0 by omega]
  exact ⟨x, hx, by rw [dist_self]; exact mul_pos (by norm_num) (scale_pos _)⟩

end
end Max.Hypotheses.PolyMax.Packing
