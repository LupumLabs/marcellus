import Max.Hypotheses.PolyMax.Packing.Shells.Growth
import Max.Hypotheses.PolyMax.Packing.Shells.Pigeonhole

/-! # Many disjoint sign-changing shells in every equilibrium ball

Apply the physical doubling bound to both signs of the same field
component. On at least half of the 1600n steps both maxima grow by
at most two, giving the robust witnesses needed for line incidences.
-/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Electrostatics Shells Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

/-- The same component works for every selected ball, with arbitrary real
strengths and no assumptions on regularity of the equilibria. -/
theorem many [NeZero n] (lines : Lines p (fun y => ⟪field p q y, v⟫) L) :
    Many p q (fun y => ⟪field p q y, v⟫) := by
  classical
  intro x eq r hr far
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let w := r / (12800*n)
  have hw : 0 < w := by unfold w; positivity
  let s (k : ℕ) : ℝ := r/8 + k*w
  have start : s 0 = r/8 := by simp [s]
  have stop : s (1600*n) = r/4 := by
    unfold s w
    push_cast
    field_simp
    ring
  have next (k) : s (k+1) = s k + w := by simp [s, add_mul, add_assoc]
  have inc : StrictMono s := strictMono_nat_of_lt_succ fun k => by rw [next]; linarith
  have hlo (k) : r/8 ≤ s k := start.ge.trans (inc.monotone (Nat.zero_le k))
  have positive (k) : 0 < s k := lt_of_lt_of_le (by positivity) (hlo k)
  have hhi (k) (hk : k ≤ 1600*n) : s k ≤ r/4 := (inc.monotone hk).trans_eq stop
  have clear (k) (hk : k ≤ 1600*n) (i) : 2*s k < dist x (p i) := by
    linarith [hhi k hk, far i]
  let A (b : Space) (k : ℕ) := peak p q b x (s k)
  have mono (b) (j) (hj : j < 1600*n) : A b j ≤ A b (j+1) :=
    peak_mono q b (positive j) (inc.monotone (Nat.le_succ j)) (clear _ hj)
  have bound (b) : A b (1600*n) ≤ 2^(400*n) * A b 0 := by
    unfold A
    rw [start, stop]
    exact growth b eq hr far
  have hp : 0 < A v 0 := peak_pos lines eq (positive 0) (clear _ (Nat.zero_le _))
  have hm : 0 < A (-v) 0 := peak_pos (neg_lines lines) eq (positive 0) (clear _ (Nat.zero_le _))
  obtain ⟨S, card, good⟩ := good_steps hp hm (mono v) (mono (-v)) (bound v) (bound (-v))
  refine ⟨S.image s, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inc.injective]
    omega
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    obtain ⟨lt, a, b⟩ := good k hk
    refine ⟨hlo k, hhi k lt.le, signs lines eq (positive k) hw ?_ ?_ ?_⟩
    · rw [← next]
      exact clear _ lt
    · rw [← next]
      exact a
    rw [← next]
    exact b
  · intro t ht u hu ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    change w ≤ |s i - s j|
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg s e)) with lt|lt
    · have e := inc.monotone (show i+1 ≤ j from lt)
      rw [next] at e
      linarith [neg_le_abs (s i - s j)]
    have e := inc.monotone (show j+1 ≤ i from lt)
    rw [next] at e
    linarith [le_abs_self (s i - s j)]

end
end Max.Hypotheses.PolyMax.Packing.Incidence
