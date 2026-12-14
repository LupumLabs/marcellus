import Max.Heat.HarmonicLiftDesignConverse
import Max.Heat.PrefixDesignPadding

/-! Count the distinct response profiles of minimum-length correcting batches.
The minimum is taken over physical probes before order and implementation
are forgotten. -/

namespace Max.HarmonicLiftDesign

open HarmonicLiftBatches HarmonicLiftRobust HarmonicLiftExterior ParityProbes RobustProbes
open PrefixDesign PrefixDesign.Design

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k u t d r : ℕ} {s : Set (Finset Word)}

def Optimal (ask : Q → Word → Prop) (q : Fin k → Q) (s : Set (Finset Word)) (u t : ℕ) : Prop :=
  Corrects (parity ask) q s u t ∧ ∀ j, Batch (parity ask) s j u t → k ≤ j

def bestProfiles (ask : Q → Word → Prop) (n : ℕ) (s : Set (Finset Word)) (u t : ℕ) :
    Set (Multiset (Set Word)) :=
  {p | ∃ k, ∃ q : Fin k → Q, Optimal ask q s u t ∧ profile ask q n = p}

/-- There is no room for a silent probe in an optimal batch. -/
private theorem optimal_iff (model : Represented ask n) (sel : Selects ask n)
    (spec : ∀ {j} {q : Fin j → Q} {T : Design n}, Realizes ask q T →
      (Corrects (parity ask) q s u t ↔ T ∈ feasible n d r))
    {q : Fin k → Q} {T : Design n} (h : Realizes ask q T) :
    Optimal ask q s u t ↔ T ∈ optima n d r ∧ T.cost = k := by
  constructor
  · rintro ⟨corr, best⟩
    have le (S : Design n) (hs : S ∈ feasible n d r) : k ≤ S.cost := by
      obtain ⟨p, hp⟩ := realize sel S
      exact best _ ⟨p, (spec hp).mpr hs⟩
    have ht := (spec h).mp corr
    exact ⟨⟨ht, fun S hs => h.cost_le.trans (le S hs)⟩, le_antisymm h.cost_le (le T ht)⟩
  rintro ⟨⟨ht, best⟩, eq⟩
  refine ⟨(spec h).mpr ht, ?_⟩
  rintro j ⟨p, corr⟩
  obtain ⟨S, hs⟩ := of_represented model p
  exact eq.ge.trans ((best S ((spec hs).mp corr)).trans hs.cost_le)

private theorem profiles_eq (model : Represented ask n) (sel : Selects ask n)
    (spec : ∀ {j} {q : Fin j → Q} {T : Design n}, Realizes ask q T →
      (Corrects (parity ask) q s u t ↔ T ∈ feasible n d r)) :
    bestProfiles ask n s u t = regions '' optima n d r := by
  ext p
  constructor
  · rintro ⟨k, q, best, rfl⟩
    obtain ⟨T, h⟩ := of_represented model q
    exact ⟨T, ((optimal_iff model sel spec h).mp best).1, Eq.symm h⟩
  rintro ⟨T, opt, rfl⟩
  obtain ⟨q, h⟩ := realize sel T
  exact ⟨_, q, (optimal_iff model sel spec h).mpr ⟨opt, rfl⟩, h⟩

theorem known_profiles (model : Represented ask n) (sel : Selects ask n) (b : Fin 2) (u t : ℕ) :
    bestProfiles ask n (pools ↑(words n) b) u t = regions '' optima n (u+2*t+1) 0 := by
  apply profiles_eq model sel
  intro j q T h
  rw [h.pools_iff model]
  simp [feasible]

theorem unrestricted_profiles (model : Represented ask n) (sel : Selects ask n) (u t : ℕ) :
    bestProfiles ask n (unrestricted (words n)) u t =
      regions '' optima n (u+2*t+1) (u+2*t+1) :=
  profiles_eq model sel fun h => h.unrestricted_iff model u t

theorem fixed_profiles (model : Represented ask n) {m : ℕ} (pos : 0 < m) (lt : m < 2^n)
    (b : Fin 2) (u t : ℕ) :
    bestProfiles ask n (fixed (words n) m) u t = bestProfiles ask n (pools ↑(words n) b) u t := by
  have ok := (HarmonicLiftParity.laminar model).compatible
  have eq {j} (q : Fin j → Q) : Corrects (parity ask) q (fixed (words n) m) u t ↔
      Corrects (parity ask) q (pools ↑(words n) b) u t := by
    rw [corrects_iff, corrects_iff, fixed_iff ok pos (by rwa [words_card]),
      ParityProbes.pools_iff ok]
  simp only [bestProfiles, Optimal, Batch, eq]

/-- Only the erasure parity affects the counts outside the one-digit case. -/
theorem known_count (model : Represented ask n) (sel : Selects ask n) (b : Fin 2) (u t : ℕ) :
    (bestProfiles ask n (pools ↑(words n) b) u t).encard =
      ↑(if n = 1 then u+2*t+2 else if u % 2 = 1 then 1 else (oddCounts n).1) := by
  rw [known_profiles model sel, regions_injective.encard_image, optima_count]
  simp only [Nat.zero_le, and_true, Nat.mul_zero, Nat.sub_zero, if_true,
    show (u+2*t+1) % 2 = 0 ↔ u % 2 = 1 by omega]

theorem unrestricted_count (model : Represented ask n) (sel : Selects ask n) (u t : ℕ) :
    (bestProfiles ask n (unrestricted (words n)) u t).encard =
      ↑(if u % 2 = 1 then 1 else (oddCounts n).2) := by
  rw [unrestricted_profiles model sel, regions_injective.encard_image, optima_count]
  simp [show (u+2*t+1) % 2 = 0 ↔ u % 2 = 1 by omega, show ¬u+2*t+1 ≤ (u+2*t+1)/2 by omega]

/-- With no erasures the four-ladder counts persist for any hidden-error budget. -/
theorem four_ladders (b : Fin 2) (t : ℕ) :
    (bestProfiles mixed 2 (pools ↑(words 2) b) 0 t).encard = 12 ∧
    (bestProfiles (bounded 2) 2 (unrestricted (words 2)) 0 t).encard = 21 := by
  have mix : Represented mixed 2 := fun ⟨a,b,c⟩ => .inl ⟨a,b,c, fun _ _ => Iff.rfl⟩
  have div : Represented (bounded 2) 2 := fun p => divider_drive 2 p.val
  rw [known_count mix (mixed_selects 2), unrestricted_count div (bounded_selects 2)]
  norm_num [oddCounts]

end Max.HarmonicLiftDesign
