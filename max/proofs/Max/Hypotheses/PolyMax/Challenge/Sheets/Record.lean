import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Challenge.Sheets.Lattice
import Max.Hypotheses.PolyMax.ComplexDegree.Positive

/-! # Worst physical counts in full integer fibers -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open Gluing

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem positive_count (full : Full p (fun i => (q i : ℂ))) :
    (positiveFiber p q).encard = (equilibria q p).encard := by
  rw [full.card_positive]
  exact congrArg Set.encard (Set.ext fun _ => mem_iff.symm)

theorem positive_le (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) :
    (positiveFiber p q).ncard ≤ maxCount n := by
  have le := le_maxCount hp hq fun _ hx =>
    (mem_nondegenerate_iff.mpr (full.regular (mem_iff.mp hx))).2
  have fin := Set.finite_of_encard_le_coe le
  rw [← fin.cast_ncard_eq,ENat.coe_le_coe] at le
  rwa [Set.ncard_def,positive_count full,← fin.cast_ncard_eq,ENat.toNat_coe]

/-- Full degree, integer data and the largest possible positive sheet
are simultaneously attainable. -/
theorem record (hn : 0 < n) (h : ℕ) :
    ∃ C : Certificate n (maxCount n), Exact h C ∧ General (sites C) ∧
      Full (sites C) (fun i => (charges C i : ℂ)) ∧
      (positiveFiber (sites C) (charges C)).ncard = maxCount n := by
  obtain ⟨C,_,pos,_,mass,size⟩ := maxCount_certified 0 hn
  have reg : Path.RegularCount (sites C,charges C) (maxCount n) :=
    ⟨⟨pos.nondegenerate,size⟩,pos.injective,pos.active,mass⟩
  obtain ⟨D,ok,gen,full⟩ := certify hn reg pos.dipole h
  refine ⟨D,ok,gen,full,?_⟩
  rw [Set.ncard_def,positive_count full,ok.count,ENat.toNat_coe]

/-- Restricting to the full complex fibers on the integer grid costs
nothing, even for an arbitrary proposed bound. -/
theorem bound_iff (B : ℕ → ℕ) : Bound B ↔
    ∀ n : ℕ, 0 < n → ∀ (u : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      General (latticeSite ∘ b) → (∀ i, u i ≠ 0) →
      DistinctSums 1 (fun i => (u i : ℝ)) → Full (latticeSite ∘ b) (fun i => (u i : ℂ)) →
      (positiveFiber (latticeSite ∘ b) (fun i => (u i : ℝ))).ncard ≤ B n := by
  rw [bound_iff_maxCount]
  constructor
  · intro h n hn u b gp active _ full
    refine (positive_le gp.injective (fun i => Int.cast_ne_zero.mpr (active i)) ?_).trans (h n hn)
    simpa only [Complex.ofReal_intCast] using full
  intro count n hn
  obtain ⟨C,ok,gen,full,num⟩ := record hn 1
  rw [← num]
  exact count n hn C.charges C.sites gen ok.valid.2.2.1 ok.sums
    (by simpa only [charges,Complex.ofReal_intCast] using full)

end
end Max.Hypotheses.PolyMax.Challenge.Sheets
