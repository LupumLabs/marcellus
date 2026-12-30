import Max.Hypotheses.PolyMax.Challenge.Sheets.Budget
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Deletion
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Upper

/-! # Adaptive spherical tests at the Maxwell record -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Sphere

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open Gluing ComplexDegree.Spherical

variable {n B h : ℕ}

/-- Normalize by the cost of untested signs. This asks for all real
strengths on full fibers, all off-site centers and every label set. -/
def Uniform (n B : ℕ) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ), General p → (∀ i, q i ≠ 0) →
    Full p (fun i => (q i : ℂ)) → ∀ y, (∀ j, y ≠ p j) → ∀ s : Finset (Fin n),
    -(2^(n-s.card) * (B:ℝ)) ≤ nonrealMass p q s y

/-- At each physical center one may choose the tested labels anew.
The budget must pay both for the untested signs and for any deficit. -/
def Adaptive (n h B : ℕ) : Prop :=
  ∀ (u : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    General (latticeSite ∘ b) → (∀ i, u i ≠ 0) →
    DistinctSums h (fun i => (u i : ℝ)) → Full (latticeSite ∘ b) (fun i => (u i : ℂ)) →
    ∀ y, Equilibrium (latticeSite ∘ b) (fun j => (u j : ℝ)) y →
      ∃ s : Finset (Fin n), 2^(n-s.card) ≤ B ∧
        -(B:ℝ) ≤ nonrealMass (latticeSite ∘ b) (fun j => (u j : ℝ)) s y

theorem Uniform.adaptive (bound : Uniform n B) (h : ℕ) : Adaptive n h (B+1) := by
  intro u b gp live _ full y eq
  have act (i) : (u i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (live i)
  have low := bound _ _ gp act (by simpa only [Complex.ofReal_intCast] using full) y eq.1
    Finset.univ
  refine ⟨Finset.univ,by simp,?_⟩
  simp only [Finset.card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,one_mul] at low
  exact le_trans (neg_le_neg (Nat.cast_le.mpr (Nat.le_succ _))) low

theorem uniform_of_max (hn : 4 ≤ n) (le : (Angular.patterns n + 1) * maxCount n ≤ B) :
    Uniform n B := by
  intro p q gp live full y away s
  have real := real_upper s away (Budget.signed_le gp live full)
  have eq := Spherical.split gp hn live full s y
  have pos : (0:ℝ) ≤ 2^(n-s.card) * ((n-1:ℕ):ℝ) * (9*(n-1:ℕ)*(n-2:ℕ)+16) := by
    positivity
  have budget : ((Angular.patterns n + 1) * 2^(n-s.card) * maxCount n : ℕ) ≤ 2^(n-s.card) * B :=
    by rw [mul_assoc,mul_left_comm]; exact Nat.mul_le_mul_left _ le
  have cast : (((Angular.patterns n + 1) * 2^(n-s.card) * maxCount n : ℕ) : ℝ) ≤
      2^(n-s.card) * (B:ℝ) := by exact_mod_cast budget
  linarith

theorem Adaptive.max_le (bound : Adaptive n h B) (hn : 4 ≤ n) :
    8 * maxCount n ≤ cost n * (B * (n-1) * (9 * (n-1) * (n-2) + 16) + 8*B) := by
  by_cases zero : maxCount n = 0
  · simp [zero]
  obtain ⟨C,ok,gen,full,num⟩ := record (show 0 < n by omega) h
  have live (j) : charges C j ≠ 0 := Int.cast_ne_zero.mpr (ok.valid.2.2.1 j)
  obtain ⟨y,hy,le⟩ := simultaneous gen.injective full ⟨0,by omega⟩ (by rw [num]; omega)
  obtain ⟨s,small,low⟩ := bound C.charges C.sites gen ok.valid.2.2.1 ok.sums
    (by simpa only [charges,Complex.ofReal_intCast] using full) y hy
  change -(B:ℝ) ≤ nonrealMass (sites C) (charges C) s y at low
  have eq := Spherical.split gen hn live full s y
  have cap : (2:ℝ)^(n-s.card) ≤ B := by exact_mod_cast small
  have up : 8 * realMass (sites C) (charges C) s y ≤
      B * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) + 8 * B := by
    refine le_trans ?_ (add_le_add
      (show 2^(n-s.card) * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) ≤
        B * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) by gcongr) (le_refl (8*(B:ℝ))))
    linarith
  specialize le s
  rw [num] at le
  have real := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (cost n) (α := ℝ))
  rw [mul_left_comm _ (8:ℝ)] at real
  exact_mod_cast (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 8 by norm_num)).trans real

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Sphere
