import Max.Hypotheses.PolyMax.Parabola.Fiber
import Max.Hypotheses.PolyMax.Projective.Level.Energy
import Max.Hypotheses.PolyMax.Projective.Level.Resonance
import Max.Hypotheses.PolyMax.Projective.Level.Transfer

/-! # The free third moment at equilibria off the plane of the parabola -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {n : ℕ} {t c : Fin n → ℝ} {x : Space}

/-- The moment left free by the three field equations. -/
def third (t c : Fin n → ℝ) (x : Space) : ℝ :=
  ∑ j, c j * t j ^ 3 / dist x (site (t j)) ^ 3

theorem top_quartic (t c : Fin n → ℝ) (x : Space) :
    Level.top t c (3/2) 1 (quartic x) = third t c x := by
  simp only [Level.top,third,cube]

theorem quartic_mem_level (h : x ∈ outside t c) :
    quartic x ∈ Level.level t c (3/2) 1 (third t c x) :=
  ⟨(mem_outside_iff.mp h).2.1,top_quartic t c x⟩

/-- At an equilibrium off the plane, the sum of charge over distance against
the Cauchy kernel takes the same real value at every root of the quartic. -/
theorem resonance (h : x ∈ outside t c) {u : ℂ}
    (root : ((quartic x).map Complex.ofRealHom).eval u = 0) :
    ∑ j, (↑(c j / dist x (site (t j))) : ℂ) / ((t j : ℂ) - u) = (↑(third t c x) : ℂ) := by
  rw [← top_quartic,← Level.resonance (quartic_mem_level h).1 root]
  refine sum_congr rfl fun j _ => ?_
  have d := (dist_pos.mpr (away h.2 (t j))).ne'
  rw [cube,eval_quartic,← Complex.ofReal_mul]
  congr 2
  field_simp

/-- The Coulomb potential is the energy of the quartic. -/
theorem energy_quartic (t c : Fin n → ℝ) (x : Space) :
    Level.energy t c (3/2) (quartic x) = potential c (site ∘ t) x := by
  refine sum_congr rfl fun j _ => ?_
  rw [eval_quartic,← Real.rpow_natCast_mul dist_nonneg]
  norm_num

/-- At an equilibrium off the plane the potential is the fourth moment. -/
theorem potential_eq (h : x ∈ outside t c) :
    potential c (site ∘ t) x = Level.moment t c (3/2) (quartic x) 4 := by
  rw [← energy_quartic,Level.energy_eq (quartic_mem_level h).1,cubic_zero,zero_mul,add_zero]

section Ordered

variable {t c : Fin (n+1) → ℝ}

/-- Equilibria off the plane with a prescribed third moment, in sign changes. -/
theorem level_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (s : ℝ) :
    {x ∈ outside t c | third t c x = s}.encard ≤
      2 * ((((Level.changes c + 1)/2).choose 2 : ℕ) : ℕ∞) := by
  have sub : {x ∈ outside t c | third t c x = s} ⊆
      {x ∈ outside t c | quartic x ∈ Level.level t c (3/2) 1 s} :=
    fun x ⟨h,eq⟩ => ⟨h,eq ▸ quartic_mem_level h⟩
  refine (Set.encard_le_encard sub).trans ((count t c _).le.trans ?_)
  exact mul_le_mul_right ((Set.encard_le_encard Set.inter_subset_right).trans
    (Level.bound ht nz (by norm_num) 1 s)) _

/-- With at most three sign changes the third moment has the sign of the last charge. -/
theorem third_sign (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : Level.changes c ≤ 3)
    (h : x ∈ outside t c) : 0 < third t c x * c (Fin.last n) := by
  by_contra neg
  have le := Level.bound_of_nonpos ht nz (α := 3/2) (by norm_num) 1 (not_lt.mp neg)
  rw [Level.budget_eq,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,
    nonpos_iff_eq_zero,Set.encard_eq_zero] at le
  exact Set.notMem_empty _ (le ▸ quartic_mem_level h)

/-- With at most two sign changes there is no equilibrium off the plane. -/
theorem outside_empty (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : Level.changes c ≤ 2) :
    outside t c = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x h
  have le := Level.bound ht nz (α := 3/2) (by norm_num) 1 (third t c x)
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,nonpos_iff_eq_zero,
    Set.encard_eq_zero] at le
  exact Set.notMem_empty _ (le ▸ quartic_mem_level h)

end Ordered

end
end Max.Hypotheses.PolyMax.Parabola
