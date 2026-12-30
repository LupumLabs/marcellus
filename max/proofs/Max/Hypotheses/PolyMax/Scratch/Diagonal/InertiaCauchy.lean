import Max.Hypotheses.PolyMax.Scratch.Diagonal.Cayley

/-! # Strict positivity of the radial Cauchy form

A pivot at one sampled radius peels off a positive square. The
remaining Cauchy form kills that coordinate and preserves every
other nonzero coordinate. No radius spacing estimate is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCauchy

open Finset Cayley
set_option autoImplicit false
noncomputable section

variable {J : Type*} [Fintype J] {r : J → ℝ}

def form (r v : J → ℝ) := ∑ i, ∑ j, v i * v j * (1/(r i+r j))

theorem shift (pos : ∀ i, 0 < r i) (a : ℝ) (ha : 0 < a) (v : J → ℝ) :
    form r v = 2*a * (∑ i, v i/(r i+a))^2 +
      form r (fun i => v i * ratio a (r i)) := by
  simp only [form,sq,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination v i * v j * Cayley.one ha (pos i) (pos j)

theorem positive (inj : Function.Injective r) (pos : ∀ i, 0 < r i)
    {v : J → ℝ} (live : v ≠ 0) : 0 < form r v := by
  classical
  suffices h : ∀ S : Finset J, ∀ w : J → ℝ, (∀ i, w i ≠ 0 → i ∈ S) →
      w ≠ 0 → 0 < form r w from h univ v (fun _ _ => mem_univ _) live
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w sub hw
    exact (hw (funext fun i => by
      by_contra nz
      exact notMem_empty i (sub i nz))).elim
  | @insert a S ha ih =>
    intro w sub hw
    by_cases exists' : ∃ i ∈ S, w i ≠ 0
    · obtain ⟨i,hi,nz⟩ := exists'
      let u (j : J) := w j * ratio (r a) (r j)
      have live' : u ≠ 0 := by
        intro h
        have e : i ≠ a := by rintro rfl; contradiction
        exact mul_ne_zero nz (div_ne_zero (sub_ne_zero.mpr (inj.ne e))
          (add_pos (pos i) (pos a)).ne') (congrFun h i)
      have supp (j : J) (ne : u j ≠ 0) : j ∈ S := by
        rcases mem_insert.mp (sub j (left_ne_zero_of_mul ne)) with rfl | h
        · simp [u,ratio] at ne
        exact h
      rw [shift pos _ (pos a)]
      exact add_pos_of_nonneg_of_pos (by have := pos a; positivity) (ih u supp live')
    have vanish (i : J) (ne : i ≠ a) : w i = 0 := by
      by_contra nz
      exact exists' ⟨i,(mem_insert.mp (sub i nz)).resolve_left ne,nz⟩
    have nz : w a ≠ 0 := by
      intro eq
      exact hw (funext fun i => if e : i = a then e.symm ▸ eq else vanish i e)
    rw [form,sum_eq_single a, sum_eq_single a]
    · have := pos a
      rw [← sq]
      positivity
    · intro j _ ne
      rw [vanish j ne]
      ring
    · simp
    · intro i _ ne
      simp [vanish i ne]
    simp

theorem nonneg (inj : Function.Injective r) (pos : ∀ i, 0 < r i)
    (v : J → ℝ) : 0 ≤ form r v := by
  by_cases hv : v = 0
  · simp [hv,form]
  exact (positive inj pos hv).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCauchy
