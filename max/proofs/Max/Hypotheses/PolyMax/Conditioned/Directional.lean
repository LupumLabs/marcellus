import Max.Hypotheses.PolyMax.Conditioned.Directional.Physical

/-! # Signed directional counts for point charges

The observation radius and the directional threshold may vary at each
root, with a larger range of variation in larger gaps between scales.
The principal count is `responsive_count`. The corollaries below give
the ordinary fixed precision and the reciprocal-distance formulations.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {n a c : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- A fixed dyadic ratio threshold on the ball of radius one sixteenth
of the nearest-site distance. -/
def Fixed (p : Fin n → Space) (q : Fin n → ℝ) (c : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∃ d, (∃ i, dist x (p i) = d) ∧ (∀ i, d ≤ dist x (p i)) ∧
    Ratio p q x (d/16) ((2:ℝ)^c)⁻¹

/-- Allow a small observation radius and directional ratio at a root
with a large gap about some label. The minimizing label in the
definition of the paper's δ is always available for a distinct array
with at least two sites. -/
def Relative (p : Fin n → Space) (q : Fin n → ℝ) (a c : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∃ (d : ℝ) (j : Fin n), (∃ i, dist x (p i) = d) ∧
    (∀ i, d ≤ dist x (p i)) ∧ 0 < theta p x j ∧
    Ratio p q x ((theta p x j/2)^a * d/16) ((theta p x j/2)^c)

theorem Fixed.responsive (ok : Fixed p q c x) : Responsive p q 0 c x := by
  obtain ⟨root,d,⟨j,hit⟩,low,ratio⟩ := ok
  have hd := (dist_pos.mpr (root.1 j)).trans_eq hit
  refine ⟨root,d,j,0,_,_,⟨j,hit⟩,low,?_,?_,?_,?_,ratio⟩
  · intro i
    simp only [pow_zero,one_mul]
    exact le_total _ _
  · norm_num
    linarith
  · linarith
  · simp

theorem Relative.responsive (ok : Relative p q a c x) : Responsive p q (2*a) (2*c) x := by
  obtain ⟨root,d,j,hit,low,pos,ratio⟩ := ok
  have hd : 0 < d := by
    obtain ⟨i,e⟩ := hit
    exact (dist_pos.mpr (root.1 i)).trans_eq e
  have upper := theta_le_one p x j
  obtain ⟨h,lower,higher⟩ := exists_nat_pow_near
    ((one_le_inv₀ pos).mpr upper) (by norm_num : (1:ℝ) < 2)
  have empty : Adaptive.gap p x j h := by
    have le := (le_inv_comm₀ (by positivity) pos).mp lower
    have gap := (theta_le_iff (root.1 j) (by positivity : 0 ≤ ((2:ℝ)^h)⁻¹)).mp le
    intro i
    rw [← le_inv_mul_iff₀ (by positivity : 0 < (2:ℝ)^h),← le_inv_mul_iff₀
      (by positivity : 0 < (2:ℝ)^h)]
    exact gap i
  have enough (b : ℕ) : 1 ≤ (2:ℝ)^(2*b*(h+1)) * (theta p x j/2)^b := by
    have a : 1 ≤ (2:ℝ)^(h+2) * (theta p x j/2) := by
      rw [pow_succ]
      linarith [(inv_lt_iff_one_lt_mul₀ pos).mp higher]
    have bnd : (h+2)*b ≤ 2*b*(h+1) := by nlinarith
    have t := one_le_pow₀ a (n := b)
    rw [mul_pow,← pow_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) bnd)
      (by positivity))
  refine ⟨root,d,j,h,_,_,hit,low,empty,?_,?_,enough c,ratio⟩
  · rw [pow_add _ _ 6]
    field_simp
    linarith [enough a]
  · have le : theta p x j/2 ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := a) (by positivity) le) hd.le]

/-- An absolute O(n (n+c)³) bound, with arbitrary signs and no
global regularity hypothesis. -/
theorem fixed_count : ∃ C : ℕ, ∀ {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (c : ℕ),
    Function.Injective p → (∃ i, q i ≠ 0) →
    {x | Fixed p q c x}.encard ≤ ↑(C*n*(n+c)^3 : ℕ) := by
  obtain ⟨C,m⟩ := responsive_count
  refine ⟨C,fun {n} p q c hp active => ?_⟩
  have sub : {x | Fixed p q c x} ⊆ {x | Responsive p q 0 c x} :=
    fun _ hx => Fixed.responsive hx
  exact (encard_le_encard sub).trans (by simpa using m p q 0 c hp active)

/-- An absolute O(n (n(1+a)+c)³) bound at reciprocal-distance scales.
All site labels, observation radii and thresholds are root-dependent. -/
theorem relative_count : ∃ C : ℕ, ∀ {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (a c : ℕ),
    Function.Injective p → (∃ i, q i ≠ 0) →
    {x | Relative p q a c x}.encard ≤ ↑(C*n*(n*(1+a)+c)^3 : ℕ) := by
  obtain ⟨C,m⟩ := responsive_count
  refine ⟨C*2^3,fun {n} p q a c hp active => ?_⟩
  have sub : {x | Relative p q a c x} ⊆ {x | Responsive p q (2*a) (2*c) x} :=
    fun _ hx => Relative.responsive hx
  refine ((encard_le_encard sub).trans (m p q _ _ hp active)).trans ?_
  apply Nat.cast_le.mpr
  have le : n*(1+2*a)+2*c ≤ 2*(n*(1+a)+c) := by nlinarith
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
