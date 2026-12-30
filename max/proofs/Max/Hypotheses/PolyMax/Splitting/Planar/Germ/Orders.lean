import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Differential
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Exponents

/-! # Selecting the three surviving terms

The central height sees the first nonzero coefficient of the second
component on the horizontal axis, capped at the correction order.
The first component sees its leading horizontal term. The second
component away from the central height sees one mixed term of lower
horizontal degree than the cap, distinct from the first degree.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {F B : ℝ × ℝ → ℝ} {k K : ℕ}

/-- At horizontal order `a` and vertical scale `v`, the coefficient
has strictly higher weighted order than `d`. -/
def Above (f : ℝ → ℝ) (a v d : ℕ) : Prop :=
  ∃ j : ℕ, d < a + v*j ∧ (j : ℕ∞) ≤ analyticOrderAt f 0

private theorem Above.of_top {f : ℝ → ℝ} {a v d : ℕ} (hv : 0 < v)
    (h : analyticOrderAt f 0 = ⊤) : Above f a v d :=
  ⟨d+1,by have := Nat.le_mul_of_pos_left (d+1) hv; omega,by rw [h]; exact le_top⟩

/-- The three horizontal orders and the integer scales, together with
the strict inequalities used to discard every other term. -/
structure Orders (F B : ℝ × ℝ → ℝ) (k K : ℕ) where
  L : ℕ
  r : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  d : ℕ
  k_lt : k < L
  L_le : L ≤ K+1
  r_lt : r < L
  r_ne : r ≠ k
  s_pos : 0 < s
  u_pos : 0 < u
  v_pos : 0 < v
  d_pos : 0 < d
  before : d < u*L
  term : u*r + v*s = d
  finite : analyticOrderAt (coef B r) 0 = s
  first : ∀ i < k, Above (coef F i) (u*i) v (u*k)
  second : ∀ i < L, i ≠ r → Above (coef B i) (u*i) v d
  center : ∀ i < L, coef B i 0 = 0
  last : L ≤ K → coef B L 0 ≠ 0

private theorem Prepared.central (h : Prepared F B k K) :
    ∃ L : ℕ, k < L ∧ L ≤ K+1 ∧ (∀ i < L, coef B i 0 = 0) ∧
      (L ≤ K → coef B L 0 ≠ 0) := by
  classical
  have can : ∃ i, i = K+1 ∨ coef B i 0 ≠ 0 := ⟨_,Or.inl rfl⟩
  let L := Nat.find can
  have last : L = K+1 ∨ coef B L 0 ≠ 0 := Nat.find_spec can
  have le : L ≤ K+1 := Nat.find_min' can (Or.inl rfl)
  have high : k < L := by
    rcases last with eq | ne
    · exact h.le.trans_lt (by omega)
    rcases lt_trichotomy L k with lt | eq | gt
    · exact (ne (h.vanish L lt).2).elim
    · rw [eq] at ne
      exact (ne h.gap.self_of_nhds).elim
    exact gt
  refine ⟨L,high,le,fun i hi => ?_,fun small => last.resolve_left (by omega)⟩
  exact not_ne_iff.mp fun ne => Nat.find_min can hi (Or.inr ne)

theorem Prepared.orders (h : Prepared F B k K) : Nonempty (Orders F B k K) := by
  classical
  obtain ⟨L,kl,lk,center,last⟩ := h.central
  let I := (Finset.range L).filter (fun i => analyticOrderAt (coef B i) 0 ≠ ⊤)
  let s (i : ℕ) := analyticOrderNatAt (coef B i) 0
  have small : ∀ i ∈ I, i < L := fun _ hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have exact_order (i) (hi : i ∈ I) : analyticOrderAt (coef B i) 0 = s i :=
    (Nat.cast_analyticOrderNatAt (Finset.mem_filter.mp hi).2).symm
  have pos (i) (hi : i ∈ I) : 0 < s i := by
    have nz := (analytic_coef h.second i).analyticOrderAt_ne_zero.mpr (center i (small i hi))
    rw [exact_order i hi] at nz
    exact Nat.pos_of_ne_zero (fun e => nz (by rw [e,Nat.cast_zero]))
  have ne : I.Nonempty := by
    obtain ⟨i,hi,finite⟩ := h.some_finite
    have pk := h.pos
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),finite⟩⟩
  obtain ⟨e⟩ := exponents ne small pos kl
  have gap : e.r ≠ k := by
    intro eq
    have mem := e.mem
    rw [eq] at mem
    exact (Finset.mem_filter.mp mem).2 (analyticOrderAt_eq_top.mpr h.gap)
  refine ⟨⟨L,e.r,s e.r,e.u,e.v,e.d,kl,lk,small _ e.mem,gap,pos _ e.mem,
    e.left,e.right,e.degree,e.before,e.exact_degree,exact_order _ e.mem,?_,?_,center,last⟩⟩
  · intro i hi
    by_cases hz : analyticOrderAt (coef B (i+1)) 0 = ⊤
    · exact Above.of_top e.right (by rw [h.order hi,hz,top_add])
    have mem : i+1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hz⟩
    refine ⟨s (i+1) + 1,?_,by rw [h.order hi,exact_order _ mem,Nat.cast_add_one]⟩
    have lower : e.d ≤ e.u*(i+1) + e.v*s (i+1) := by
      by_cases eq : i+1 = e.r
      · rw [eq,e.exact_degree]
      exact (e.least _ mem eq).le
    rw [Nat.mul_succ] at lower ⊢
    have := e.gap
    omega
  · intro i hi ne
    by_cases hz : analyticOrderAt (coef B i) 0 = ⊤
    · exact Above.of_top e.right hz
    have mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hz⟩
    exact ⟨s i,e.least _ mem ne,(exact_order _ mem).ge⟩

end
end Max.Hypotheses.PolyMax.Germ
