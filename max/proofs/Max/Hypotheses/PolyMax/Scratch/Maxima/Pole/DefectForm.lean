import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectBasic

/-! # Strict pairing at an actual maximum

The two tangent vectors in a node are independent. At a nondegenerate maximum
the negative balanced Hessian is positive definite in these coordinates. We
subtract a positive multiple of each coordinate square, then use the library's
semidefinite pairing on the remainder. The base pairing is strictly positive
whenever the two points are distinct, including coincident distance ratios.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectForm

open Electrostatics Challenge Offplane.Side Finset DefectBasic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e : Space} {b : ℝ}

/-- A binary quadratic form in the three evaluations used by the defect. -/
def binary (a b c x y : ℝ) : ℝ := x ^ 2 * a + y ^ 2 * b + x * y * (c - a - b)

/-- Strict positivity in each nonzero coordinate direction and their combinations. -/
def Positive (a b c : ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < binary a b c x y

private theorem lower {a b c : ℝ} (h : Positive a b c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, r * x ^ 2 ≤ binary a b c x y := by
  have hb : 0 < b := by simpa [binary] using h 0 1 (.inr one_ne_zero)
  let t := (c - a - b) / (2 * b)
  have ht : 2 * b * t = c - a - b := by unfold t; field_simp
  refine ⟨binary a b c 1 (-t), h 1 (-t) (.inl one_ne_zero), fun x y => ?_⟩
  rw [← sub_nonneg]
  have eq : binary a b c x y - binary a b c 1 (-t) * x ^ 2 = b * (y + t * x) ^ 2 := by
    unfold binary
    rw [← ht]
    ring
  rw [eq]
  positivity

private theorem lower_both {a b c : ℝ} (h : Positive a b c) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ x y, 0 ≤ binary (a - r) (b - s) (c - r - s) x y := by
  have swap (x y : ℝ) : binary b a c x y = binary a b c y x := by unfold binary; ring
  obtain ⟨r, hr, ha⟩ := lower h
  obtain ⟨s, hs, hb⟩ := lower (a := b) (b := a) (c := c) (fun x y ne => by
    rw [swap]
    exact h y x ne.symm)
  refine ⟨r / 2, s / 2, half_pos hr, half_pos hs, fun x y => ?_⟩
  have h₁ := ha x y
  have h₂ := hb y x
  rw [swap] at h₂
  unfold binary at *
  linarith only [h₁, h₂]

private theorem base_strict {ρ : Fin 3 → ℝ} (hρ : ∀ i, 0 < ρ i)
    (ne : ρ 0 ≠ ρ 2 ∨ ρ 1 ≠ ρ 2) {a b c : ℝ} (h : Positive a b c) :
    0 < pair (fun i j => baseKernel (ρ i) (ρ j)) a b c := by
  obtain ⟨r, s, hr, hs, low⟩ := lower_both h
  let K (i j : Fin 3) := baseKernel (ρ i) (ρ j)
  have rem : 0 ≤ pair K (a - r) (b - s) (c - r - s) := by
    rw [pair_graph]
    apply baseKernel_pairing ρ hρ
    intro d
    rw [graph_form]
    exact low _ _
  have pos (i : Fin 3) (hi : ρ i ≠ ρ 2) : 0 < K i 2 := by
    have hh := hom4_pos (hρ i) (hρ 2)
    have h' := sub_ne_zero.mpr hi
    have hi' := hρ i
    have h₂ := hρ 2
    unfold K baseKernel
    positivity
  have inc : 0 < r * K 0 2 + s * K 1 2 := by
    rcases ne with ne | ne
    · exact add_pos_of_pos_of_nonneg (mul_pos hr (pos 0 ne))
        (mul_nonneg hs.le (baseKernel_nonneg (hρ 1) (hρ 2)))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (baseKernel_nonneg (hρ 0) (hρ 2)))
      (mul_pos hs (pos 1 ne))
  change 0 < pair K a b c
  unfold pair at rem ⊢
  linarith only [rem, inc]

private theorem tip_weak {ρ : Fin 3 → ℝ} (hρ : ∀ i, 0 < ρ i)
    {a b c : ℝ} (h : Positive a b c) :
    0 ≤ pair (fun i j => tipKernel (ρ i) (ρ j)) a b c := by
  rw [pair_graph]
  apply tipKernel_pairing ρ hρ
  intro d
  rw [graph_form]
  obtain ⟨r, hr, low⟩ := lower h
  exact (mul_nonneg hr.le (sq_nonneg _)).trans (low _ _)

/-- The balancing charge at an equilibrium recovers the two marked strengths
with opposite signs. All unmarked strengths remain untouched. -/
theorem balanced (f : Frame p k l v e b) (A : Node p k l v e)
    (eq : A.x ∈ equilibria q p) :
    charges q k l (charge p q k l e A.z) = q := by
  have away := (mem_iff.mp eq).1
  have same : charges q k l (-q k, -q l) = q := by simp [charges]
  have c := (equilibrium_iff (q := q) f.unit f.level f.distinct f.tangent f.perp f.nonzero
    A.up away (-q k, -q l)).mp (by rw [same]; exact eq)
  rw [c, same]

/-- Total normalized form of all unmarked sources. -/
def total (q : Fin n → ℝ) (A : Node p k l v e) (ξ : Space) : ℝ :=
  ∑ j, charges q k l 0 j * form A (p j) ξ

theorem total_eq (f : Frame p k l v e b) (A : Node p k l v e)
    (eq : A.x ∈ equilibria q p) (ξ : Space) :
    total q A ξ = -iteratedFDeriv ℝ 2 (potential q p) A.x ![ξ, ξ] / 3 := by
  have c := curve_sum (q := q) (index_ne f.distinct) (mem_iff.mp eq).1 ξ
  have same : charges q k l (chargeAt p q k l A.x) = q := balanced f A eq
  rw [same] at c
  rw [c]
  simp only [total, form, ← mul_div_assoc, mul_neg, sum_neg_distrib, ← sum_div]

private theorem direction_ne (A : Node p k l v e) {x y : ℝ} (ne : x ≠ 0 ∨ y ≠ 0) :
    x • A.u + y • A.w ≠ 0 := by
  have eq : tilt p k l A.x (x • A.u + y • A.w) =
      x • tilt p k l A.x A.u + y • tilt p k l A.x A.w := by
    ext i
    fin_cases i <;> simp [tilt, inner_add_right, real_inner_smul_right, add_div,
      mul_div_assoc]
  rw [Node.x, A.tu, A.tw] at eq
  intro h
  rw [h] at eq
  have hu := congrFun eq 0
  have hw := congrFun eq 1
  simp [tilt] at hu hw
  exact ne.elim (fun nx => nx hu.symm) (fun ny => ny hw.symm)

/-- Positive definiteness of the three evaluations follows from the actual
planar Hessian, without any assumed definiteness of individual sources. -/
theorem total_pos (f : Frame p k l v e b) (A : Node p k l v e)
    (ha : Ridge.Maximum p q v b A.x) :
    Positive (total q A A.u) (total q A A.w) (total q A (A.u + A.w)) := by
  intro x y ne
  have tangent : ⟪v, x • A.u + y • A.w⟫ = 0 := by
    simp [inner_add_right, real_inner_smul_right, A.vu, A.vw]
  have h := ha.2.2 _ tangent (direction_ne A ne)
  have eq : binary (total q A A.u) (total q A A.w) (total q A (A.u + A.w)) x y =
      -iteratedFDeriv ℝ 2 (potential q p) A.x ![x • A.u + y • A.w, x • A.u + y • A.w] / 3 := by
    simp only [binary, total_eq f A ha.1, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [eq]
  exact div_pos (neg_pos.mpr h) (by norm_num)

/-- Pairing commutes with the finite sum of sources. -/
theorem total_pair (q : Fin n → ℝ) (A : Node p k l v e) (K : Fin 3 → Fin 3 → ℝ) :
    (∑ j, charges q k l 0 j * pairing A K (form A (p j))) = pairing A K (total q A) := by
  simp only [pairing, pair, total, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Distinct positions differ in at least one marked distance. -/
theorem ratios_differ (f : Frame p k l v e b) (A B : Node p k l v e) (ne : A.x ≠ B.x) :
    ratio p k l A.x B.x 0 ≠ ratio p k l A.x B.x 2 ∨
    ratio p k l A.x B.x 1 ≠ ratio p k l A.x B.x 2 := by
  by_contra! same
  obtain ⟨hk, hl⟩ := place_ne_marked f.perp f.nonzero B.up
  have a : dist A.x (p k) = dist B.x (p k) :=
    (div_eq_one_iff_eq (dist_pos.mpr hk).ne').mp same.1
  have c : dist A.x (p l) = dist B.x (p l) :=
    (div_eq_one_iff_eq (dist_pos.mpr hl).ne').mp same.2
  apply ne
  unfold Node.x at a c
  have z := chart_injOn f.distinct f.perp f.nonzero A.up B.up
    (by simp only [chart, a, c])
  exact congrArg (place p k l e) z

/-- Strict base comparison for any distinct points when the base is a maximum. -/
theorem first_pos (f : Frame p k l v e b) (A B : Node p k l v e)
    (ha : Ridge.Maximum p q v b A.x) (ne : A.x ≠ B.x) :
    0 < ∑ j, charges q k l 0 j * first A B (p j) := by
  unfold first
  rw [total_pair]
  exact base_strict (ratio_pos f.perp f.nonzero A.up B.up) (ratios_differ f A B ne)
    (total_pos f A ha)

/-- The tip comparison is nonnegative whenever the tip is a maximum. -/
theorem second_nonneg (f : Frame p k l v e b) (A B : Node p k l v e)
    (hb : Ridge.Maximum p q v b B.x) :
    0 ≤ ∑ j, charges q k l 0 j * second A B (p j) := by
  unfold second
  rw [total_pair]
  exact tip_weak (ratio_pos f.perp f.nonzero A.up B.up) (total_pos f B hb)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectForm
