import Max.Arithmetic.FourLogExtremal
import Max.Arithmetic.FourLogContraction

/-!. Executable basis reduction for a fixed four-log relation. -/

namespace Max.Arithmetic.FourLogProducer

open FourLogProjection FourLogDescent FourLogMinors FourLogReduction FourLogGeometry FourLogShear

set_option autoImplicit false

/-- The columns and the coordinates of the relation in those columns. -/
structure Terms where
  u : Vector4
  v : Vector4
  x : ℤ
  y : ℤ

def Terms.relation (s : Terms) := combine s.u s.v s.x s.y

def Terms.product (s : Terms) (h : Fin 4 → ℕ) := cost h s.u * cost h s.v

def Terms.swap (s : Terms) : Terms := ⟨s.v, s.u, s.y, s.x⟩

def Terms.shift (s : Terms) (k : ℤ) : Terms :=
  ⟨s.u, combine s.u s.v k 1, s.x - k * s.y, s.y⟩

/-- Swaps and integral shears act on coefficients by the inverse change of basis. -/
inductive Rebased : Terms → Terms → Prop
  | refl (s) : Rebased s s
  | swap {s t} : Rebased s.swap t → Rebased s t
  | shift {s t} (k) : Rebased (s.shift k) t → Rebased s t

variable {s t : Terms} {h : Fin 4 → ℕ}

theorem Rebased.relation (r : Rebased s t) : t.relation = s.relation := by
  induction r with
  | refl => rfl
  | swap _ ih | shift _ _ ih =>
    rw [ih]
    funext i
    simp only [Terms.relation, Terms.swap, Terms.shift, combine]
    ring

theorem Rebased.gcd (r : Rebased s t) : Int.gcd t.x t.y = Int.gcd s.x s.y := by
  induction r with
  | refl => rfl
  | swap _ ih => exact ih.trans (Int.gcd_comm _ _)
  | shift _ _ ih => exact ih.trans (Int.gcd_sub_mul_right_left _ _ _)

theorem Rebased.minor_abs (r : Rebased s t) (i j : Fin 4) :
    (minor t.u t.v i j).natAbs = (minor s.u s.v i j).natAbs := by
  induction r with
  | refl => rfl
  | @swap s t _ ih =>
    have he : minor s.swap.u s.swap.v i j = -minor s.u s.v i j := by
      simp only [Terms.swap, minor]
      ring
    rw [ih, he, Int.natAbs_neg]
  | @shift s t k _ ih =>
    have he : minor (s.shift k).u (s.shift k).v i j = minor s.u s.v i j := by
      simp only [Terms.shift, minor, combine]
      ring
    rw [ih, he]

theorem Rebased.content_eq (r : Rebased s t) : content t.u t.v = content s.u s.v := by
  simp only [content, r.minor_abs]

theorem Rebased.weighted (r : Rebased s t) (i j : Fin 4) :
    (weightedMinor h t.u t.v i j).natAbs = (weightedMinor h s.u s.v i j).natAbs := by
  simp only [weightedMinor_eq, Int.natAbs_mul, r.minor_abs]

theorem Rebased.area_eq (r : Rebased s t) : area h t.u t.v = area h s.u s.v := by
  simp only [area, r.weighted]

/-- Every independent pair of coefficient vectors uses the second axis at
least once. Thus reduction minimizes the product even against sublattices. -/
theorem minimum (red : Reduced h s.u s.v) (a b c d : ℤ) (det : a * d ≠ b * c) :
    s.product h ≤ cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) := by
  by_cases hd : d = 0
  · subst d
    have hb : b ≠ 0 := by rintro rfl; simp at det
    have hc : c ≠ 0 := by rintro rfl; simp at det
    rw [mul_comm]
    exact Nat.mul_le_mul (red.first_minimum c 0 (.inl hc)) (red.second_minimum a b hb)
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; simp [h.1, h.2] at det
  exact Nat.mul_le_mul (red.first_minimum a b hab) (red.second_minimum c d hd)

theorem Rebased.minimum (r : Rebased s t) (red : Reduced h t.u t.v)
    (a b c d : ℤ) (det : a * d ≠ b * c) :
    t.product h ≤ cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) := by
  induction r generalizing a b c d with
  | refl => exact FourLogProducer.minimum red _ _ _ _ det
  | @swap s t _ ih =>
    have eq (x y : ℤ) : combine s.swap.u s.swap.v y x = combine s.u s.v x y := by
      funext i
      exact add_comm _ _
    simpa only [eq] using ih red b a d c (Ne.symm det)
  | @shift s t k _ ih =>
    have eq (x y : ℤ) : combine (s.shift k).u (s.shift k).v (x - k * y) y =
        combine s.u s.v x y := by
      funext i
      simp only [Terms.shift, combine]
      ring
    have hd : (a - k * b) * d ≠ b * (c - k * d) := by
      intro he
      exact det (by linarith)
    simpa only [eq] using ih red _ _ _ _ hd

theorem Rebased.bounds (r : Rebased s t) (red : Reduced h t.u t.v) {D : ℕ}
    (bound : ∀ i j, (weightedMinor h s.u s.v i j).natAbs ≤ D) :
    area h s.u s.v ≤ t.product h ∧ t.product h ≤ min (2 * area h s.u s.v) (9 * D) := by
  rw [← r.area_eq]
  exact ⟨area_le_product, le_min (product_le_twice_area red)
    (FourLogExtremal.product_le_nine_mul red (fun i j => (r.weighted i j).trans_le (bound i j)))⟩

def step (h : Fin 4 → ℕ) (s : Terms) : Terms :=
  let t := s.shift (shear h s.u s.v)
  {t with v := packed (t.v 0) (t.v 1) (t.v 2) (t.v 3)}

theorem step_eq : step h s = s.shift (shear h s.u s.v) := by
  simp only [step, packed_eq]

structure Reduction where
  terms : Terms
  swaps : ℕ

/-- A minimizing shear gives both diagonal tests. Recur only on a strict
improvement of the first column. No initial ordering is required. -/
private def run (h : Fin 4 → ℕ) (s : Terms) (swaps : ℕ) : Reduction :=
  let t := step h s
  if cost h t.v < cost h s.u then run h t.swap (swaps + 1) else ⟨t, swaps⟩
termination_by cost h s.u
decreasing_by assumption

private theorem step_reduced (ho : cost h s.u ≤ cost h (step h s).v) :
    Reduced h (step h s).u (step h s).v := by
  rw [step_eq] at ho ⊢
  let k := shear h s.u s.v
  have hp := shear_min h s.u s.v (k + 1)
  have hm := shear_min h s.u s.v (k - 1)
  have he : combine s.u s.v (k + 1) 1 = s.u + combine s.u s.v k 1 := by
    funext i
    simp only [combine, Pi.add_apply]
    ring
  have he' : combine s.u s.v (k - 1) 1 = -(s.u - combine s.u s.v k 1) := by
    funext i
    simp only [combine, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [he] at hp
  rw [he', show ∀ a : Vector4, cost h (-a) = cost h a by simp [cost]] at hm
  exact ⟨ho, hp, hm⟩

private theorem run_spec (h : Fin 4 → ℕ) (s : Terms) (n : ℕ) :
    Rebased s (run h s n).terms ∧ Reduced h (run h s n).terms.u (run h s n).terms.v := by
  rw [run]
  split
  · obtain ⟨hr, red⟩ := run_spec h (step h s).swap (n + 1)
    exact ⟨.shift (shear h s.u s.v) (step_eq ▸ Rebased.swap hr), red⟩
  · exact ⟨.shift (shear h s.u s.v) (by rw [step_eq]; exact .refl _),
      step_reduced (le_of_not_gt (by assumption))⟩
termination_by cost h s.u
decreasing_by assumption

def reduce (h : Fin 4 → ℕ) (s : Terms) : Reduction := run h s 0

theorem reduce_spec (h : Fin 4 → ℕ) (s : Terms) :
    let t := (reduce h s).terms
    Rebased s t ∧ Reduced h t.u t.v := run_spec h s 0

/-- No changes on ties, even if the minimum occurs on a whole shear interval. -/
theorem reduce_fixed (red : Reduced h s.u s.v) : reduce h s = ⟨s, 0⟩ := by
  have hz := shear_eq_zero_of_min fun k => red.second_minimum k 1 one_ne_zero
  have he : step h s = s := by
    rw [step_eq, hz]
    simp [Terms.shift, show combine s.u s.v 0 1 = s.v by funext i; simp [combine]]
  rw [reduce, run]
  simp only [he, if_neg (not_lt.mpr red.ordered)]

theorem reduce_idempotent (h : Fin 4 → ℕ) (s : Terms) :
    (reduce h (reduce h s).terms).terms = (reduce h s).terms := by
  rw [reduce_fixed (reduce_spec h s).2]

/-- A saturated starting plane supplies a saturated reduced basis with
the original relation. The coordinates can become axial. -/
theorem reduce_saturated (h : Fin 4 → ℕ) (s : Terms) (hs : content s.u s.v = 1)
    (hh : ∀ i, 0 < h i) :
    let t := (reduce h s).terms
    content t.u t.v = 1 ∧ t.relation = s.relation ∧ Int.gcd t.x t.y = Int.gcd s.x s.y ∧
      max t.x.natAbs t.y.natAbs ≤ supNorm s.relation := by
  let t := (reduce h s).terms
  obtain ⟨r, red⟩ := reduce_spec h s
  have ht : content t.u t.v = 1 := r.content_eq.trans hs
  have hu : t.u ≠ 0 := by
    intro he
    simp [content, he, minor] at ht
  refine ⟨ht, r.relation, r.gcd, ?_⟩
  rw [← r.relation]
  exact red.coefficient_le_supNorm hh hu _ _

/-- Every operation preserves the entire integral lattice. -/
theorem Rebased.unimodular (r : Rebased s t) :
    ∃ a b c d, (a * d - b * c : ℤ).natAbs = 1 ∧
      t.u = combine s.u s.v a b ∧ t.v = combine s.u s.v c d := by
  induction r with
  | refl =>
    exact ⟨1, 0, 0, 1, by decide, by funext i; simp [combine], by funext i; simp [combine]⟩
  | swap _ ih =>
    obtain ⟨a, b, c, d, hd, hu, hv⟩ := ih
    exact ⟨b, a, d, c, by rw [← neg_sub, Int.natAbs_neg, hd],
      hu.trans (by funext i; exact add_comm _ _), hv.trans (by funext i; exact add_comm _ _)⟩
  | shift k _ ih =>
    obtain ⟨a, b, c, d, hd, hu, hv⟩ := ih
    have he : (a + k * b) * d - b * (c + k * d) = a * d - b * c := by ring
    refine ⟨a + k * b, b, c + k * d, d, by rw [he, hd], hu.trans ?_, hv.trans ?_⟩ <;>
      funext i <;> simp only [Terms.shift, combine] <;> ring

/-- Product feasibility on this plane, with no width or nonaxial constraints. -/
theorem product_iff (h : Fin 4 → ℕ) (s : Terms) (budget : ℕ) :
    (reduce h s).terms.product h ≤ budget ↔
      ∃ a b c d, (a * d - b * c : ℤ).natAbs = 1 ∧
        cost h (combine s.u s.v a b) * cost h (combine s.u s.v c d) ≤ budget := by
  obtain ⟨r, red⟩ := reduce_spec h s
  constructor
  · intro hb
    obtain ⟨a, b, c, d, hd, hu, hv⟩ := r.unimodular
    exact ⟨a, b, c, d, hd, by rw [← hu, ← hv]; exact hb⟩
  · rintro ⟨a, b, c, d, hd, hb⟩
    exact (r.minimum red a b c d (by intro he; simp [he] at hd)).trans hb

private theorem step_v (s : Terms) :
    (step h s).v = combine s.u s.v (shear h s.u s.v) 1 := by
  rw [step_eq]
  rfl

private theorem run_bound (h : Fin 4 → ℕ) (s : Terms) (n : ℕ) :
    (run h s n).swaps ≤ n + (cost h s.u).log2 + 2 := by
  rw [run]
  split
  case isFalse => simp; omega
  rename_i dw
  let t := (step h s).swap
  let p := (step h t).swap
  by_cases half : 0 < cost h t.u ∧ 2 * cost h t.u < cost h s.u
  · have next := run_bound h t (n + 1)
    have drop : (cost h t.u).log2 + 1 ≤ (cost h s.u).log2 := by
      rw [← Nat.log2_two_mul half.1.ne']
      exact (Nat.le_log2 (by omega)).mpr
        ((Nat.log2_self_le (by omega)).trans half.2.le)
    change (run h t (n + 1)).swaps ≤ _
    omega
  change (run h t (n + 1)).swaps ≤ _
  rw [run]
  split
  case isFalse => simp; omega
  rename_i dz
  change (run h p (n + 1 + 1)).swaps ≤ _
  rw [run]
  split
  case isFalse => simp
  rename_i dq
  exact False.elim (half ⟨Nat.zero_lt_of_lt dz,
    FourLogContraction.three_swaps (step_v s) (step_v t) (step_v p) dw dz dq⟩)
termination_by cost h s.u
decreasing_by assumption

/-- At most two swaps beyond the binary logarithm of the initial first cost.
Count one additional shear for the final round. -/
theorem swaps_le (h : Fin 4 → ℕ) (s : Terms) :
    (reduce h s).swaps ≤ (cost h s.u).log2 + 2 := by
  simpa only [reduce, Nat.zero_add] using run_bound h s 0

/-- After the first swap the new first cost is at most the geometric
mean of the two initial costs. A product cap controls the remaining work. -/
theorem swaps_le_of_product {bits : ℕ} (hb : 0 < bits) (cap : s.product h < 2 ^ (2 * bits)) :
    (reduce h s).swaps ≤ bits + 2 := by
  rw [reduce, run]
  split
  case isFalse => simp
  rename_i drop
  have le : cost h (step h s).v ≤ cost h s.v := by
    rw [step_v]
    have hm := shear_min h s.u s.v 0
    rwa [show combine s.u s.v 0 1 = s.v by funext i; simp [combine]] at hm
  have small : cost h (step h s).v < 2 ^ bits := by
    by_contra! ge
    apply cap.not_ge
    rw [Nat.mul_comm 2 bits, pow_mul, sq]
    exact Nat.mul_le_mul (ge.trans drop.le) (ge.trans le)
  have log : (cost h (step h s).v).log2 < bits := by
    by_cases hz : cost h (step h s).v = 0
    · rwa [hz, Nat.log2_zero]
    exact (Nat.log2_lt hz).mpr small
  exact (run_bound h (step h s).swap 1).trans
    (show 1 + (cost h (step h s).v).log2 + 2 ≤ bits + 2 by omega)

/-- A smaller product can force a one-log branch. Here every basis of
product one representing the given relation must have a zero coefficient. -/
theorem axial_optimum :
    let h : Fin 4 → ℕ := fun _ => 1
    let s : Terms := ⟨![1, 0, 0, 0], ![-1, 1, 0, 0], 1, 1⟩
    let t := (reduce h s).terms
    s.product h = 2 ∧ t.product h = 1 ∧ t.x = 0 ∧
      ∀ p, Rebased s p → p.product h = 1 → p.x = 0 ∨ p.y = 0 := by
  intro h s t
  have hk : shear h s.u s.v = 1 := by unfold s h; decide
  have he : t = s.shift 1 := by
    change (run h s 0).terms = _
    rw [run]
    simp only [step_eq, hk, if_neg (show ¬ cost h (s.shift 1).v < cost h s.u by
      unfold s h; decide)]
  rw [he]
  refine ⟨by rfl, by rfl, by rfl, ?_⟩
  intro p r hp
  obtain ⟨a, b, c, d, hd, hu, hv⟩ := r.unimodular
  have hr := congrFun r.relation 0
  unfold Terms.product at hp
  rw [hu, hv] at hp
  simp [h, s, cost, combine] at hp
  simp [Terms.relation, hu, hv, s, combine] at hr
  change p.x * (a - b) + p.y * (c - d) = 0 at hr
  by_cases hb : a - b = 0
  · have hne : c - d ≠ 0 := by
      intro hcd
      rw [sub_eq_zero.mp hb, sub_eq_zero.mp hcd, sub_self] at hd
      contradiction
    right
    rw [sub_eq_zero.mp hb] at hr
    simp only [sub_self, mul_zero, zero_add] at hr
    exact (mul_eq_zero.mp hr).resolve_right hne
  left
  have hcd : c - d = 0 := by
    by_contra hne
    have : b = 0 ∧ d = 0 := by omega
    simp [this.1, this.2] at hd
  rw [hcd, mul_zero, add_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_right hb

-- Consecutive Fibonacci columns exercise repeated swaps and eager entry storage.
#guard
  let h : Fin 4 → ℕ := fun _ => 1
  let s : Terms := ⟨![75025, 121393, 0, 0], ![121393, 196418, 0, 0], 17, -5⟩
  let t := (reduce h s).terms
  t.product h == 1 && (List.finRange 4).all fun i => t.relation i == s.relation i

end Max.Arithmetic.FourLogProducer
