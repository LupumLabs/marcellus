import Max.Hypotheses.PolyMax.Packing.Incidence.Basic

/-! # Sign changes along coordinate paths in a cubical shell

Move the coordinates of a perturbed boundary point to a perturbed
positive corner, changing the coordinate that witnesses boundary
membership last. A zero on one of these segments has both transverse
coordinates among the endpoint and corner coordinates.
-/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Metric Finset

set_option autoImplicit false
noncomputable section

variable {x a b : Space} {u : Space → ℝ} {s w : ℝ}

/-- A closed cubical shell, specified coordinatewise. -/
def shell (x : Space) (s w : ℝ) : Set Space :=
  {y | (∀ i, |y i - x i| ≤ s + w/32) ∧ ∃ i, s - w/32 ≤ |y i - x i|}

theorem dist_le_three {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, |a i - b i| ≤ d) :
    dist a b ≤ 3*d := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*d),
    EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, d^2 := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa [Real.norm_eq_abs] using h i
    _ ≤ _ := by simp; nlinarith [sq_nonneg d]

private theorem segment_pos (cont : ∀ y ∈ shell x s w, ContinuousAt u y)
    (ha : ∀ i, |a i - x i| ≤ s + w/32) (hb : ∀ i, |b i - x i| ≤ s + w/32)
    {i j : Fin 3} (same : ∀ k, k ≠ i → b k = a k) (ne : j ≠ i)
    (fixed : s - w/32 ≤ |a j - x j|) (start : 0 < u a)
    (avoid : ∀ y ∈ shell x s w, (∀ k, k ≠ i → y k = a k) → u y ≠ 0) : 0 < u b := by
  let path (t : ℝ) : Space := (1-t) • a + t • b
  have frozen (t : ℝ) (k : Fin 3) (hk : k ≠ i) : path t k = a k := by
    simp [path, same k hk]
    ring
  have inside (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : path t ∈ shell x s w := by
    refine ⟨fun k => ?_, j, by rw [frozen t j ne]; exact fixed⟩
    obtain ⟨la, ra⟩ := abs_le.mp (ha k)
    obtain ⟨lb, rb⟩ := abs_le.mp (hb k)
    simp only [path, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have le := sub_nonneg.mpr ht.2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left la le, mul_le_mul_of_nonneg_left lb ht.1]
    linarith only [mul_le_mul_of_nonneg_left ra le, mul_le_mul_of_nonneg_left rb ht.1]
  have hpath : Continuous path := by unfold path; fun_prop
  have hc : ContinuousOn (u ∘ path) (Set.Icc (0:ℝ) 1) :=
    fun t ht => ((cont _ (inside t ht)).comp hpath.continuousAt).continuousWithinAt
  by_contra! stop
  have bounds : 0 ∈ Set.Icc ((u ∘ path) 1) ((u ∘ path) 0) := by
    simpa [path] using And.intro stop start.le
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hc bounds
  exact avoid _ (inside t ht) (frozen t) e

private theorem corner_pos (cont : ∀ y ∈ shell x s w, ContinuousAt u y)
    (ha : a ∈ shell x s w)
    (hb : ∀ i, s - w/32 ≤ |b i - x i| ∧ |b i - x i| ≤ s + w/32) (start : 0 < u a)
    (avoid : ∀ y ∈ shell x s w, ∀ i, (∀ k, k ≠ i → y k = a k ∨ y k = b k) → u y ≠ 0) :
    0 < u b := by
  obtain ⟨upper, j, hj⟩ := ha
  let v (A : Finset (Fin 3)) := WithLp.toLp 2 (fun k => if k ∈ A then b k else a k)
  have box (A) (i) : |v A i - x i| ≤ s + w/32 := by
    by_cases e : i ∈ A
    · simpa [v,e] using (hb i).2
    simpa [v,e] using upper i
  have ordinary (A) (i) (y) (hy : y ∈ shell x s w) (eq : ∀ k, k ≠ i → y k = v A k) :
      u y ≠ 0 := by
    refine avoid y hy i fun k hk => ?_
    rw [eq k hk]
    by_cases e : k ∈ A <;> simp [v,e]
  have face (A : Finset (Fin 3)) (out : j ∉ A) : 0 < u (v A) := by
    induction A using Finset.induction_on with
    | empty =>
      have eq : v ∅ = a := by ext k; simp [v]
      rw [eq]
      exact start
    | @insert i A _ ih =>
      obtain ⟨ne, hn⟩ := not_or.mp (mt mem_insert.mpr out)
      refine segment_pos cont (box A) (box (insert i A)) ?_ ne ?_ (ih hn) (ordinary A i)
      · intro k hk
        simp [v, hk]
      simpa [v, hn] using hj
  let A := univ.erase j
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, l ≠ j := exists_ne j
  refine segment_pos cont (box A) (fun i => (hb i).2) ?_ hl ?_ (face A (notMem_erase _ _))
    (ordinary A j)
  · intro k hk
    simp [A, v, hk]
  simpa [A, v, hl] using (hb l).1

/-- After any coordinatewise changes of size at most w/32, some coordinate
line determined by the two boundary points and the positive corner contains
a zero in the shell. The three possible transverse labels are fixed before
choosing the perturbation. -/
theorem Signs.cross (signs : Signs u x s w) (hw : 0 < w)
    (cont : ∀ y ∈ shell x s w, ContinuousAt u y) :
    ∃ v : Fin 3 → Fin 3 → ℝ, ∀ f : Fin 3 → ℝ → ℝ,
      (∀ i t, |f i t - t| ≤ w/32) →
      ∃ y ∈ shell x s w, u y = 0 ∧ ∃ i, ∀ k, k ≠ i → ∃ j, y k = f k (v k j) := by
  obtain ⟨⟨a, ha, pos⟩, b, hb, neg⟩ := signs
  refine ⟨fun k => ![a k, b k, x k + s], fun f hf => ?_⟩
  let point (z : Space) := WithLp.toLp 2 (fun k => f k (z k))
  let c : Space := WithLp.toLp 2 (fun k => f k (x k + s))
  have ball_mem (z : Space) : point z ∈ ball z (w/8) :=
    mem_ball.mpr ((dist_le_three (by positivity : 0 ≤ w/32) (fun i => hf i (z i))).trans_lt
      (by linarith))
  have inside (z : Space) (hz : Boundary x s z) : point z ∈ shell x s w := by
    obtain ⟨up, j, eq⟩ := hz
    refine ⟨fun i => ?_, j, ?_⟩
    · change |f i (z i) - x i| ≤ _
      linarith [abs_sub_le (f i (z i)) (z i) (x i), hf i (z i), up i]
    change _ ≤ |f j (z j) - x j|
    have e := abs_sub_le (z j) (f j (z j)) (x j)
    rw [abs_sub_comm (z j) (f j (z j))] at e
    linarith [hf j (z j)]
  have corner (i) : s - w/32 ≤ |c i - x i| ∧ |c i - x i| ≤ s + w/32 := by
    obtain ⟨lo, hi⟩ := abs_le.mp (hf i (x i+s))
    have sn := (abs_nonneg _).trans (ha.1 i)
    change s - w/32 ≤ |f i (x i+s) - x i| ∧ |f i (x i+s) - x i| ≤ _
    exact ⟨by linarith [le_abs_self (f i (x i+s) - x i)], abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_contra bad
  have plus : 0 < u c := by
    refine corner_pos cont (inside a ha) corner (pos _ (ball_mem a)) ?_
    intro y hy i eq zero
    refine bad ⟨y, hy, zero, i, fun k hk => ?_⟩
    rcases eq k hk with e|e
    · exact ⟨0, e⟩
    exact ⟨2, e⟩
  have minus : 0 < -u c := by
    refine corner_pos (u := fun z => -u z) (fun z hz => (cont z hz).neg)
      (inside b hb) corner (neg_pos.mpr (neg _ (ball_mem b))) ?_
    intro y hy i eq zero
    refine bad ⟨y, hy, neg_eq_zero.mp zero, i, fun k hk => ?_⟩
    rcases eq k hk with e|e
    · exact ⟨1, e⟩
    exact ⟨2, e⟩
  linarith

end
end Max.Hypotheses.PolyMax.Packing.Incidence
