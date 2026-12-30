import Max.Hypotheses.PolyMax.Balance.Variation.Pivot

/-! # Variation of signs for power sums

A product of `n` linear factors bringing the coefficients to one sign
bounds the number of zeros by `n`. Coefficients may vanish, including
after multiplication by the factors. Repeated slopes are allowed.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {a c : ι → ℝ} {β b : ℝ} {B : List ℝ}

def multiplier (B : List ℝ) (s : ℝ) := (B.map fun b => b - s).prod

/-- An unordered list of linear factors making all nonzero coefficients
of one sign, possibly by making some of the coefficients zero. -/
def Aligned (a c : ι → ℝ) (B : List ℝ) : Prop :=
  ∀ i j, 0 ≤ (c i * multiplier B (a i)) * (c j * multiplier B (a j))

theorem Aligned.step (h : Aligned a c (b :: B)) :
    Aligned a (fun i => c i * (b - a i)) B := by
  intro i j
  simpa only [multiplier, List.map_cons, List.prod_cons, mul_assoc] using h i j

private theorem Aligned.skip (h : Aligned a c (b :: B)) {x : ℝ}
    (pos : ∀ i, 0 < 1 + a i * x) (bad : 1 + b * x ≤ 0) : Aligned a c B := by
  intro i j
  have neg (k : ι) : (b - a k) * x < 0 := by linarith [pos k]
  have e : 0 < (b - a i) * (b - a j) := by
    have hp := mul_pos_of_neg_of_neg (neg i) (neg j)
    rw [mul_mul_mul_comm] at hp
    exact pos_of_mul_pos_left hp (mul_self_nonneg x)
  apply nonneg_of_mul_nonneg_right _ e
  have eq := h.step i j
  rw [show ((b - a i) * (b - a j)) *
      (c i * multiplier B (a i) * (c j * multiplier B (a j))) =
      c i * (b - a i) * multiplier B (a i) * (c j * (b - a j) * multiplier B (a j)) by ring]
  exact eq

variable [Fintype ι]

private theorem no_root (active : Detects a c) (h : Aligned a c []) {x : ℝ}
    (pos : ∀ i, 0 < 1 + a i * x) (zero : ∑ i, c i * value β (a i) x = 0) : False := by
  obtain ⟨j, ne⟩ : ∃ j, c j ≠ 0 := by
    by_contra! all
    obtain ⟨f, nf⟩ := active
    exact nf (by simp [all])
  have hp (i : ι) : 0 < value β (a i) x := Real.rpow_pos_of_pos (pos i) _
  have strict : 0 < c j * ∑ i, c i * value β (a i) x := by
    rw [mul_sum]
    apply sum_pos'
    · intro i _
      rw [← mul_assoc]
      exact mul_nonneg (by simpa [multiplier] using h j i) (hp i).le
    exact ⟨j, mem_univ _, by rw [← mul_assoc]; exact mul_pos (mul_self_pos.mpr ne) (hp _)⟩
  simp [zero] at strict

private theorem between {u x y z : ℝ} (hx : 0 < 1 + u * x) (hy : 0 < 1 + u * y)
    (hz : z ∈ Set.Icc x y) : 0 < 1 + u * z := by
  rcases le_total 0 u with hu | hu
  · exact hx.trans_le (by gcongr; exact hz.1)
  exact hy.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hz.2 hu) _)

/-- Descartes bound with arbitrary sign-correcting factors and marks
for the first derivative. No order or distinctness assumptions on the
slopes or pivots are needed. -/
theorem count_of_aligned (hb : 0 < β) (active : Detects a c) (h : Aligned a c B)
    (T U : Finset ℝ) (sub : U ⊆ T)
    (pos : ∀ x ∈ T, ∀ i, 0 < 1 + a i * x)
    (roots : ∀ x ∈ T, ∑ i, c i * value β (a i) x = 0)
    (marks : ∀ x ∈ U, ∑ i, c i * tangent β (a i) x = 0) :
    T.card + U.card ≤ B.length := by
  classical
  induction B generalizing β c T U with
  | nil =>
    have empty : T = ∅ := eq_empty_of_forall_notMem fun x hx =>
      no_root active h (pos x hx) (roots x hx)
    simp [empty, (show U = ∅ by simpa [empty] using sub)]
  | cons b B ih =>
    rw [List.length_cons]
    by_cases pb : ∀ x ∈ T, 0 < 1 + b * x
    swap
    · push Not at pb
      obtain ⟨x, hx, bad⟩ := pb
      exact (ih hb active (h.skip (pos x hx) bad) T U sub pos roots marks).trans
        (Nat.le_succ _)
    rcases T.eq_empty_or_nonempty with empty | ⟨x₀, hx₀⟩
    · simp [empty, (show U = ∅ by simpa [empty] using sub)]
    let d (i : ι) := c i * (b - a i)
    let Q (x : ℝ) := (∀ i, 0 < 1 + a i * x) ∧
      ∑ i, d i * value (β + 1) (a i) x = 0
    have less (t : Finset ℝ) (ht : ∀ x ∈ t, Q x) : t.card ≤ B.length := by
      simpa using ih (by positivity : 0 < β + 1) (active.pivot (pb _ hx₀) (roots _ hx₀))
        h.step t ∅ (empty_subset _) (fun x hx => (ht x hx).1)
        (fun x hx => (ht x hx).2) (by simp)
    have fin : {x | Q x}.Finite := by
      by_contra inf
      obtain ⟨t, inc, size⟩ := Set.Infinite.exists_subset_card_eq inf (B.length + 1)
      exact (Nat.not_succ_le_self _) (size.symm.le.trans (less t fun _ hx => inc hx))
    let Z := fin.toFinset
    have budget : Z.card ≤ B.length := less _ fun _ hz => fin.mem_toFinset.mp hz
    have marked : U ⊆ Z ∩ T := fun x hx => mem_inter.mpr ⟨fin.mem_toFinset.mpr
      ⟨pos x (sub hx), pivot_zero b (pos x (sub hx)) (roots x (sub hx)) (marks x hx)⟩, sub hx⟩
    have gaps : T.card ≤ (Z \ T).card + 1 := by
      apply card_le_of_interleaved
      intro x hx y hy lt gap
      have hp (t : ℝ) (ht : t ∈ Set.Icc x y) (i : ι) : 0 < 1 + a i * t :=
        between (pos x hx i) (pos y hy i) ht
      have hp' (t : ℝ) (ht : t ∈ Set.Icc x y) : 0 < 1 + b * t :=
        between (pb x hx) (pb y hy) ht
      let f (t : ℝ) := (1 + b * t) ^ β * ∑ i, c i * value β (a i) t
      let g (t : ℝ) := β * (1 + b*t) ^ (β - 1) * ∑ i, d i * value (β + 1) (a i) t
      have der (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt f (g t) t :=
        pivot_derivative c β (hp t ht) (hp' t ht)
      obtain ⟨z, hz, zero⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) lt
        (fun t ht => (der t ht).continuousAt.continuousWithinAt)
        (by simp [f, roots x hx, roots y hy]) (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
      have hz' := Set.Ioo_subset_Icc_self hz
      have nzb := mul_pos hb (Real.rpow_pos_of_pos (hp' z hz') (β - 1))
      exact ⟨z, mem_sdiff.mpr ⟨fin.mem_toFinset.mpr
        ⟨hp z hz', (mul_eq_zero.mp zero).resolve_left nzb.ne'⟩, fun hs => gap z hs hz⟩, hz⟩
    have := card_le_card marked
    have := card_sdiff_add_card_inter Z T
    omega

end
end Max.Hypotheses.PolyMax.PowerKernel
