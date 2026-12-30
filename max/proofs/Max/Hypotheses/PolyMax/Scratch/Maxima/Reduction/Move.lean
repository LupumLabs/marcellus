import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Transfer

/-! # Prescribing where the positive axial sites move

Keep both negative sites, the plane, the charges and all off-axis sites fixed.
Each positive axial site can be moved to its own prescribed open side.
For every sufficiently small positive step, the total maximum count and
each of the two side counts are at least their original values.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Move

open Statement Geometry Filter Topology Offplane.Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

open scoped Classical

def step (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space)
    (U : Set (Fin n)) (t : ℝ) (j : Fin n) : Space :=
  if j ∈ axial p q o e then p j + (if j ∈ U then t else -t) • e else p j

variable {o : Space} {U : Set (Fin n)} {t : ℝ}

theorem continuous (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) (U : Set (Fin n)) :
    Continuous (step p q o e U) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ axial p q o e
  · by_cases m : j ∈ U <;> simp only [step, if_pos h, m, ↓reduceIte] <;> fun_prop
  simp only [step, if_neg h]
  exact continuous_const

theorem start (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) (U : Set (Fin n)) :
    step p q o e U 0 = p := by
  ext j
  simp [step]

theorem fixed {j : Fin n} (hj : q j < 0) : step p q o e U t j = p j := by
  have h : j ∉ axial p q o e := fun h => h.1.not_ge hj.le
  simp [step, h]

theorem frame (f : Frame p k l v b e) (hq : TwoNegative q k l) :
    Frame (step p q (p k) e U t) k l v b e := by
  refine ⟨f.unit, ?_, ?_, f.tangent, ?_, f.nonzero⟩
  · intro j
    unfold step
    split
    · rw [inner_add_right, real_inner_smul_right, f.tangent, mul_zero, add_zero, f.level]
    exact f.level j
  · rw [fixed hq.left, fixed hq.right]
    exact f.distinct
  rw [fixed hq.left, fixed hq.right]
  exact f.perp

theorem sign {j : Fin n} (he : e ≠ 0) (ht : 0 < t) (hj : j ∈ axial p q o e) :
    (j ∈ U → 0 < ⟪e,step p q o e U t j - o⟫) ∧
    (j ∉ U → ⟪e,step p q o e U t j - o⟫ < 0) := by
  have h : 0 < ‖e‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he)
  rw [step, if_pos hj, add_sub_right_comm, inner_add_right, hj.2,
    real_inner_smul_right, real_inner_self_eq_norm_sq, zero_add]
  constructor
  · intro a
    rw [if_pos a]
    exact mul_pos ht h
  intro a
  rw [if_neg a]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) h

theorem sides (p : Fin n → Space) (q : Fin n → ℝ) (o : Space) (U : Set (Fin n))
    (he : e ≠ 0) (ht : 0 < t) :
    sources (step p q o e U t) q o e = sources p q o e ∪ (axial p q o e ∩ U) ∧
    sources (step p q o e U t) q o (-e) = sources p q o (-e) ∪ (axial p q o e \ U) ∧
    axial (step p q o e U t) q o e = ∅ := by
  have facts (j : Fin n) :
      (j ∈ sources (step p q o e U t) q o e ↔ j ∈ sources p q o e ∪ (axial p q o e ∩ U)) ∧
      (j ∈ sources (step p q o e U t) q o (-e) ↔
        j ∈ sources p q o (-e) ∪ (axial p q o e \ U)) ∧
      j ∉ axial (step p q o e U t) q o e := by
    by_cases h : j ∈ axial p q o e
    · have s := sign (U := U) he ht h
      by_cases a : j ∈ U
      · have up := s.1 a
        simp [sources, axial, inner_neg_left, h.1, h.2, a, up, up.not_gt, up.ne']
      have dn := s.2 a
      simp [sources, axial, inner_neg_left, h.1, h.2, a, dn, dn.not_gt, dn.ne]
    have eq : step p q o e U t j = p j := if_neg h
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, h, false_and, or_false]
    exact ⟨by simp [sources, eq], by simp [sources, eq], fun bad => h ⟨bad.1, eq ▸ bad.2⟩⟩
  exact ⟨Set.ext fun j => (facts j).1, Set.ext fun j => (facts j).2.1,
    Set.eq_empty_iff_forall_notMem.mpr fun j => (facts j).2.2⟩

/-- Joint information at every sufficiently small positive step. -/
structure Result (p r : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n)
    (v e : Space) (b : ℝ) (U : Set (Fin n)) : Prop where
  inj : Function.Injective r
  frame : Frame r k l v b e
  left : r k = p k
  right : r l = p l
  static : ∀ j, j ∉ axial p q (p k) e → r j = p j
  up : sources r q (r k) e = sources p q (p k) e ∪ (axial p q (p k) e ∩ U)
  down : sources r q (r k) (-e) = sources p q (p k) (-e) ∪ (axial p q (p k) e \ U)
  clean : axial r q (r k) e = ∅
  total : (maxima p q v b).encard ≤ (maxima r q v b).encard
  more : (above (maxima p q v b) (p k) e).encard ≤ (above (maxima r q v b) (r k) e).encard
  other : (above (maxima p q v b) (p k) (-e)).encard ≤
    (above (maxima r q v b) (r k) (-e)).encard

theorem eventually_result (inj : Function.Injective p) (hq : TwoNegative q k l)
    (f : Frame p k l v b e) (U : Set (Fin n)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Result p (step p q (p k) e U t) q k l v e b U := by
  let r := step p q (p k) e U
  have cont := continuous p q (p k) e U
  have lim : Tendsto (fun t => (r t, q)) (𝓝[>] 0) (𝓝 (p,q)) := by
    have h : Tendsto r (𝓝[>] 0) (𝓝 p) := by
      simpa only [r, start] using (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    exact h.prodMk_nhds tendsto_const_nhds
  have distinct : ∀ᶠ d : Stable.Data n in 𝓝 (p,q), Function.Injective d.1 :=
    eventually_injective_family (g := fun j (d : Stable.Data n) => d.1 j)
      (fun _ => by fun_prop) inj
  filter_upwards [self_mem_nhdsWithin, lim.eventually distinct,
    lim.eventually (Transfer.total f.unit f.level q),
    lim.eventually (Transfer.side f.unit f.level q (p k) e),
    lim.eventually (Transfer.side f.unit f.level q (p k) (-e))] with t ht ii all up dn
  have fr := frame (t := t) (U := U) f hq
  obtain ⟨a,c,g⟩ := sides p q (p k) U f.nonzero ht
  refine ⟨ii,fr,fixed hq.left,fixed hq.right,fun j hj => if_neg hj,?_,?_,?_,
    all fr.level,?_,?_⟩
  all_goals rw [fixed hq.left]
  exacts [a,c,g,up fr.level,dn fr.level]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Move
