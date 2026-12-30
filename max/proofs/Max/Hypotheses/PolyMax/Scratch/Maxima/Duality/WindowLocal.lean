import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowTail

/-! # Stability of strict certificates on a compact ray

The determinant is allowed to vanish at three prescribed contacts. Strict
positivity of each residual at its own contact is enough for stability as
the contacts and coefficients move together. The contact equations are
the only equalities which need to persist.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowLocal

open WindowBlock WindowTail Schur Filter Topology
open Set (Icc)

set_option autoImplicit false
noncomputable section

/-- Closed parameter interval, including both ends of the compactification. -/
def interval : Set ℝ := Icc (-1) 1

/-- A simple contact for the kernel vector, with a determinant of order two. -/
structure Strict (W : Data) (z : Ray) : Prop where
  interior : z.1 ^ 2 < 1
  pivots : Good (matrix W z.1)
  second : 0 < residual W z 0

/-- Strict inequalities needed at a fixed base pair. -/
structure Stable (W : Data) (p : Pair) : Prop where
  lead : 0 < W 2
  anchor : Strict W origin
  first : Strict W p.1
  second : Strict W p.2
  away : ∀ k ∈ interval, k ≠ 0 → k ≠ p.1.1 → k ≠ p.2.1 → 0 < det (matrix W k)

variable {W : Data} {p : Pair} {z : Ray} {k : ℝ}

theorem at_contact (a : Strict W z) (h : Hit W z) : det (matrix W z.1) = 0 := by
  have e := factor h z.1
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left
    (pow_ne_zero 2 (show 0 < height z.1 from sub_pos.mpr a.interior).ne')

theorem determinant (s : Stable W p) (h₁ : Hit W p.1) (h₂ : Hit W p.2) (hk : k ∈ interval) :
    0 ≤ det (matrix W k) ∧ (det (matrix W k) = 0 → Good (matrix W k)) := by
  by_cases e : k = 0
  · subst k
    exact ⟨(at_contact s.anchor (automatic W)).ge, fun _ => s.anchor.pivots⟩
  by_cases a : k = p.1.1
  · subst k
    exact ⟨(at_contact s.first h₁).ge, fun _ => s.first.pivots⟩
  by_cases b : k = p.2.1
  · subst k
    exact ⟨(at_contact s.second h₂).ge, fun _ => s.second.pivots⟩
  have lt := s.away k hk e a b
  exact ⟨lt.le, fun eq => (lt.ne' eq).elim⟩

/-- The strict pivots propagate across the closed interval from the anchor. -/
theorem pivots (s : Stable W p) (h₁ : Hit W p.1) (h₂ : Hit W p.2) (hk : k ∈ interval) :
    Good (matrix W k) := by
  have h : Continuous (fun t => min (matrix W t).c (pivot (matrix W t))) := by
    simp only [pivot, matrix, height, offset]
    fun_prop
  rw [Good, ← lt_min_iff]
  by_contra! bad
  obtain ⟨t, ht, eq⟩ := isPreconnected_Icc.intermediate_value
    (show k ∈ Icc (-1 : ℝ) 1 from hk) (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    h.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
      ⟨bad, (lt_min s.anchor.pivots.1 s.anchor.pivots.2).le⟩)
  obtain ⟨nn, root⟩ := determinant s h₁ h₂ ht
  have hp := root (Schur.boundary nn eq)
  exact (lt_min hp.1 hp.2).ne' eq

theorem ready (s : Stable W p) (h₁ : Hit W p.1) (h₂ : Hit W p.2) : Ready W p :=
  ⟨s.lead, h₁, h₂, fun _ hk => pivots s h₁ h₂ hk,
    fun _ hk => (determinant s h₁ h₂ hk).1⟩

set_option maxHeartbeats 2000000 in
private theorem continuous_residual :
    Continuous (fun u : (Data × Ray) × ℝ => residual u.1.1 u.1.2 u.2) := by
  simp only [WindowTail.residual, form, det, matrix, plus, slope, tail, height, offset]
  fun_prop

private theorem continuous_det : Continuous (fun u : Data × ℝ => det (matrix u.1 u.2)) := by
  simp only [det, matrix, height, offset]
  fun_prop

private theorem continuous_min :
    Continuous (fun u : Data × ℝ => min (matrix u.1 u.2).c (pivot (matrix u.1 u.2))) := by
  simp only [pivot, matrix, height, offset]
  fun_prop

variable {T : Type*} [TopologicalSpace T] {x : T} {F : T → Data} {a b : T → Ray}

private theorem near_value {g : Data → Ray → ℝ → ℝ}
    (cg : Continuous (fun u : (Data × Ray) × ℝ => g u.1.1 u.1.2 u.2))
    (f : ContinuousAt F x) (c : ContinuousAt a x) (s : 0 < g (F x) (a x) 0) :
    ∀ᶠ u : T × ℝ in 𝓝 (x, (a x).1), 0 < g (F u.1) (a u.1) (u.2 - (a u.1).1) := by
  let Z := (x, (a x).1)
  let G (u : T × ℝ) := ((F u.1, a u.1), u.2 - (a u.1).1)
  have fst : ContinuousAt (@Prod.fst T ℝ) Z := continuousAt_fst
  have cf := f.comp fst
  have ca := c.comp fst
  have cG : ContinuousAt G Z := (cf.prodMk ca).prodMk (continuousAt_snd.sub ca.fst)
  have pos : 0 < g (G Z).1.1 (G Z).1.2 (G Z).2 := by simpa [G, Z] using s
  exact (cg.continuousAt.comp cG).eventually (lt_mem_nhds pos)

/-- Uniformity at the moving contact uses the continuous polynomial quotient. -/
theorem near_contact (f : ContinuousAt F x) (c : ContinuousAt a x)
    (s : Strict (F x) (a x)) (h : ∀ᶠ t in 𝓝 x, Hit (F t) (a t)) :
    ∀ᶠ u : T × ℝ in 𝓝 (x, (a x).1), 0 ≤ det (matrix (F u.1) u.2) := by
  have cg := near_value (g := WindowTail.residual) continuous_residual f c s.second
  have hg : ContinuousAt (fun t => height (a t).1) x := continuousAt_const.sub (c.fst.pow 2)
  have ht : 0 < height (a x).1 := sub_pos.mpr s.interior
  have first : ContinuousAt (@Prod.fst T ℝ) (x, (a x).1) := continuousAt_fst
  filter_upwards [first.eventually h, cg, first.eventually (hg.eventually (lt_mem_nhds ht))]
    with u hu hr hp
  have pos : 0 < height (a u.1).1 := hp
  have hit : Hit (F u.1) (a u.1) := hu
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos pos)
  rw [factor hit]
  exact mul_nonneg (sq_nonneg _) hr.le

/-- A continuous solution of the linear equations through a stable base point
gives a full neighborhood of valid certificates. -/
theorem neighborhood {A : T → Pair} (f : ContinuousAt F x) (c : ContinuousAt A x)
    (s : Stable (F x) (A x)) (h₁ : ∀ᶠ t in 𝓝 x, Hit (F t) (A t).1)
    (h₂ : ∀ᶠ t in 𝓝 x, Hit (F t) (A t).2) : ∀ᶠ t in 𝓝 x, Ready (F t) (A t) := by
  have first := h₁.self_of_nhds
  have second := h₂.self_of_nhds
  have near (k : ℝ) : ContinuousAt (fun u : T × ℝ => (F u.1, u.2)) (x,k) :=
    (f.comp continuousAt_fst).prodMk continuousAt_snd
  have good : ∀ᶠ t in 𝓝 x, ∀ k ∈ interval, Good (matrix (F t) k) := by
    apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
    intro k hk
    have m := pivots s first second hk
    have a := continuous_min.continuousAt.comp (near k)
    exact (a.eventually (lt_mem_nhds (lt_min m.1 m.2))).mono fun _ h => lt_min_iff.mp h
  have sign : ∀ᶠ t in 𝓝 x, ∀ k ∈ interval, 0 ≤ det (matrix (F t) k) := by
    apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
    intro k hk
    by_cases e : k = 0
    · subst k
      exact near_contact (a := fun _ => origin) f continuousAt_const s.anchor
        (Eventually.of_forall fun _ => automatic _)
    by_cases u : k = (A x).1.1
    · subst k
      exact near_contact f c.fst s.first h₁
    by_cases v : k = (A x).2.1
    · subst k
      exact near_contact f c.snd s.second h₂
    exact ((continuous_det.continuousAt.comp (near k)).eventually
      (lt_mem_nhds (s.away k hk e u v))).mono fun _ h => h.le
  have lead := (continuous_apply (2 : Fin 10)).continuousAt.comp f
  filter_upwards [h₁, h₂, good, sign, lead.eventually (lt_mem_nhds s.lead)]
    with t ha hb hg hd hp using ⟨hp, ha, hb, hg, hd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowLocal
