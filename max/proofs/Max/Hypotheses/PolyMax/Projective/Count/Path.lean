import Max.Hypotheses.PolyMax.Projective.Count.Fiber

/-! # Mixed signed counts are constant throughout a coefficient orthant -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

private def segment {m : ℕ} (a b : Fin m → ℝ) (t : ℝ) :=
  (1-t) • a + t • b

@[simp] private theorem start {m : ℕ} (a b : Fin m → ℝ) : segment a b 0 = a := by
  simp [segment]

@[simp] private theorem finish {m : ℕ} (a b : Fin m → ℝ) : segment a b 1 = b := by
  simp [segment]

private theorem nz_segment (same : ∀ j, 0 < c j * c' j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin n) : segment c c' t j ≠ 0 := by
  have nz : c j ≠ 0 := left_ne_zero_of_mul (same j).ne'
  have g : 0 < segment c c' t j * c j := by
    simp only [segment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases ht.2.eq_or_lt with h|h
    · rw [h]
      simpa [mul_comm] using same j
    have a := mul_pos (sub_pos.mpr h) (mul_self_pos.mpr nz)
    have b := mul_nonneg ht.1 (same j).le
    linarith
  exact left_ne_zero_of_mul g.ne'

private theorem exponent_box (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, 0 ≤ r' i) :
    ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, segment r r' t i ∈ Icc (0 : ℝ) N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (‖r‖ + ‖r'‖)
  refine ⟨N, fun t ht i => ?_⟩
  simp only [segment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have u := (le_abs_self (r i)).trans (norm_le_pi_norm r i)
  have v := (le_abs_self (r' i)).trans (norm_le_pi_norm r' i)
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hr i)) (mul_nonneg ht.1 (hr' i)),
    le_trans (add_le_add (mul_le_of_le_one_left (hr i) (sub_le_self _ ht.1))
      (mul_le_of_le_one_left (hr' i) ht.2)) ((add_le_add u v).trans hN.le)⟩

private def deform (d c c' : Fin n → ℝ) (r r' : Fin b → ℝ) (s : Finset (Fin b))
    (p : ℝ × (Fin b → ℂ)) :=
  mixed d (segment c c' p.1) (segment r r' p.1) s p.2

private theorem deform_smooth (c c' : Fin n → ℝ) (r r' : Fin b → ℝ)
    (t : ℝ) (hn : NoPole d (project s y)) :
    ContDiffAt ℝ 2 (deform d c c' r r' s) (t,y) := by
  have cp : ContDiffAt ℝ 2 (fun p : ℝ × (Fin b → ℂ) => project s p.2) (t,y) :=
    (project s).contDiff.contDiffAt.comp _ contDiffAt_snd
  have sc {m : ℕ} (a a' : Fin m → ℝ) :
      ContDiffAt ℝ 2 (fun p : ℝ × (Fin b → ℂ) => segment a a' p.1) (t,y) :=
    ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_const).add
      (contDiffAt_fst.smul contDiffAt_const)
  unfold deform mixed
  exact (smooth_family (D := fun _ => d) contDiffAt_const (sc c c') (sc r r') cp hn).add
    (contDiffAt_snd.sub cp)

/-- Signed count with the slots in s confined to the specified real arcs. -/
def degree (d c : Fin n → ℝ) (r : Fin b → ℝ) (S : Finset (Fin b → ℂ))
    (s : Finset (Fin b)) (a : Fin b → Finset (Fin n)) :=
  ∑ y ∈ restricted d S s a, ∏ i ∈ s, orientation (slope d (weights d c r y) y i).re

theorem Fiber.degree_eq (h : Fiber d c r S) (pos : ∀ i, 0 ≤ r i)
    (s : Finset (Fin b)) (a : Fin b → Finset (Fin n)) :
    degree d c r S s a = ∑ y ∈ restricted d S s a,
      orientation (fderiv ℝ (mixed d c r s) y).det := by
  refine sum_congr rfl fun y hy => ?_
  have mem := (mem_filter.mp hy).1
  exact (mixed_orientation pos ((h.mem y).mp mem).1
    ((h.restricted_iff s a y).mp hy).2 (h.simple y mem)).symm

theorem Fiber.degree_invariant [NeZero n] (hd : Function.Injective d) (zero : d 0 = 0)
    (same : ∀ j, 0 < c j * c' j) (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, 0 ≤ r' i)
    (h : Fiber d c r S) (h' : Fiber d c' r' T)
    (s : Finset (Fin b)) (a : Fin b → Finset (Fin n)) :
    degree d c r S s a = degree d c' r' T s a := by
  have C : IsCompact (segment c c' '' Icc 0 1) :=
    isCompact_Icc.image (by unfold segment; fun_prop)
  obtain ⟨N,hN⟩ := exponent_box hr hr'
  obtain ⟨K,cK,pole,trap⟩ := Compact.trapped hd zero C
    (by rintro _ ⟨t,ht,rfl⟩; exact nz_segment same ht) b N
  let p := fun u => u = a
  let U := {y | NoPole d (project s y) ∧ p (labels d s y)}
  have sub : {y ∈ K | project s y = y ∧ p (labels d s y)} ⊆ U :=
    fun y hy => ⟨by rw [hy.2.1]; exact pole y hy.1,hy.2.2⟩
  let F := deform d c c' r r' s
  have reg (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (y : Fin b → ℂ) (hy : y ∈ U) :
      ContDiffAt ℝ 2 F (t,y) := deform_smooth c c' r r' t hy.1
  have hit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Fin b → ℂ) (hy : y ∈ U)
      (eq : F (t,y) = 0) : y ∈ K ∧ project s y = y ∧ p (labels d s y) := by
    obtain ⟨fix,sol⟩ := mixed_zero.mp eq
    change project s y = y at fix
    exact ⟨trap _ ⟨t,ht,rfl⟩ _ (hN t ht) y (by rw [← fix]; exact hy.1) sol,fix,hy.2⟩
  have lhs (x : Fin b → ℂ) : F (0,x) = mixed d c r s x := by simp [F,deform]
  have rhs (x : Fin b → ℂ) : F (1,x) = mixed d c' r' s x := by simp [F,deform]
  rw [h.degree_eq hr,h'.degree_eq hr']
  have inv := LocalDegree.invariant (sector_open d s p) reg (sector_trap cK pole s p)
    sub hit (a := restricted d S s a) (b := restricted d T s a)
    (fun x => by rw [lhs]; exact h.restricted_iff s a x)
    (fun x => by rw [rhs]; exact h'.restricted_iff s a x)
    (by simp only [lhs]; exact h.restricted_regular hr s a)
    (by simp only [rhs]; exact h'.restricted_regular hr' s a)
  simpa only [lhs,rhs] using inv

end
end Max.Hypotheses.PolyMax.Projective
