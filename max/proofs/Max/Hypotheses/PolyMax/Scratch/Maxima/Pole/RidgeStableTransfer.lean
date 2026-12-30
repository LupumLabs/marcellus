import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSample
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableChart
import Max.Hypotheses.PolyMax.Lift

/-! # Simultaneous transport of all maxima to rational data

Preserve every original maximum by one injective assignment into the new
maximum set. A maximum strictly on either side of the line of the marks
remains strictly on that side. Axial maxima are retained without a side
condition. The labels of positive sites on the chosen strict side are
unchanged. Axial positive sites end up strictly on the opposite side.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableTransfer

open Electrostatics Challenge Filter Topology Ridge RidgeFar DefectBasic RidgeAxisFrame
  RidgeBoxPlane RidgeStableLocal RidgeStableSample
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n} {v e X : Space}
  {b : ℝ} {r : Sample n}

/-- Oriented two-negative data with distinct sites. -/
structure System (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (v e : Space)
    (b : ℝ) : Prop extends Frame p i l v e b where
  inj : Function.Injective p
  left : q i < 0
  right : q l < 0
  pos : ∀ j, j ≠ i → j ≠ l → 0 < q j

/-- Up is always the selected orientation of the rational instance. -/
def up := pt 0 1

/-- The positive labels in the chosen strict side. -/
def near (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (e : Space) :=
  {j | 0 < q j ∧ p j ∈ side p i e}

/-- The set of genuine maxima in the chosen strict side. -/
def high (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (v e : Space) (b : ℝ) :=
  {x | Maximum p q v b x ∧ x ∈ side p i e}

theorem fst (h : Ready r i l) : r.p i = pt 1 0 := by
  simp [Sample.p, h.first.1, h.first.2]

theorem snd (h : Ready r i l) : r.p l = pt (-1) 0 := by
  simp [Sample.p, h.second.1, h.second.2]

/-- Every standard rational input is an admissible real configuration. -/
theorem standard (h : Ready r i l) : System r.p r.q i l normal up 0 := by
  have ne : r.p i ≠ r.p l := by rw [fst h, snd h]; norm_num [pt_eq]
  have perp : ⟪up, r.p l - r.p i⟫ = 0 := by
    rw [snd h, fst h, up, pt_sub, pt_inner]
    ring
  have nz : up ≠ 0 := by simp [up, pt_zero]
  refine ⟨⟨unit, fun _ => flat .., ne, flat .., perp, nz⟩, h.inj, ?_, ?_, ?_⟩
  · unfold Sample.q
    exact_mod_cast h.left
  · unfold Sample.q
    exact_mod_cast h.right
  · intro j ji jl
    unfold Sample.q
    exact_mod_cast h.pos j ji jl

private theorem sign (h : System p q i l v e b) (j : Fin n) :
    0 < q j ↔ j ≠ i ∧ j ≠ l := by
  constructor
  · intro pos
    exact ⟨fun eq => h.left.not_ge (eq ▸ pos.le), fun eq => h.right.not_ge (eq ▸ pos.le)⟩
  exact fun hh => h.pos j hh.1 hh.2

theorem above (h : Ready r i l) (j : Fin n) : r.p j ∈ side r.p i up ↔ 0 < r.y j := by
  change 0 < ⟪up, r.p j - r.p i⟫ ↔ _
  rw [fst h, up, Sample.p, pt_sub, pt_inner]
  simp

theorem below (h : Ready r i l) (j : Fin n) : r.p j ∈ side r.p i (-up) ↔ r.y j < 0 := by
  change 0 < ⟪-up, r.p j - r.p i⟫ ↔ _
  rw [fst h, inner_neg_left, up, Sample.p, pt_sub, pt_inner]
  simp

/-- Every positive site has a strict side in a standard rational input. -/
theorem no_axis (h : Ready r i l) (j : Fin n) (pos : 0 < r.q j) :
    r.p j ∈ side r.p i up ∨ r.p j ∈ side r.p i (-up) := by
  obtain ⟨ji,jl⟩ := (sign (standard h) j).mp pos
  rw [above h, below h]
  exact (h.off j ji jl).symm.lt_or_gt

/-- No global regularity hypothesis is needed for finiteness of the maximum set. -/
theorem finite (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (q : Fin n → ℝ) :
    {x | Maximum p q v b x}.Finite := by
  refine (isolated_equilibria_finite p q).1.subset fun x h => ?_
  have reg := regular hv level h
  exact ⟨reg.1, reg.isolated.mono fun _ iso eq => iso eq.2⟩

private theorem preserves_sign (A : Axes p i l v e b) (X : Space) :
    (∀ᶠ y in 𝓝 (RidgeStableChart.chart A X), X ∈ side p i e → 0 < ⟪up, y - pt 1 0⟫) ∧
    (∀ᶠ y in 𝓝 (RidgeStableChart.chart A X), X ∈ side p i (-e) → 0 < ⟪-up, y - pt 1 0⟫) := by
  have h : ⟪up, RidgeStableChart.chart A X - pt 1 0⟫ = A.height X / A.L := by
    rw [up, RidgeStableChart.chart, pt_sub, pt_inner]
    ring
  have he : ⟪e, X - p i⟫ = ‖e‖ * A.height X := by
    conv_lhs => rw [← A.align]
    rw [real_inner_smul_left, A.left, ← sub_sub, inner_sub_right, real_inner_smul_right,
      A.orth, mul_zero, sub_zero, real_inner_comm]
    rfl
  constructor
  · by_cases hs : X ∈ side p i e
    · have pos := (RidgeStableChart.above A X).mpr hs
      rw [← h] at pos
      have ct : Continuous (fun y : Space => ⟪up, y - pt 1 0⟫) := by fun_prop
      exact (ct.continuousAt.eventually (lt_mem_nhds pos)).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hy => (hs hy).elim
  by_cases hs : X ∈ side p i (-e)
  · change 0 < ⟪-e, X - p i⟫ at hs
    rw [inner_neg_left, neg_pos, he] at hs
    have hy : A.height X < 0 := lt_of_not_ge fun nn => hs.not_ge (mul_nonneg (norm_nonneg _) nn)
    have pos : 0 < ⟪-up, RidgeStableChart.chart A X - pt 1 0⟫ := by
      rw [inner_neg_left, neg_pos, h]
      exact div_neg_of_neg_of_pos hy A.pos
    have ct : Continuous (fun y : Space => ⟪-up, y - pt 1 0⟫) := by fun_prop
    exact (ct.continuousAt.eventually (lt_mem_nhds pos)).mono fun _ hy _ => hy
  exact Eventually.of_forall fun _ hy => (hs hy).elim

/-- A single rational sample retains all maxima, both strict-side counts, and
exactly the positive labels on the selected strict side. -/
theorem resample (h : System p q i l v e b) :
    ∃ r : Sample n, Ready r i l ∧ {j | 0 < r.q j} = {j | 0 < q j} ∧
      near r.p r.q i up = near p q i e ∧
      ∃ Y : {x | Maximum p q v b x} → Space, Function.Injective Y ∧
        ∀ x, Maximum r.p r.q normal 0 (Y x) ∧
          (x.val ∈ side p i e → Y x ∈ side r.p i up) ∧
          (x.val ∈ side p i (-e) → Y x ∈ side r.p i (-up)) := by
  let A := axes h.toFrame
  let a (j : Fin n) := A.offset (p j) / A.L
  let c (j : Fin n) := A.height (p j) / A.L
  let J := {x | Maximum p q v b x}
  haveI : Finite J := finite h.unit h.level q
  let X (x : J) := RidgeStableChart.chart A x.val
  let U (x : J) := {y : Space |
    (x.val ∈ side p i e → 0 < ⟪up, y - pt 1 0⟫) ∧
    (x.val ∈ side p i (-e) → 0 < ⟪-up, y - pt 1 0⟫)}
  have inj : Function.Injective (sites a c) :=
    fun j k eq => h.inj ((RidgeStableChart.same A (h.level j) (h.level k)).mp eq)
  have dist : Function.Injective X := by
    intro x y eq
    have hx : Maximum p q v b x.val := x.property
    have hy : Maximum p q v b y.val := y.property
    exact Subtype.ext ((RidgeStableChart.same A hx.2.1 hy.2.1).mp eq)
  have kept : ∀ x : J, Maximum (sites a c) q normal 0 (X x) :=
    fun x => RidgeStableChart.transfer A x.property
  have inside : ∀ x : J, U x ∈ 𝓝 (X x) := fun x =>
    (preserves_sign A x.val).1.and (preserves_sign A x.val).2
  have good := retain unit (fun j => flat (a j) (c j)) dist kept inside
  obtain ⟨r,hr,vert,persist⟩ := sample inj (RidgeStableChart.left A)
    (RidgeStableChart.right A) h.left h.right h.pos good
  have sign_eq (j : Fin n) : 0 < r.q j ↔ 0 < q j := (sign (standard hr) j).trans (sign h j).symm
  refine ⟨r,hr,Set.ext sign_eq,?_,?_⟩
  · ext j
    change (0 < r.q j ∧ r.p j ∈ side r.p i up) ↔ 0 < q j ∧ p j ∈ side p i e
    rw [sign_eq j, above hr, vert j, RidgeStableChart.above]
  obtain ⟨Y,f,hy⟩ := persist (standard hr).level
  refine ⟨Y,f,fun x => ⟨(hy x).2,?_⟩⟩
  unfold side
  rw [fst hr]
  exact (hy x).1

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableTransfer
