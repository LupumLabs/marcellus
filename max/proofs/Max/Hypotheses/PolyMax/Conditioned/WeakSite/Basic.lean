import Max.Hypotheses.PolyMax.Conditioned.Barrier.Taylor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The event of a weak root with a specified dominant site

Weakness is a strict inequality in some direction. On this open
off-site locus the remaining conditions are closed, so projection
onto the site parameters preserves sigma compactness.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics MeasureTheory Filter Topology

set_option autoImplicit false

variable {n : ℕ}

def WeakAt (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ)
    (x : Space) : Prop :=
  ‖x‖ ≤ R ∧ Equilibrium p q x ∧ ¬ SlopeResolved p q L x ∧
    ∀ j, |q j| / dist x (p j)^3 ≤ |q i| / dist x (p i)^3

def WeakSite (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ) : Prop :=
  ∃ x, WeakAt p q i L R x

theorem weak_iff {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (root : Equilibrium p q x) (L : ℕ) :
    ¬ SlopeResolved p q L x ↔
      ∃ v, (2:ℝ)^L * ‖jacobian p q x v‖ < slope p q x * ‖v‖ := by
  rw [show SlopeResolved p q L x ↔ ∀ v, slope p q x * ‖v‖ ≤
    (2:ℝ)^L * ‖fderiv ℝ (field p q) x v‖ from ⟨SlopeResolved.gain, fun h => ⟨root,h⟩⟩,
    fderiv_field root.1, not_forall]
  simp only [not_le]

private def domain (q : Fin n → ℝ) (L : ℕ) : Set ((Fin n → Space) × Space) :=
  {z | (∀ j, z.2 ≠ z.1 j) ∧
    ∃ v, (2:ℝ)^L * ‖jacobian z.1 q z.2 v‖ < slope z.1 q z.2 * ‖v‖}

private theorem open_domain (q : Fin n → ℝ) (L : ℕ) : IsOpen (domain q L) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨away,v,lt⟩
  have wd (j) : dist z.2 (z.1 j) ≠ 0 := dist_ne_zero.mpr (away j)
  have left : ContinuousAt (fun y : (Fin n → Space) × Space =>
      (2:ℝ)^L * ‖jacobian y.1 q y.2 v‖) z := by
    simp only [jacobian_apply]
    fun_prop (disch := exact pow_ne_zero _ (wd _))
  have right : ContinuousAt (fun y : (Fin n → Space) × Space =>
      slope y.1 q y.2 * ‖v‖) z := by
    unfold slope
    fun_prop (disch := exact pow_ne_zero _ (wd _))
  have off : ∀ᶠ y in 𝓝 z, ∀ j, y.2 ≠ y.1 j := eventually_all.mpr fun j =>
    (isOpen_ne_fun continuous_snd ((continuous_apply j).comp continuous_fst)).mem_nhds (away j)
  filter_upwards [off, left.eventually_lt right lt] with y hy ly using ⟨hy,v,ly⟩

theorem sigmaCompact_weakAt (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ) :
    IsSigmaCompact {z : (Fin n → Space) × Space | WeakAt z.1 q i L R z.2} := by
  let U := domain q L
  let s : Set U := {z | ‖z.val.2‖ ≤ R ∧ field z.val.1 q z.val.2 = 0 ∧
    ∀ j, |q j| / dist z.val.2 (z.val.1 j)^3 ≤ |q i| / dist z.val.2 (z.val.1 i)^3}
  have nz (z : U) (j) : dist z.val.2 (z.val.1 j) ≠ 0 :=
    dist_ne_zero.mpr (z.property.1 j)
  have cont (j) : Continuous (fun z : U => |q j| / dist z.val.2 (z.val.1 j)^3) := by
    fun_prop (disch := intro z; exact pow_ne_zero _ (nz z _))
  have eq : Continuous (fun z : U => field z.val.1 q z.val.2) := by
    unfold field weight
    fun_prop (disch := intro z; exact pow_ne_zero _ (nz z _))
  have closed : IsClosed s := by
    refine (isClosed_le (f := fun z : U => ‖z.val.2‖) (g := fun _ => R)
      (by fun_prop) continuous_const).inter
      ((isClosed_eq eq (continuous_const (y := (0 : Space)))).inter ?_)
    change IsClosed {z : U | ∀ j, |q j| / dist z.val.2 (z.val.1 j)^3 ≤
      |q i| / dist z.val.2 (z.val.1 i)^3}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (cont j) (cont i)
  haveI : LocallyCompactSpace U := (open_domain q L).locallyCompactSpace
  have comp : IsSigmaCompact s :=
    isSigmaCompact_univ.of_isClosed_subset closed (Set.subset_univ _)
  have ident : {z : (Fin n → Space) × Space | WeakAt z.1 q i L R z.2} = Subtype.val '' s := by
    ext z
    constructor
    · rintro ⟨rad,root,weak,dom⟩
      exact ⟨⟨z,root.1,(weak_iff root L).mp weak⟩,⟨rad,root.2,dom⟩,rfl⟩
    · rintro ⟨⟨z,off,weak⟩,⟨rad,eq,dom⟩,rfl⟩
      exact ⟨rad,⟨off,eq⟩,(weak_iff ⟨off,eq⟩ L).mpr weak,dom⟩
  rw [ident]
  exact comp.image continuous_subtype_val

private theorem measurable_compact_union {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {s : Set E} (h : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K,compact,rfl⟩ := h
  exact MeasurableSet.iUnion fun j => (compact j).measurableSet

theorem measurableSet_weakAt (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ) :
    MeasurableSet {z : (Fin n → Space) × Space | WeakAt z.1 q i L R z.2} :=
  measurable_compact_union (sigmaCompact_weakAt q i L R)

theorem measurableSet_weakSite (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ) :
    MeasurableSet {p | WeakSite p q i L R} := by
  have h := (sigmaCompact_weakAt q i L R).image continuous_fst
  convert measurable_compact_union h using 1
  ext p
  exact ⟨fun ⟨x,hx⟩ => ⟨(p,x),hx,rfl⟩, fun ⟨⟨_,x⟩,hx,rfl⟩ => ⟨x,hx⟩⟩

end Max.Hypotheses.PolyMax.Conditioned
