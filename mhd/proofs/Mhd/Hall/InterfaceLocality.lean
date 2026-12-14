import Mhd.Hall.HallMidpointDirectional

/-!
# Native Hall guide stencil at an interface

The gathered current and its adjoint each see a periodic cube of radius one.
The composition reads coefficients within radius one and fields within radius two.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple)
open HallAdjoint.Periodic (Field)
open NativeHallGuide

variable {Site : Type*}

/-- A signed unit shift, allowing no motion along this axis. -/
inductive AxisStep (s : Equiv.Perm Site) : Site → Site → Prop where
  | stay (p : Site) : AxisStep s p p
  | forward (p : Site) : AxisStep s p (s p)
  | backward (p : Site) : AxisStep s p (s.symm p)

/-- Periodic cube of radius one, including its center. -/
def GuideNeighbor (grid : Grid Site) (q p : Site) : Prop :=
  ∃ r t, AxisStep grid.wraps.x t p ∧ AxisStep grid.wraps.y r t ∧ AxisStep grid.wraps.z q r

theorem GuideNeighbor.refl (grid : Grid Site) (q : Site) : GuideNeighbor grid q q :=
  ⟨q, q, .stay _, .stay _, .stay _⟩

private theorem swap {s t : Equiv.Perm Site} (h : Commute s t) (q : Site) :
    t (s q) = s (t q) :=
  DFunLike.congr_fun h.eq.symm q

private theorem swapBF {s t : Equiv.Perm Site} (h : Commute s t) (q : Site) :
    t.symm (s q) = s (t.symm q) := swap h.inv_right q

private theorem swapBB {s t : Equiv.Perm Site} (h : Commute s t) (q : Site) :
    t.symm (s.symm q) = s.symm (t.symm q) := swap h.inv_inv q

private theorem guideNeighbor_of_steps {m : Grid Site} {q p r t : Site}
    (hx : AxisStep m.wraps.x t p) (hy : AxisStep m.wraps.y r t) (hz : AxisStep m.wraps.z q r) :
    GuideNeighbor m q p := ⟨r, t, hx, hy, hz⟩

theorem gatherEdges_current_congr (m : Grid Site) (q : Site) {u v : Density Site}
    (huv : ∀ p, GuideNeighbor m q p → u p = v p) :
    gatherEdges m (current m u) q = gatherEdges m (current m v) q := by
  simp [gatherEdges, current, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z,
    swap m.wraps.xy, swap m.wraps.yz,
    swapBF m.wraps.xy, swapBF m.wraps.xz, swapBF m.wraps.yz]
  simp (disch := (apply guideNeighbor_of_steps
                  all_goals first | exact .forward _ | exact .backward _ | exact .stay _))
    only [huv, and_self]

theorem curl_scatter_congr (m : Grid Site) (q : Site) {u v : Density Site}
    (huv : ∀ p, GuideNeighbor m q p → u p = v p) :
    curl m (scatter m u) q = curl m (scatter m v) q := by
  simp [curl, scatter, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z,
    swapBB m.wraps.xz,
    swapBF m.wraps.xy, swapBF m.wraps.xz, swapBF m.wraps.yz]
  simp (disch := (apply guideNeighbor_of_steps
                  all_goals first | exact .forward _ | exact .backward _ | exact .stay _))
    only [huv, and_self]

theorem guideLinearRate_congr (grid : Grid Site) (guide : Triple) (q : Site)
    {k l : Site → ℝ} {u v : Density Site}
    (hkl : ∀ p, GuideNeighbor grid q p → k p = l p)
    (huv : ∀ r, GuideNeighbor grid q r → ∀ p, GuideNeighbor grid r p → u p = v p) :
    guideLinearRate grid k guide u q = guideLinearRate grid l guide v q := by
  change -curl grid (bilinearElectric grid k u (constant guide)) q =
    -curl grid (bilinearElectric grid l v (constant guide)) q
  apply congrArg Neg.neg
  unfold bilinearElectric
  apply curl_scatter_congr
  intro r hr
  rw [hkl r hr, gatherEdges_current_congr grid r (huv r hr)]

theorem guidePreconditioner_congr (grid : Grid Site) (guide : Triple) (h : ℝ) (q : Site)
    {k l : Site → ℝ} {u v : Density Site}
    (hkl : ∀ p, GuideNeighbor grid q p → k p = l p)
    (huv : ∀ r, GuideNeighbor grid q r → ∀ p, GuideNeighbor grid r p → u p = v p) :
    guidePreconditioner grid k guide h u q = guidePreconditioner grid l guide h v q := by
  simp only [guidePreconditioner, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, huv q (.refl _ _) q (.refl _ _),
    guideLinearRate_congr grid guide q hkl huv]

private theorem AxisStep.label_eq {s : Equiv.Perm Site} {q p : Site} (h : AxisStep s q p)
    {ι : Type*} {label : Site → ι} (hq : label (s q) = label q) (hp : label (s p) = label p) :
    label p = label q := by
  cases h with
  | stay => rfl
  | forward => exact hq
  | backward => simpa using hp.symm

section Layers

variable (grid : Grid Site) (layer : Site → ℕ)
    (hx : ∀ p, layer (grid.wraps.x p) ≤ layer p + 2 ∧ layer p ≤ layer (grid.wraps.x p) + 2)
    (hy : ∀ p, layer (grid.wraps.y p) = layer p)
    (hz : ∀ p, layer (grid.wraps.z p) = layer p)

include hx hy hz in
theorem GuideNeighbor.layer_le {q p : Site} (h : GuideNeighbor grid q p) :
    layer p ≤ layer q + 2 ∧ layer q ≤ layer p + 2 := by
  obtain ⟨r, t, hxt, hyr, hzq⟩ := h
  rw [← hzq.label_eq (hz q) (hz r), ← hyr.label_eq (hy r) (hy t)]
  cases hxt with
  | stay => omega
  | forward => exact hx t
  | backward => simpa using (hx (grid.wraps.x.symm t)).symm

include hx hy hz in
private theorem two_steps {q : Site} {u v : Density Site}
    (huv : ∀ p, layer p ≤ layer q + 4 → layer q ≤ layer p + 4 → u p = v p)
    (r : Site) (hr : GuideNeighbor grid q r) (p : Site) (hp : GuideNeighbor grid r p) :
    u p = v p := by
  have h₁ := GuideNeighbor.layer_le grid layer hx hy hz hr
  have h₂ := GuideNeighbor.layer_le grid layer hx hy hz hp
  exact huv p (by omega) (by omega)

end Layers

theorem guideLinearRate_local (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (layer : Site → ℕ)
    (hx : ∀ p, layer (grid.wraps.x p) ≤ layer p + 2 ∧ layer p ≤ layer (grid.wraps.x p) + 2)
    (hy : ∀ p, layer (grid.wraps.y p) = layer p)
    (hz : ∀ p, layer (grid.wraps.z p) = layer p)
    (q : Site) {u v : Density Site}
    (huv : ∀ p, layer p ≤ layer q + 4 → layer q ≤ layer p + 4 → u p = v p) :
    guideLinearRate grid k guide u q = guideLinearRate grid k guide v q :=
  guideLinearRate_congr grid guide q (fun _ _ ↦ rfl) (two_steps grid layer hx hy hz huv)

/-- Folded layer numbering with jumps of at most two gives block half-bandwidth four. -/
theorem guidePreconditioner_local (grid : Grid Site) (k : Site → ℝ) (guide : Triple) (h : ℝ)
    (layer : Site → ℕ)
    (hx : ∀ p, layer (grid.wraps.x p) ≤ layer p + 2 ∧ layer p ≤ layer (grid.wraps.x p) + 2)
    (hy : ∀ p, layer (grid.wraps.y p) = layer p)
    (hz : ∀ p, layer (grid.wraps.z p) = layer p)
    (q : Site) {u v : Density Site}
    (huv : ∀ p, layer p ≤ layer q + 4 → layer q ≤ layer p + 4 → u p = v p) :
    guidePreconditioner grid k guide h u q = guidePreconditioner grid k guide h v q :=
  guidePreconditioner_congr grid guide h q (fun _ _ ↦ rfl) (two_steps grid layer hx hy hz huv)

/-- Keep the three components at each site of one material. -/
noncomputable def materialMask {ι : Type*} [DecidableEq ι] (label : Site → ι) (i : ι) :
    Density Site →ₗ[ℝ] Density Site where
  toFun x p := if label p = i then x p else 0
  map_add' x y := by funext p; by_cases h : label p = i <;> simp [h]
  map_smul' a x := by funext p; by_cases h : label p = i <;> simp [h]

/-- Off the two-cell interface, masking a homogeneous row agrees with applying the
variable-coefficient operator to the masked field. -/
theorem guidePreconditioner_materialMask (grid : Grid Site) (guide : Triple) (h : ℝ)
    {ι : Type*} [DecidableEq ι] (label : Site → ι) (value : ι → ℝ) (i : ι)
    (x : Density Site) (q : Site)
    (hoff : ∀ r, GuideNeighbor grid q r → ∀ p, GuideNeighbor grid r p → label p = label q) :
    guidePreconditioner grid (value ∘ label) guide h (materialMask label i x) q =
      materialMask label i (guidePreconditioner grid (fun _ ↦ value i) guide h x) q := by
  change _ = if label q = i then guidePreconditioner grid (fun _ ↦ value i) guide h x q else 0
  split_ifs with hi
  · apply guidePreconditioner_congr
    · exact fun p hp ↦ congrArg value ((hoff p hp p (.refl _ _)).trans hi)
    · exact fun r hr p hp ↦ if_pos ((hoff r hr p hp).trans hi)
  · have hz := guidePreconditioner_congr grid guide h q
      (k := value ∘ label) (l := value ∘ label) (u := materialMask label i x) (v := 0)
      (fun _ _ ↦ rfl) (fun r hr p hp ↦ if_neg (by rw [hoff r hr p hp]; exact hi))
    rw [hz, map_zero]
    rfl

section Interface

open scoped Classical

private theorem AxisStep.exchange {s t : Equiv.Perm Site} (h : Commute s t) {a b c : Site}
    (hs : AxisStep s a b) (ht : AxisStep t b c) :
    ∃ d, AxisStep t a d ∧ AxisStep s d c := by
  cases hs with
  | stay => exact ⟨_, ht, .stay _⟩
  | forward =>
    cases ht with
    | stay => exact ⟨_, .stay _, .forward _⟩
    | forward => rw [swap h]; exact ⟨_, .forward _, .forward _⟩
    | backward => rw [swapBF h]; exact ⟨_, .backward _, .forward _⟩
  | backward =>
    cases ht with
    | stay => exact ⟨_, .stay _, .backward _⟩
    | forward => rw [← swapBF h.symm]; exact ⟨_, .forward _, .backward _⟩
    | backward => rw [swapBB h]; exact ⟨_, .backward _, .backward _⟩

private noncomputable def axisWindow (s : Equiv.Perm Site) (p : Site) : Finset Site :=
  {p, s p, s (s p), s.symm p, s.symm (s.symm p)}

private theorem axisWindow_mem {s : Equiv.Perm Site} {q r p : Site}
    (a : AxisStep s q r) (b : AxisStep s r p) : q ∈ axisWindow s p := by
  cases a <;> cases b <;> simp [axisWindow]

private noncomputable def expandAxis (s : Equiv.Perm Site) (t : Finset Site) : Finset Site :=
  t.biUnion (axisWindow s)

private theorem expandAxis_card (s : Equiv.Perm Site) (t : Finset Site) :
    (expandAxis s t).card ≤ 5 * t.card := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ t, 5 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_five
    _ = 5 * t.card := by simp [Nat.mul_comm]

private theorem mem_expansion {grid : Grid Site} {q r p : Site} {t : Finset Site}
    (a : GuideNeighbor grid q r) (b : GuideNeighbor grid r p) (hp : p ∈ t) :
    q ∈ expandAxis grid.wraps.z (expandAxis grid.wraps.y (expandAxis grid.wraps.x t)) := by
  obtain ⟨_, _, x₁, y₁, z₁⟩ := a
  obtain ⟨_, _, x₂, y₂, z₂⟩ := b
  obtain ⟨_, z₃, x₃⟩ := AxisStep.exchange grid.wraps.xz x₁ z₂
  obtain ⟨_, z₄, y₃⟩ := AxisStep.exchange grid.wraps.yz y₁ z₃
  obtain ⟨_, y₄, x₄⟩ := AxisStep.exchange grid.wraps.xy x₃ y₂
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_biUnion.mpr ⟨_,
    Finset.mem_biUnion.mpr ⟨p, hp, axisWindow_mem x₄ x₂⟩,
    axisWindow_mem y₃ y₄⟩, axisWindow_mem z₁ z₄⟩

variable {ι : Type*} [Fintype Site]

/-- Sites with a different material label within two periodic cubes. -/
noncomputable def interfaceSites (grid : Grid Site) (label : Site → ι) : Finset Site :=
  Finset.univ.filter fun q ↦
    ¬ ∀ r, GuideNeighbor grid q r → ∀ p, GuideNeighbor grid r p → label p = label q

theorem notMem_interfaceSites {grid : Grid Site} {label : Site → ι} {q : Site} :
    q ∉ interfaceSites grid label ↔
      ∀ r, GuideNeighbor grid q r → ∀ p, GuideNeighbor grid r p → label p = label q := by
  simp [interfaceSites]

/-- Lower anchors of unlike forward faces. Count a shared anchor only once. -/
noncomputable def interfaceAnchors (grid : Grid Site) (label : Site → ι) : Finset Site :=
  Finset.univ.filter fun q ↦ label (grid.wraps.x q) ≠ label q ∨
    label (grid.wraps.y q) ≠ label q ∨ label (grid.wraps.z q) ≠ label q

private theorem GuideNeighbor.label_eq {grid : Grid Site} {label : Site → ι} {q p : Site}
    (h : GuideNeighbor grid q p)
    (hoff : ∀ r, GuideNeighbor grid q r → r ∉ interfaceAnchors grid label) :
    label p = label q := by
  simp [interfaceAnchors] at hoff
  have h₃ := hoff p h
  obtain ⟨r, t, hx, hy, hz⟩ := h
  have h₂ := hoff t ⟨r, t, .stay _, hy, hz⟩
  have h₁ := hoff r ⟨r, r, .stay _, .stay _, hz⟩
  have h₀ := hoff q (.refl _ _)
  rw [hx.label_eq h₂.1 h₃.1, hy.label_eq h₁.2.1 h₂.2.1, hz.label_eq h₀.2.2 h₁.2.2]

/-- Each anchor can contribute at most a five-by-five-by-five periodic box. -/
theorem interfaceSites_card_le (grid : Grid Site) (label : Site → ι) :
    (interfaceSites grid label).card ≤ 125 * (interfaceAnchors grid label).card := by
  let x := expandAxis grid.wraps.x (interfaceAnchors grid label)
  let y := expandAxis grid.wraps.y x
  have hsub : interfaceSites grid label ⊆ expandAxis grid.wraps.z y := by
    intro q hq
    by_contra h
    have hoff (r) (hr : GuideNeighbor grid q r) (p) (hp : GuideNeighbor grid r p) :
        p ∉ interfaceAnchors grid label := fun hm ↦ h (mem_expansion hr hp hm)
    apply notMem_interfaceSites.mpr _ hq
    intro r hr p hp
    exact (hp.label_eq (hoff r hr)).trans (hr.label_eq (hoff q (.refl _ _)))
  have hx : x.card ≤ 5 * (interfaceAnchors grid label).card := expandAxis_card _ _
  have hy : y.card ≤ 5 * x.card := expandAxis_card _ _
  have hz := (Finset.card_le_card hsub).trans (expandAxis_card grid.wraps.z y)
  omega

end Interface

/-- info: 'Mhd.HallMidpoint.guideLinearRate_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guideLinearRate_local

/-- info: 'Mhd.HallMidpoint.guidePreconditioner_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guidePreconditioner_local

/-- info: 'Mhd.HallMidpoint.guidePreconditioner_materialMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guidePreconditioner_materialMask

/-- info: 'Mhd.HallMidpoint.interfaceSites_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interfaceSites_card_le

end Mhd.HallMidpoint
