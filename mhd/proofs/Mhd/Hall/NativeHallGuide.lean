import Mhd.Hall.HallAdjoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Native periodic Hall helicity with a guide

The fields use physical component densities at lower-vertex anchors. Multiplying an
edge component by its edge length or a face component by its face area converts to
the integral storage of the native CT complex. In density coordinates the edge,
face, and cell-vector metrics all use the cell volume. The wedge is the cell sum
of the product of the transverse edge gather and normal face gather.
-/

namespace Mhd.NativeHallGuide

noncomputable section

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Wraps Field)
open scoped BigOperators

variable {Site : Type*}

abbrev Density (Site : Type*) := Mhd.HallAdjoint.Periodic.Field Site

abbrev Scalar (Site : Type*) := Site → ℝ
abbrev Stencil (Site : Type*) := Module.End ℝ (Scalar Site)

/-- The wraps commute at every anchor, including periodically identified neighbors. -/
structure Grid (Site : Type*) where
  wraps : Wraps Site
  spacing : Triple
  spacing_pos : 0 < spacing.1 ∧ 0 < spacing.2.1 ∧ 0 < spacing.2.2

def Grid.volume (m : Grid Site) : ℝ := m.spacing.1 * m.spacing.2.1 * m.spacing.2.2

theorem Grid.volume_pos (m : Grid Site) : 0 < m.volume :=
  mul_pos (mul_pos m.spacing_pos.1 m.spacing_pos.2.1) m.spacing_pos.2.2

private def shift (s : Equiv.Perm Site) : Stencil Site where
  toFun f := f ∘ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def forwardDifference (s : Equiv.Perm Site) (spacing : ℝ) : Module.End ℝ (Site → ℝ) :=
  spacing⁻¹ • (shift s - 1)

def backwardDifference (s : Equiv.Perm Site) (spacing : ℝ) : Module.End ℝ (Site → ℝ) :=
  -forwardDifference s.symm spacing

def forwardAverage (s : Equiv.Perm Site) : Module.End ℝ (Site → ℝ) :=
  (1 / 2 : ℝ) • (1 + shift s)

@[simp] theorem forwardDifference_apply (s : Equiv.Perm Site) (spacing : ℝ)
    (f : Site → ℝ) (q : Site) :
    forwardDifference s spacing f q = spacing⁻¹ * (f (s q) - f q) := rfl

@[simp] theorem backwardDifference_apply (s : Equiv.Perm Site) (spacing : ℝ)
    (f : Site → ℝ) (q : Site) :
    backwardDifference s spacing f q = spacing⁻¹ * (f q - f (s.symm q)) := by
  change -(spacing⁻¹ * (f (s.symm q) - f q)) = _
  ring

@[simp] theorem forwardAverage_apply (s : Equiv.Perm Site) (f : Site → ℝ) (q : Site) :
    forwardAverage s f q = (f q + f (s q)) / 2 := by
  change (1 / 2 : ℝ) * (f q + f (s q)) = _
  ring

private def x : Density Site →ₗ[ℝ] Scalar Site where
  toFun := Field.x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def y : Density Site →ₗ[ℝ] Scalar Site where
  toFun := Field.y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def z : Density Site →ₗ[ℝ] Scalar Site where
  toFun := Field.z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem x_apply (a : Density Site) : x a = a.x := rfl
@[simp] private theorem y_apply (a : Density Site) : y a = a.y := rfl
@[simp] private theorem z_apply (a : Density Site) : z a = a.z := rfl

private def fieldMap (a b c : Density Site →ₗ[ℝ] Scalar Site) : Density Site →ₗ[ℝ] Density Site where
  toFun u := Field.ofComponents (a u) (b u) (c u)
  map_add' _ _ := by simp only [map_add]; rfl
  map_smul' _ _ := by simp only [map_smul]; rfl

@[simp] private theorem fieldMap_apply (a b c : Density Site →ₗ[ℝ] Scalar Site) (u : Density Site) :
    fieldMap a b c u = Field.ofComponents (a u) (b u) (c u) := rfl

/-- Edge-to-face incidence after division by entity lengths and areas. -/
def curl (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  let dx := forwardDifference m.wraps.x m.spacing.1
  let dy := forwardDifference m.wraps.y m.spacing.2.1
  let dz := forwardDifference m.wraps.z m.spacing.2.2
  fieldMap (dy.comp z - dz.comp y) (dz.comp x - dx.comp z) (dx.comp y - dy.comp x)

/-- Face-to-cell divergence density. -/
def divergence (m : Grid Site) (b : Density Site) : Site → ℝ :=
  forwardDifference m.wraps.x m.spacing.1 b.x +
    forwardDifference m.wraps.y m.spacing.2.1 b.y +
    forwardDifference m.wraps.z m.spacing.2.2 b.z

/-- The volume-metric adjoint current at the edges. -/
def current (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  let dx := backwardDifference m.wraps.x m.spacing.1
  let dy := backwardDifference m.wraps.y m.spacing.2.1
  let dz := backwardDifference m.wraps.z m.spacing.2.2
  fieldMap (dy.comp z - dz.comp y) (dz.comp x - dx.comp z) (dx.comp y - dy.comp x)

/-- Mean of the two normal face densities in each component. -/
def gatherFaces (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  fieldMap ((forwardAverage m.wraps.x).comp x) ((forwardAverage m.wraps.y).comp y)
    ((forwardAverage m.wraps.z).comp z)

/-- Mean of the four transverse edge densities in each component. -/
def gatherEdges (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  let ax := forwardAverage m.wraps.x
  let ay := forwardAverage m.wraps.y
  let az := forwardAverage m.wraps.z
  fieldMap ((ay * az).comp x) ((az * ax).comp y) ((ax * ay).comp z)

/-- The backward, volume-metric adjoint of the edge gather. -/
def scatter (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  let ax := forwardAverage m.wraps.x.symm
  let ay := forwardAverage m.wraps.y.symm
  let az := forwardAverage m.wraps.z.symm
  fieldMap ((az * ay).comp x) ((ax * az).comp y) ((ay * ax).comp z)

/-- The native face-to-edge pairing map (P = G^† F). -/
def pairing (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  (scatter m).comp (gatherFaces m)

/-- The actual scalar samples of the Hall coefficient are shared by all three components. -/
def electricField (m : Grid Site) (k : Site → ℝ) (b : Density Site) : Density Site :=
  scatter m fun q ↦ hallCross (k q) (gatherEdges m (current m b) q)
    (gatherEdges m (pairing m b) q)

def constant (v : Triple) : Density Site := fun _ ↦ v

theorem curl_constant (m : Grid Site) (v : Triple) : curl m (constant v) = 0 := by
  funext q
  simp [curl, constant, Field.ofComponents, Field.x, Field.y, Field.z]

theorem current_constant (m : Grid Site) (v : Triple) : current m (constant v) = 0 := by
  funext q
  simp [current, constant, Field.ofComponents, Field.x, Field.y, Field.z]

@[simp] private theorem average_constant (s : Equiv.Perm Site) (c : ℝ) :
    forwardAverage s (fun _ ↦ c) = fun _ ↦ c := by
  funext q
  rw [forwardAverage_apply]
  ring

theorem gatherFaces_constant (m : Grid Site) (v : Triple) :
    gatherFaces m (constant v) = constant v := by
  funext q
  simp [gatherFaces, constant, Field.ofComponents, Field.x, Field.y, Field.z]

theorem gatherEdges_constant (m : Grid Site) (v : Triple) :
    gatherEdges m (constant v) = constant v := by
  funext q
  simp [gatherEdges, constant, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]

private theorem shift_commute {s t : Equiv.Perm Site} (h : Commute s t) :
    Commute (shift s) (shift t) := by
  show shift s * shift t = shift t * shift s
  apply LinearMap.ext
  intro f
  funext q
  exact congrArg f (DFunLike.congr_fun h.eq q).symm

theorem average_commute {s t : Equiv.Perm Site} (h : Commute s t) :
    Commute (forwardAverage s) (forwardAverage t) := by
  unfold forwardAverage
  exact ((Commute.one_left (1 + shift t)).add_left
    ((Commute.one_right (shift s)).add_right (shift_commute h))).smul_left _ |>.smul_right _

theorem average_difference_commute {s t : Equiv.Perm Site}
    (h : Commute s t) (spacing : ℝ) :
    Commute (forwardAverage s) (forwardDifference t spacing) := by
  unfold forwardAverage forwardDifference
  exact ((Commute.one_left (shift t - 1)).add_left
    ((shift_commute h).sub_right (Commute.one_right (shift s)))).smul_left _ |>.smul_right _

theorem difference_commute {s t : Equiv.Perm Site}
    (h : Commute s t) (d e : ℝ) :
    Commute (forwardDifference s d) (forwardDifference t e) := by
  unfold forwardDifference
  exact (((shift_commute h).sub_right (Commute.one_right (shift s))).sub_left
    (Commute.one_left (shift t - 1))).smul_left _ |>.smul_right _

theorem divergence_curl (m : Grid Site) (a : Density Site) : divergence m (curl m a) = 0 := by
  have xy := DFunLike.congr_fun (difference_commute m.wraps.xy m.spacing.1 m.spacing.2.1).eq
  have xz := DFunLike.congr_fun (difference_commute m.wraps.xz m.spacing.1 m.spacing.2.2).eq
  have yz := DFunLike.congr_fun (difference_commute m.wraps.yz m.spacing.2.1 m.spacing.2.2).eq
  simp only [Module.End.mul_apply] at xy xz yz
  simp only [divergence, curl, fieldMap_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    map_sub, xy, xz, yz]
  abel

section Sum

variable [Fintype Site]

def scalarPair (f g : Scalar Site) : ℝ := ∑ q, f q * g q

theorem scalarPair_comm (f g : Scalar Site) : scalarPair f g = scalarPair g f := by
  simp only [scalarPair, mul_comm]

theorem scalarPair_add_left (f g a : Scalar Site) :
    scalarPair (f + g) a = scalarPair f a + scalarPair g a := by
  simp only [scalarPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem scalarPair_add_right (a f g : Scalar Site) :
    scalarPair a (f + g) = scalarPair a f + scalarPair a g := by
  rw [scalarPair_comm, scalarPair_add_left, scalarPair_comm f a, scalarPair_comm g a]

theorem scalarPair_sub_left (f g a : Scalar Site) :
    scalarPair (f - g) a = scalarPair f a - scalarPair g a := by
  simp only [scalarPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem scalarPair_sub_right (a f g : Scalar Site) :
    scalarPair a (f - g) = scalarPair a f - scalarPair a g := by
  rw [scalarPair_comm, scalarPair_sub_left, scalarPair_comm f a, scalarPair_comm g a]

private theorem scalarPair_smul_left (c : ℝ) (f g : Scalar Site) :
    scalarPair (c • f) g = c * scalarPair f g := by
  simp only [scalarPair, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem scalarPair_smul_right (c : ℝ) (f g : Scalar Site) :
    scalarPair f (c • g) = c * scalarPair f g := by
  rw [scalarPair_comm, scalarPair_smul_left, scalarPair_comm g f]

theorem scalarPair_neg_left (f g : Scalar Site) :
    scalarPair (-f) g = -scalarPair f g := by
  simp only [scalarPair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem scalarPair_neg_right (f g : Scalar Site) :
    scalarPair f (-g) = -scalarPair f g := by
  rw [scalarPair_comm f, scalarPair_neg_left, scalarPair_comm g]

def Adjoints (a b : Stencil Site) : Prop :=
  ∀ f g, scalarPair f (a g) = scalarPair (b f) g

private theorem adjoints_left {a b : Stencil Site} (h : Adjoints a b) (f g : Scalar Site) :
    scalarPair (a f) g = scalarPair f (b g) := by
  rw [scalarPair_comm (a f), h, scalarPair_comm (b g)]

private theorem shift_adjoint (s : Equiv.Perm Site) : Adjoints (shift s) (shift s.symm) := by
  intro f g
  simpa only [scalarPair, shift, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    Equiv.symm_apply_apply] using Equiv.sum_comp s (fun q ↦ f (s.symm q) * g q)

private theorem average_adjoint (s : Equiv.Perm Site) (f g : Scalar Site) :
    scalarPair f (forwardAverage s g) = scalarPair (forwardAverage s.symm f) g := by
  simp only [forwardAverage, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    scalarPair_smul_left, scalarPair_smul_right, scalarPair_add_right, scalarPair_add_left, shift_adjoint s f g]

theorem difference_adjoint (s : Equiv.Perm Site) (spacing : ℝ) (f g : Scalar Site) :
    scalarPair f (forwardDifference s spacing g) =
      scalarPair (forwardDifference s.symm spacing f) g := by
  simp only [forwardDifference, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
    scalarPair_smul_left, scalarPair_smul_right, scalarPair_sub_right, scalarPair_sub_left,
    shift_adjoint s f g]

omit [Fintype Site] in
private theorem centered_reverse (s : Equiv.Perm Site) (spacing : ℝ) :
    forwardDifference s.symm spacing * forwardAverage s =
      -(forwardAverage s.symm * forwardDifference s spacing) := by
  apply LinearMap.ext
  intro f
  funext q
  simp [Module.End.mul_apply]
  ring

theorem centered_skew (s : Equiv.Perm Site) (spacing : ℝ) :
    Adjoints (forwardAverage s.symm * forwardDifference s spacing)
      (-(forwardAverage s.symm * forwardDifference s spacing)) := by
  intro f g
  change scalarPair f (forwardAverage s.symm (forwardDifference s spacing g)) =
    scalarPair (-(forwardAverage s.symm * forwardDifference s spacing) f) g
  rw [average_adjoint s.symm, Equiv.symm_symm, difference_adjoint s]
  exact congrArg (fun op : Stencil Site ↦ scalarPair (op f) g) (centered_reverse s spacing)

/-- The diagonal mass pairing for any one native density lattice. -/
def metricPair (m : Grid Site) (a b : Density Site) : ℝ :=
  m.volume * Mhd.HallAdjoint.Periodic.pair a b

theorem metricPair_components (m : Grid Site) (a b : Density Site) :
    metricPair m a b =
      m.volume * (scalarPair a.x b.x + scalarPair a.y b.y + scalarPair a.z b.z) := by
  simp only [metricPair, Mhd.HallAdjoint.Periodic.pair, dot, scalarPair, Field.x, Field.y,
    Field.z, Finset.sum_add_distrib]

theorem metricPair_comm (m : Grid Site) (a b : Density Site) :
    metricPair m a b = metricPair m b a := by
  simp only [metricPair_components, scalarPair_comm]

theorem metricPair_add_left (m : Grid Site) (a b c : Density Site) :
    metricPair m (a + b) c = metricPair m a c + metricPair m b c := by
  simp only [metricPair_components, ← x_apply, ← y_apply, ← z_apply, map_add, scalarPair_add_left]
  ring

theorem metricPair_smul_left (m : Grid Site) (c : ℝ) (a b : Density Site) :
    metricPair m (c • a) b = c * metricPair m a b := by
  simp only [metricPair_components, ← x_apply, ← y_apply, ← z_apply, map_smul, scalarPair_smul_left]
  ring

theorem metricPair_add_right (m : Grid Site) (a b c : Density Site) :
    metricPair m a (b + c) = metricPair m a b + metricPair m a c := by
  rw [metricPair_comm, metricPair_add_left, metricPair_comm m b a, metricPair_comm m c a]

theorem metricPair_sub_left (m : Grid Site) (a b c : Density Site) :
    metricPair m (a - b) c = metricPair m a c - metricPair m b c := by
  simp only [metricPair_components, ← x_apply, ← y_apply, ← z_apply, map_sub, scalarPair_sub_left]
  ring

theorem metricPair_sub_right (m : Grid Site) (a b c : Density Site) :
    metricPair m a (b - c) = metricPair m a b - metricPair m a c := by
  rw [metricPair_comm, metricPair_sub_left, metricPair_comm m b a, metricPair_comm m c a]

theorem metricPair_smul_right (m : Grid Site) (c : ℝ) (a b : Density Site) :
    metricPair m a (c • b) = c * metricPair m a b := by
  rw [metricPair_comm, metricPair_smul_left, metricPair_comm m b a]

theorem scatter_adjoint (m : Grid Site) (a b : Density Site) :
    metricPair m a (scatter m b) = metricPair m (gatherEdges m a) b := by
  simp only [metricPair_components, scatter, gatherEdges, fieldMap_apply, LinearMap.comp_apply,
    Module.End.mul_apply, x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, average_adjoint, Equiv.symm_symm]

theorem curl_adjoint (m : Grid Site) (b a : Density Site) :
    metricPair m b (curl m a) = metricPair m (current m b) a := by
  simp only [metricPair_components, curl, current, fieldMap_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents,
    Field.z_ofComponents, scalarPair_sub_left, scalarPair_sub_right, difference_adjoint,
    backwardDifference, LinearMap.neg_apply, scalarPair_neg_left]
  ring

/-- The signed edge/face wedge quadrature uses the native geometric averages. -/
def wedge (m : Grid Site) (a b : Density Site) : ℝ :=
  metricPair m (gatherEdges m a) (gatherFaces m b)

theorem wedge_eq_edgePair (m : Grid Site) (a b : Density Site) :
    wedge m a b = metricPair m a (pairing m b) := by
  exact (scatter_adjoint m a (gatherFaces m b)).symm

/-- The three unweighted sums of physical component densities. -/
def componentSums (a : Density Site) : Triple :=
  (∑ q, a.x q, ∑ q, a.y q, ∑ q, a.z q)

private theorem sum_average (s : Equiv.Perm Site) (f : Scalar Site) :
    (∑ q, forwardAverage s f q) = ∑ q, f q := by
  simp only [forwardAverage_apply, ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp s f]
  ring

theorem componentSums_gatherEdges (m : Grid Site) (a : Density Site) :
    componentSums (gatherEdges m a) = componentSums a := by
  simp only [componentSums, gatherEdges, fieldMap_apply, LinearMap.comp_apply, Module.End.mul_apply,
    x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    sum_average]

theorem componentSums_scatter (m : Grid Site) (a : Density Site) :
    componentSums (scatter m a) = componentSums a := by
  simp only [componentSums, scatter, fieldMap_apply, LinearMap.comp_apply, Module.End.mul_apply,
    x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    sum_average]

/-- For a constant guide the wedge gives cell volume times the harmonic density sums. -/
theorem wedge_guide (m : Grid Site) (e : Density Site) (guide : Triple) :
    wedge m e (constant guide) = m.volume * dot (componentSums e) guide := by
  rw [wedge, gatherFaces_constant, metricPair_components]
  change m.volume * (scalarPair (gatherEdges m e).x (fun _ ↦ guide.1) +
    scalarPair (gatherEdges m e).y (fun _ ↦ guide.2.1) +
    scalarPair (gatherEdges m e).z (fun _ ↦ guide.2.2)) = _
  simp only [scalarPair, ← Finset.sum_mul]
  change m.volume * dot (componentSums (gatherEdges m e)) guide = _
  rw [componentSums_gatherEdges]

private theorem wedge_sub_left (m : Grid Site) (a b c : Density Site) :
    wedge m (a - b) c = wedge m a c - wedge m b c := by
  simp only [wedge, map_sub, metricPair_sub_left]

private theorem wedge_add_left (m : Grid Site) (a b c : Density Site) :
    wedge m (a + b) c = wedge m a c + wedge m b c := by
  simp only [wedge, map_add, metricPair_add_left]

private theorem wedge_add_right (m : Grid Site) (a b c : Density Site) :
    wedge m a (b + c) = wedge m a b + wedge m a c := by
  simp only [wedge, map_add, metricPair_add_right]

private theorem wedge_smul_left (m : Grid Site) (c : ℝ) (a b : Density Site) :
    wedge m (c • a) b = c * wedge m a b := by
  simp only [wedge, map_smul, metricPair_smul_left]

private theorem wedge_smul_right (m : Grid Site) (c : ℝ) (a b : Density Site) :
    wedge m a (c • b) = c * wedge m a b := by
  simp only [wedge, map_smul, metricPair_smul_right]

@[simp] private theorem wedge_zero_left (m : Grid Site) (b : Density Site) : wedge m 0 b = 0 := by
  simp [wedge, metricPair, Mhd.HallAdjoint.Periodic.pair, dot]

@[simp] private theorem wedge_zero_right (m : Grid Site) (a : Density Site) : wedge m a 0 = 0 := by
  simp [wedge, metricPair, Mhd.HallAdjoint.Periodic.pair, dot]

private theorem wedgeTerm_swap {s t r : Equiv.Perm Site}
    (hst : Commute s t) (htr : Commute t r) (spacing : ℝ) (a b : Scalar Site) :
    scalarPair ((forwardAverage t * forwardAverage r) a)
        (forwardAverage s (forwardDifference t spacing b)) =
      -scalarPair ((forwardAverage s * forwardAverage t) b)
        (forwardAverage r (forwardDifference t spacing a)) := by
  rw [(average_commute hst).eq]
  simp only [Module.End.mul_apply, adjoints_left (average_adjoint t)]
  rw [show forwardAverage s (forwardDifference t spacing b) =
      forwardDifference t spacing (forwardAverage s b) from
        DFunLike.congr_fun (average_difference_commute hst spacing).eq b]
  rw [show forwardAverage r (forwardDifference t spacing a) =
      forwardDifference t spacing (forwardAverage r a) from
        DFunLike.congr_fun (average_difference_commute htr.symm spacing).eq a]
  have skew := centered_skew t spacing (forwardAverage r a) (forwardAverage s b)
  simpa only [Module.End.mul_apply, LinearMap.neg_apply, scalarPair_neg_left,
    scalarPair_comm _ (forwardAverage s b), scalarPair_neg_right] using skew

/-- The native wedge composed with incidence curl is symmetric on edge potentials. -/
theorem wedge_curl_symmetric (m : Grid Site) (a b : Density Site) :
    wedge m a (curl m b) = wedge m b (curl m a) := by
  simp only [wedge, metricPair_components, gatherEdges, gatherFaces, curl, fieldMap_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, x_apply, y_apply, z_apply, Field.x_ofComponents,
    Field.y_ofComponents, Field.z_ofComponents, map_sub, scalarPair_sub_right]
  rw [wedgeTerm_swap m.wraps.xy m.wraps.yz m.spacing.2.1 a.x b.z,
    wedgeTerm_swap m.wraps.yz m.wraps.xz.symm m.spacing.2.2 a.y b.x,
    wedgeTerm_swap m.wraps.xz.symm m.wraps.xy m.spacing.1 a.z b.y,
    wedgeTerm_swap m.wraps.xy m.wraps.yz m.spacing.2.1 b.x a.z,
    wedgeTerm_swap m.wraps.yz m.wraps.xz.symm m.spacing.2.2 b.y a.x,
    wedgeTerm_swap m.wraps.xz.symm m.wraps.xy m.spacing.1 b.z a.y]
  ring

theorem wedge_closed (m : Grid Site) (z a : Density Site) (hz : curl m z = 0) :
    wedge m z (curl m a) = 0 := by
  rw [wedge_curl_symmetric, hz, wedge_zero_right]

/-- Fluctuation helicity of the exact face field represented by (a). -/
def helicity (m : Grid Site) (a : Density Site) : ℝ := wedge m a (curl m a)

theorem helicity_smul (m : Grid Site) (c : ℝ) (a : Density Site) :
    helicity m (c • a) = c ^ 2 * helicity m a := by
  simp only [helicity, map_smul, wedge_smul_left, wedge_smul_right]
  ring

theorem helicity_gauge_invariant (m : Grid Site) (a₀ a₁ : Density Site)
    (ha : curl m a₀ = curl m a₁) :
    helicity m a₀ = helicity m a₁ := by
  have hz : curl m (a₁ - a₀) = 0 := by rw [map_sub, ha, sub_self]
  have h := wedge_closed m (a₁ - a₀) a₀ hz
  rw [wedge_sub_left] at h
  simp only [helicity, ← ha]
  exact (sub_eq_zero.mp h).symm

theorem electricField_orthogonal (m : Grid Site) (k : Site → ℝ) (b : Density Site) :
    metricPair m (current m b) (electricField m k b) = 0 ∧
      wedge m (electricField m k b) b = 0 := by
  constructor
  · rw [electricField, scatter_adjoint]
    simp [metricPair, Mhd.HallAdjoint.Periodic.pair]
  · rw [wedge_eq_edgePair, metricPair_comm, electricField, scatter_adjoint]
    simp [metricPair, Mhd.HallAdjoint.Periodic.pair]

def midpoint (a₀ a₁ : Density Site) : Density Site := (1 / 2 : ℝ) • (a₀ + a₁)

/-- The total field is the sum of an exact fluctuation and a fixed harmonic guide. -/
def totalField (m : Grid Site) (guide : Triple) (a : Density Site) : Density Site :=
  curl m a + constant guide

def energy (m : Grid Site) (b : Density Site) : ℝ := metricPair m b b / 2

private theorem energy_polarization (m : Grid Site) (b₀ b₁ : Density Site) :
    energy m b₁ - energy m b₀ = metricPair m (midpoint b₀ b₁) (b₁ - b₀) := by
  simp only [energy, midpoint, metricPair_smul_left, metricPair_add_left, metricPair_sub_right]
  rw [metricPair_comm m b₀ b₁]
  ring

private theorem helicity_polarization (m : Grid Site) (a₀ a₁ : Density Site) :
    helicity m a₁ - helicity m a₀ = 2 * wedge m (a₁ - a₀) (curl m (midpoint a₀ a₁)) := by
  simp only [helicity, midpoint, map_smul, map_add, wedge_smul_right, wedge_add_right,
    wedge_sub_left]
  rw [wedge_curl_symmetric m a₁ a₀]
  ring

omit [Fintype Site] in
private theorem midpoint_totalField (m : Grid Site) (guide : Triple) (a₀ a₁ : Density Site) :
    midpoint (totalField m guide a₀) (totalField m guide a₁) =
      curl m (midpoint a₀ a₁) + constant guide := by
  simp only [midpoint, totalField, map_smul, map_add]
  module

/-- The signed residual primitive `r` accounts for Faraday error independently
of the two accepted-EMF contractions. -/
theorem midpoint_helicity_residual (m : Grid Site) (guide : Triple)
    (a₀ a₁ e r : Density Site) (τ : ℝ)
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e + curl m r) :
    helicity m a₁ - helicity m a₀ =
      -2 * τ * wedge m e (midpoint (totalField m guide a₀) (totalField m guide a₁)) +
      2 * τ * wedge m e (constant guide) + 2 * wedge m r (curl m (midpoint a₀ a₁)) := by
  have hcurl : curl m (a₁ - a₀ + τ • e - r) = 0 := by
    simp only [totalField, add_sub_add_right_eq_sub] at hF
    simp only [map_sub, map_add, map_smul, hF, neg_smul]
    abel
  have h := wedge_closed m (a₁ - a₀ + τ • e - r) (midpoint a₀ a₁) hcurl
  simp only [wedge_sub_left, wedge_add_left, wedge_smul_left] at h
  rw [helicity_polarization, midpoint_totalField, wedge_add_right, wedge_sub_left]
  linear_combination 2 * h

/-- The midpoint identity reads the full, accepted EMF even when endpoint
representatives use an independently chosen gauge. -/
theorem midpoint_helicity_balance (m : Grid Site) (guide : Triple)
    (a₀ a₁ e : Density Site) (τ : ℝ)
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e) :
    helicity m a₁ - helicity m a₀ =
      -2 * τ * wedge m e (midpoint (totalField m guide a₀) (totalField m guide a₁)) +
      2 * τ * wedge m e (constant guide) := by
  have h := midpoint_helicity_residual m guide a₀ a₁ e 0 τ (by simpa using hF)
  simpa using h

/-- The anchored readout includes the signed flux-weighted harmonic history. -/
def anchored (m : Grid Site) (a : Density Site) (s : ℝ) : ℝ := helicity m a + 2 * s

theorem anchored_midpoint_balance (m : Grid Site) (guide : Triple)
    (a₀ a₁ e : Density Site) (τ s₀ s₁ : ℝ)
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e)
    (hs : s₁ = s₀ - τ * wedge m e (constant guide)) :
    anchored m a₁ s₁ - anchored m a₀ s₀ =
      -2 * τ * wedge m e (midpoint (totalField m guide a₀) (totalField m guide a₁)) := by
  rw [anchored, anchored, hs]
  linear_combination midpoint_helicity_balance m guide a₀ a₁ e τ hF

theorem anchored_midpoint_conserved (m : Grid Site) (guide : Triple)
    (a₀ a₁ e : Density Site) (τ s₀ s₁ : ℝ)
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e)
    (hs : s₁ = s₀ - τ * wedge m e (constant guide))
    (ht : wedge m e (midpoint (totalField m guide a₀) (totalField m guide a₁)) = 0) :
    anchored m a₁ s₁ = anchored m a₀ s₀ := by
  apply sub_eq_zero.mp
  rw [anchored_midpoint_balance m guide a₀ a₁ e τ s₀ s₁ hF hs, ht, mul_zero]

theorem anchored_origin_invariant (m : Grid Site) (a₀ a₁ : Density Site) (s₀ s₁ c : ℝ) :
    anchored m a₁ (s₁ + c) - anchored m a₀ (s₀ + c) =
      anchored m a₁ s₁ - anchored m a₀ s₀ := by
  unfold anchored
  ring

theorem anchored_remap_jump {NewSite : Type*} [Fintype NewSite]
    (old : Grid Site) (new : Grid NewSite) (a₀ : Density Site) (a₁ : Density NewSite) (s : ℝ) :
    anchored new a₁ s - anchored old a₀ s = helicity new a₁ - helicity old a₀ := by
  unfold anchored
  ring

/-- Conditional on an accepted midpoint Hall stage, energy and the anchored
readout are invariant and the fluctuation difference is the physical guide exchange. -/
theorem accepted_hall_midpoint (m : Grid Site) (k : Site → ℝ) (guide : Triple)
    (a₀ a₁ e : Density Site) (τ s₀ s₁ : ℝ)
    (hE : e = electricField m k (midpoint (totalField m guide a₀) (totalField m guide a₁)))
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e)
    (hs : s₁ = s₀ - τ * wedge m e (constant guide)) :
    energy m (totalField m guide a₁) = energy m (totalField m guide a₀) ∧
    helicity m a₁ - helicity m a₀ = 2 * τ * wedge m e (constant guide) ∧
    anchored m a₁ s₁ = anchored m a₀ s₀ := by
  have horth := electricField_orthogonal m k (midpoint (totalField m guide a₀)
    (totalField m guide a₁))
  rw [← hE] at horth
  refine ⟨sub_eq_zero.mp ?_, ?_,
    anchored_midpoint_conserved m guide a₀ a₁ e τ s₀ s₁ hF hs horth.2⟩
  · rw [energy_polarization, hF, metricPair_smul_right, curl_adjoint, horth.1, mul_zero]
  · rw [midpoint_helicity_balance m guide a₀ a₁ e τ hF, horth.2, mul_zero, zero_add]

/-- With the total contraction fixed, the curl also fixes the guide contraction
on any exact fluctuation plus the same constant guide. -/
theorem guide_pair_of_equal_curl_and_total (m : Grid Site) (guide : Triple) (a e₀ e₁ : Density Site)
    (hc : curl m e₀ = curl m e₁)
    (ht : wedge m e₀ (totalField m guide a) = wedge m e₁ (totalField m guide a)) :
    wedge m e₀ (constant guide) = wedge m e₁ (constant guide) := by
  have hclosed : curl m (e₀ - e₁) = 0 := by rw [map_sub, hc, sub_self]
  have hw := wedge_closed m (e₀ - e₁) a hclosed
  simp only [wedge_sub_left] at hw
  simp only [totalField, wedge_add_right] at ht
  linarith only [ht, hw]

/-- Zero and a vertical constant drive yield identical curls at a guide-only
state, while their guide and total contractions differ. -/
theorem curl_only_guide_collision [Nonempty Site] (m : Grid Site) :
    let h : Triple := (0, 0, 1)
    let e : Density Site := constant h
    let b := totalField m h 0
    curl m e = curl m 0 ∧ wedge m e (constant h) ≠ wedge m 0 (constant h) ∧
      wedge m e b = m.volume * (Fintype.card Site : ℝ) ∧ wedge m 0 b = 0 := by
  intro h e b
  have hb : b = constant h := by simp [b, totalField]
  have hx : wedge m e (constant h) = m.volume * (Fintype.card Site : ℝ) := by
    rw [wedge_guide]
    simp [e, h, constant, dot, componentSums, Field.x, Field.y, Field.z]
  have hc : (Fintype.card Site : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hb, e, curl_constant, map_zero, wedge_zero_left]
  exact ⟨True.intro, hx ▸ mul_ne_zero m.volume_pos.ne' hc, hx, True.intro⟩

section ConstantCoefficient

/-- The self-adjoint three-point average along one axis. -/
def smoothing (s : Equiv.Perm Site) : Stencil Site :=
  forwardAverage s * forwardAverage s.symm

omit [Fintype Site] in
private theorem smoothing_reverse (s : Equiv.Perm Site) :
    forwardAverage s.symm * forwardAverage s = smoothing s :=
  (average_commute (Commute.refl s).inv_left).eq

omit [Fintype Site] in
theorem average_smoothing_commute {s t : Equiv.Perm Site} (h : Commute s t) :
    Commute (forwardAverage s) (smoothing t) :=
  (average_commute h).mul_right (average_commute h.inv_right)

omit [Fintype Site] in
theorem difference_smoothing_commute {s t : Equiv.Perm Site} (h : Commute s t) (d : ℝ) :
    Commute (forwardDifference s d) (smoothing t) :=
  (average_difference_commute h.symm d).symm.mul_right
    (average_difference_commute h.inv_right.symm d).symm

omit [Fintype Site] in
theorem smoothing_commute {s t : Equiv.Perm Site} (h : Commute s t) :
    Commute (smoothing s) (smoothing t) :=
  (average_smoothing_commute h).mul_left (average_smoothing_commute h.inv_left)

theorem smoothing_adjoint (s : Equiv.Perm Site) :
    Adjoints (smoothing s) (smoothing s) := by
  intro f g
  simp only [smoothing, Module.End.mul_apply, average_adjoint, Equiv.symm_symm]

theorem self_adjoint_product {a b : Stencil Site}
    (ha : Adjoints a a) (hb : Adjoints b b) (hab : Commute a b) : Adjoints (a * b) (a * b) := by
  intro f g
  simp only [Module.End.mul_apply]
  rw [ha, hb]
  exact congrArg (fun op : Stencil Site ↦ scalarPair (op f) g) hab.symm.eq

private theorem skew_work_zero {a b : Stencil Site}
    (ha : Adjoints a (-a)) (hb : Adjoints b b) (hab : Commute a b) (f : Scalar Site) :
    scalarPair (a f) (b f) = 0 := by
  have h : scalarPair (a f) (b f) = -scalarPair (a f) (b f) := calc
    _ = scalarPair ((b * a) f) f := hb _ _
    _ = scalarPair ((a * b) f) f := congrArg (fun op : Stencil Site ↦ scalarPair (op f) f) hab.symm.eq
    _ = _ := by
      rw [Module.End.mul_apply, adjoints_left ha, LinearMap.neg_apply, scalarPair_neg_right,
        scalarPair_comm (b f) (a f)]
  linarith only [h]

omit [Fintype Site] in
theorem centered_eq (s : Equiv.Perm Site) (d : ℝ) :
    forwardAverage s * backwardDifference s d =
      forwardAverage s.symm * forwardDifference s d := by
  apply LinearMap.ext
  intro f
  funext q
  simp [Module.End.mul_apply]
  ring

omit [Fintype Site] in
private theorem gather_scatter_component {s t : Equiv.Perm Site} (h : Commute s t) :
    (forwardAverage s * forwardAverage t) *
        (forwardAverage t.symm * forwardAverage s.symm) = smoothing s * smoothing t := by
  calc
    _ = forwardAverage s * (smoothing t * forwardAverage s.symm) := by
      simp only [smoothing, mul_assoc]
    _ = _ := by
      have hc : Commute (forwardAverage s.symm) (smoothing t) := average_smoothing_commute h.inv_left
      rw [hc.symm.eq, ← mul_assoc]
      rfl

private theorem cross_component_pair {s t r : Equiv.Perm Site}
    (hst : Commute s t) (hsr : Commute s r) (f g : Scalar Site) :
    scalarPair ((forwardAverage s * forwardAverage t) f)
        ((smoothing t * smoothing r) (forwardAverage s g)) =
      scalarPair (forwardAverage t f) ((smoothing t * (smoothing s * smoothing r)) g) := by
  change scalarPair (forwardAverage s (forwardAverage t f)) _ = _
  rw [adjoints_left (average_adjoint s)]
  have commute := (average_smoothing_commute hst).mul_right (average_smoothing_commute hsr)
  have smooth : forwardAverage s.symm * ((smoothing t * smoothing r) * forwardAverage s) =
      smoothing t * (smoothing s * smoothing r) := by
    rw [commute.symm.eq, ← mul_assoc, smoothing_reverse, (smoothing_commute hst).left_comm]
  exact congrArg (fun op : Stencil Site ↦ scalarPair (forwardAverage t f) (op g)) smooth

/-- The third component of the cell-vector cross product, summed at constant
coefficient. After reindexing, the diagonal work terms are skew against the
same common smoothing. The mixed terms contract with the forward divergence. -/
private theorem crossed_component_sum {r s t : Equiv.Perm Site}
    (hrs : Commute r s) (hrt : Commute r t) (hst : Commute s t)
    (dr ds dt : ℝ) (br bs bt : Scalar Site)
    (hb : forwardDifference r dr br + forwardDifference s ds bs +
      forwardDifference t dt bt = 0) :
    scalarPair ((forwardAverage s * forwardAverage t)
        (backwardDifference s ds bt - backwardDifference t dt bs))
      ((smoothing t * smoothing r) (forwardAverage s bs)) -
    scalarPair ((forwardAverage t * forwardAverage r)
        (backwardDifference t dt br - backwardDifference r dr bt))
      ((smoothing s * smoothing t) (forwardAverage r br)) = 0 := by
  rw [(average_commute hrt.symm).eq, (smoothing_commute hst).eq,
    cross_component_pair hst hrs.symm, cross_component_pair hrt hrs, (smoothing_commute hrs).eq]
  let R := smoothing t * (smoothing s * smoothing r)
  change
    scalarPair (forwardAverage t (backwardDifference s ds bt - backwardDifference t dt bs)) (R bs) -
    scalarPair (forwardAverage t (backwardDifference t dt br - backwardDifference r dr bt)) (R br) = 0
  have smoothAdj : Adjoints R R :=
    self_adjoint_product (smoothing_adjoint t)
      (self_adjoint_product (smoothing_adjoint s) (smoothing_adjoint r) (smoothing_commute hrs.symm))
      ((smoothing_commute hst.symm).mul_right (smoothing_commute hrt.symm))
  have commAverage (u : Equiv.Perm Site) (hur : Commute u r) (hus : Commute u s)
      (hut : Commute u t) : Commute (forwardAverage u) R :=
    (average_smoothing_commute hut).mul_right
      ((average_smoothing_commute hus).mul_right (average_smoothing_commute hur))
  have commDiff (u : Equiv.Perm Site) (d : ℝ)
      (hur : Commute u r) (hus : Commute u s) (hut : Commute u t) :
      Commute (forwardDifference u d) R :=
    (difference_smoothing_commute hut d).mul_right
      ((difference_smoothing_commute hus d).mul_right (difference_smoothing_commute hur d))
  have diagonal (f : Scalar Site) :
      scalarPair (forwardAverage t (backwardDifference t dt f)) (R f) = 0 := by
    change scalarPair ((forwardAverage t * backwardDifference t dt) f) _ = _
    rw [centered_eq]
    exact skew_work_zero (centered_skew t dt) smoothAdj
      ((commAverage t.symm hrt.symm.inv_left hst.symm.inv_left (Commute.refl t).inv_left).mul_left
        (commDiff t dt hrt.symm hst.symm (Commute.refl t))) f
  have move (u : Equiv.Perm Site) (d : ℝ)
      (hur : Commute u r) (hus : Commute u s) (hut : Commute u t)
      (f g : Scalar Site) :
      scalarPair (forwardAverage t (backwardDifference u d f)) (R g) =
        -scalarPair f (forwardAverage t.symm (R (forwardDifference u d g))) := by
    rw [adjoints_left (average_adjoint t), backwardDifference, LinearMap.neg_apply,
      scalarPair_neg_left, scalarPair_comm ((forwardDifference u.symm d) f),
      difference_adjoint u.symm, Equiv.symm_symm, scalarPair_comm _ f]
    have hc : Commute (forwardDifference u d) (forwardAverage t.symm) :=
      (average_difference_commute hut.inv_right.symm d).symm
    have swap : forwardDifference u d * (forwardAverage t.symm * R) =
        forwardAverage t.symm * (R * forwardDifference u d) := by
      rw [hc.left_comm, (commDiff u d hur hus hut).eq]
    exact congrArg (fun op : Stencil Site ↦ -scalarPair f (op g)) swap
  have diagDiv : scalarPair bt (forwardAverage t.symm (R (forwardDifference t dt bt))) = 0 := by
    have h := move t dt hrt.symm hst.symm (Commute.refl t) bt bt
    rw [diagonal] at h
    linarith only [h]
  have hd : scalarPair bt (forwardAverage t.symm
      (R (forwardDifference r dr br + forwardDifference s ds bs + forwardDifference t dt bt))) = 0 := by
    rw [hb, map_zero, map_zero]
    simp [scalarPair]
  simp only [map_add, scalarPair_add_right, diagDiv, add_zero] at hd
  simp only [map_sub, scalarPair_sub_left, diagonal, sub_zero, zero_sub]
  rw [move s ds hrs.symm (Commute.refl s) hst bt bs, move r dr (Commute.refl r) hrs hrt bt br]
  linarith only [hd]

omit [Fintype Site] in
private theorem gather_scatter_apply {s t : Equiv.Perm Site} (h : Commute s t) (f : Scalar Site) :
    (forwardAverage s * forwardAverage t) ((forwardAverage t.symm * forwardAverage s.symm) f) =
      (smoothing s * smoothing t) f :=
  congrArg (fun op : Stencil Site ↦ op f) (gather_scatter_component h)

omit [Fintype Site] in
theorem gather_pairing (m : Grid Site) (b : Density Site) :
    gatherEdges m (pairing m b) = Field.ofComponents
      ((smoothing m.wraps.y * smoothing m.wraps.z) (forwardAverage m.wraps.x b.x))
      ((smoothing m.wraps.z * smoothing m.wraps.x) (forwardAverage m.wraps.y b.y))
      ((smoothing m.wraps.x * smoothing m.wraps.y) (forwardAverage m.wraps.z b.z)) := by
  simp only [gatherEdges, pairing, scatter, gatherFaces, fieldMap_apply, LinearMap.comp_apply,
    x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents,
    gather_scatter_apply m.wraps.yz, gather_scatter_apply m.wraps.xz.symm,
    gather_scatter_apply m.wraps.xy]

/-- The native Hall stencil has all three harmonic EMF sums zero for a
constant scalar coefficient on the discrete solenoidal subspace. This proof
uses finite-sum reindexing under commuting wraps and includes every mode. -/
theorem constant_hall_componentSums (m : Grid Site) (k : ℝ) (b : Density Site)
    (hb : divergence m b = 0) : componentSums (electricField m (fun _ ↦ k) b) = 0 := by
  let j := gatherEdges m (current m b)
  let v := gatherEdges m (pairing m b)
  suffices h : (k * (scalarPair j.y v.z - scalarPair j.z v.y),
      k * (scalarPair j.z v.x - scalarPair j.x v.z),
      k * (scalarPair j.x v.y - scalarPair j.y v.x)) = (0 : Triple) by
    rw [electricField, componentSums_scatter]
    simpa only [componentSums, Field.x, Field.y, Field.z, hallCross, ← Finset.mul_sum,
      Finset.sum_sub_distrib, scalarPair, j, v] using h
  have hb₁ : forwardDifference m.wraps.y m.spacing.2.1 b.y +
      forwardDifference m.wraps.z m.spacing.2.2 b.z + forwardDifference m.wraps.x m.spacing.1 b.x = 0 :=
    calc _ = divergence m b := by unfold divergence; abel
         _ = 0 := hb
  have hb₂ : forwardDifference m.wraps.z m.spacing.2.2 b.z +
      forwardDifference m.wraps.x m.spacing.1 b.x + forwardDifference m.wraps.y m.spacing.2.1 b.y = 0 :=
    calc _ = divergence m b := by unfold divergence; abel
         _ = 0 := hb
  have hx := crossed_component_sum m.wraps.yz m.wraps.xy.symm m.wraps.xz.symm
    m.spacing.2.1 m.spacing.2.2 m.spacing.1 b.y b.z b.x hb₁
  have hy := crossed_component_sum m.wraps.xz.symm m.wraps.yz.symm m.wraps.xy
    m.spacing.2.2 m.spacing.1 m.spacing.2.1 b.z b.x b.y hb₂
  have hz := crossed_component_sum m.wraps.xy m.wraps.xz m.wraps.yz
    m.spacing.1 m.spacing.2.1 m.spacing.2.2 b.x b.y b.z hb
  have hwork : scalarPair j.y v.z - scalarPair j.z v.y = 0 ∧
      scalarPair j.z v.x - scalarPair j.x v.z = 0 ∧ scalarPair j.x v.y - scalarPair j.y v.x = 0 := by
    simp only [j, v, gather_pairing, gatherEdges, current, fieldMap_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, x_apply, y_apply, z_apply, Field.x_ofComponents, Field.y_ofComponents,
      Field.z_ofComponents]
    exact ⟨hx, hy, hz⟩
  rw [hwork.1, hwork.2.1, hwork.2.2, mul_zero]
  rfl

theorem constant_hall_guide_work (m : Grid Site) (k : ℝ) (b : Density Site) (guide : Triple)
    (hb : divergence m b = 0) : wedge m (electricField m (fun _ ↦ k) b) (constant guide) = 0 := by
  rw [wedge_guide, constant_hall_componentSums m k b hb]
  simp [dot]

omit [Fintype Site] in
theorem divergence_totalField (m : Grid Site) (guide : Triple) (a : Density Site) :
    divergence m (totalField m guide a) = 0 := by
  have h (b : Density Site) : divergence m (b + constant guide) = divergence m b := by
    funext q
    simp [divergence, constant, Field.x, Field.y, Field.z]
  rw [totalField, h, divergence_curl]

/-- The two terms of the anchored readout are individually invariant for a
constant coefficient on an accepted native midpoint Hall step. -/
theorem accepted_constant_hall_midpoint (m : Grid Site) (k : ℝ) (guide : Triple)
    (a₀ a₁ e : Density Site) (τ s₀ s₁ : ℝ)
    (hE : e = electricField m (fun _ ↦ k)
      (midpoint (totalField m guide a₀) (totalField m guide a₁)))
    (hF : totalField m guide a₁ - totalField m guide a₀ = (-τ) • curl m e)
    (hs : s₁ = s₀ - τ * wedge m e (constant guide)) :
    helicity m a₁ = helicity m a₀ ∧ s₁ = s₀ := by
  have hd : divergence m (midpoint (totalField m guide a₀) (totalField m guide a₁)) = 0 := by
    rw [midpoint_totalField]
    exact divergence_totalField m guide (midpoint a₀ a₁)
  have hg : wedge m e (constant guide) = 0 := by
    rw [hE]
    exact constant_hall_guide_work m k _ guide hd
  have hh := (accepted_hall_midpoint m (fun _ ↦ k) guide a₀ a₁ e τ s₀ s₁ hE hF hs).2.1
  rw [hg, mul_zero] at hh
  rw [hg, mul_zero, sub_zero] at hs
  exact ⟨sub_eq_zero.mp hh, hs⟩

end ConstantCoefficient

end Sum

/-- info: 'Mhd.NativeHallGuide.divergence_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divergence_curl

/-- info: 'Mhd.NativeHallGuide.scatter_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scatter_adjoint

/-- info: 'Mhd.NativeHallGuide.curl_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curl_adjoint

/-- info: 'Mhd.NativeHallGuide.wedge_guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wedge_guide

/-- info: 'Mhd.NativeHallGuide.wedge_curl_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wedge_curl_symmetric

/-- info: 'Mhd.NativeHallGuide.helicity_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms helicity_gauge_invariant

/-- info: 'Mhd.NativeHallGuide.electricField_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms electricField_orthogonal

/-- info: 'Mhd.NativeHallGuide.midpoint_helicity_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_helicity_residual

/-- info: 'Mhd.NativeHallGuide.midpoint_helicity_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_helicity_balance

/-- info: 'Mhd.NativeHallGuide.anchored_midpoint_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_midpoint_balance

/-- info: 'Mhd.NativeHallGuide.anchored_midpoint_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_midpoint_conserved

/-- info: 'Mhd.NativeHallGuide.anchored_origin_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_origin_invariant

/-- info: 'Mhd.NativeHallGuide.anchored_remap_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_remap_jump

/-- info: 'Mhd.NativeHallGuide.accepted_hall_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_hall_midpoint

/-- info: 'Mhd.NativeHallGuide.guide_pair_of_equal_curl_and_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guide_pair_of_equal_curl_and_total

/-- info: 'Mhd.NativeHallGuide.curl_only_guide_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curl_only_guide_collision

/-- info: 'Mhd.NativeHallGuide.constant_hall_componentSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_hall_componentSums

/-- info: 'Mhd.NativeHallGuide.constant_hall_guide_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_hall_guide_work

/-- info: 'Mhd.NativeHallGuide.accepted_constant_hall_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_constant_hall_midpoint

end

end Mhd.NativeHallGuide
