import Mhd.Helicity.HelicityRestriction

/-!
# Integer integral cochains for native Hall helicity receipts

Each edge word represents a line integral and each face word a flux. The sums
below count all wrapped stencil entries, including repeated sites of short axes.
-/

namespace Mhd.NativeHelicityReceipt

noncomputable section

open Mhd.NativeHallGuide
open Mhd.HallAdjoint (Triple dot)
open Mhd.HallAdjoint.Periodic (Wraps Field)
open scoped BigOperators

inductive Axis | x | y | z deriving DecidableEq

def Axis.next : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

abbrev Cochain (Site : Type*) := Site → Axis → ℤ

variable {Site : Type*}

def forward (w : Wraps Site) : Axis → Equiv.Perm Site
  | .x => w.x
  | .y => w.y
  | .z => w.z

def length (m : Grid Site) : Axis → ℝ
  | .x => m.spacing.1
  | .y => m.spacing.2.1
  | .z => m.spacing.2.2

def area (m : Grid Site) (d : Axis) : ℝ := length m d.next * length m d.next.next

theorem length_pos (m : Grid Site) (d : Axis) : 0 < length m d := by
  cases d
  exacts [m.spacing_pos.1, m.spacing_pos.2.1, m.spacing_pos.2.2]

theorem area_pos (m : Grid Site) (d : Axis) : 0 < area m d :=
  mul_pos (length_pos m _) (length_pos m _)

theorem volume_eq_length_area (m : Grid Site) (d : Axis) :
    m.volume = length m d * area m d := by
  cases d <;> simp [Grid.volume, length, area, Axis.next] <;> ring

def component (v : Triple) : Axis → ℝ
  | .x => v.1
  | .y => v.2.1
  | .z => v.2.2

def vector (f : Axis → ℝ) : Triple := (f .x, f .y, f .z)

@[simp] theorem component_vector (f : Axis → ℝ) (d : Axis) :
    component (vector f) d = f d := by cases d <;> rfl

private theorem vector_ext {u v : Triple} (h : ∀ d, component u d = component v d) : u = v :=
  Prod.ext (h .x) (Prod.ext (h .y) (h .z))

def edgeDensity (m : Grid Site) (a : Cochain Site) : Density Site :=
  fun i ↦ vector fun d ↦ (a i d : ℝ) / length m d

def faceDensity (m : Grid Site) (b : Cochain Site) : Density Site :=
  fun i ↦ vector fun d ↦ (b i d : ℝ) / area m d

def guideDensity (m : Grid Site) (g : Axis → ℤ) : Triple :=
  vector fun d ↦ (g d : ℝ) / area m d

/-- Signed Stokes circulation around the face with positive normal d. -/
def circulation (w : Wraps Site) (a : Cochain Site) (i : Site) (d : Axis) : ℤ :=
  (a (forward w d.next i) d.next.next - a i d.next.next) -
    (a (forward w d.next.next i) d.next - a i d.next)

theorem curl_edgeDensity (m : Grid Site) (a : Cochain Site) :
    curl m (edgeDensity m a) = faceDensity m (circulation m.wraps a) := by
  funext i
  apply vector_ext
  intro d
  cases d <;> simp [curl, edgeDensity, faceDensity, circulation, Field.ofComponents,
    Field.x, Field.y, Field.z, vector, component, forward, Axis.next, length, area]
  all_goals field_simp [m.spacing_pos.1.ne', m.spacing_pos.2.1.ne', m.spacing_pos.2.2.ne']

/-- The four transverse edge integrals and two normal fluxes are the
unnormalized operands of one wedge product. -/
def edgeSum (w : Wraps Site) (a : Cochain Site) (i : Site) (d : Axis) : ℤ :=
  let s := forward w d.next
  let t := forward w d.next.next
  a i d + a (s i) d + a (t i) d + a (t (s i)) d

def faceSum (w : Wraps Site) (b : Cochain Site) (i : Site) (d : Axis) : ℤ :=
  b i d + b (forward w d i) d

def wedge8 [Fintype Site] (w : Wraps Site) (a b : Cochain Site) : ℤ :=
  ∑ i, (edgeSum w a i .x * faceSum w b i .x +
    edgeSum w a i .y * faceSum w b i .y + edgeSum w a i .z * faceSum w b i .z)

private theorem gather_edge_component (m : Grid Site) (a : Cochain Site) (i : Site) (d : Axis) :
    component (gatherEdges m (edgeDensity m a) i) d =
      (edgeSum m.wraps a i d : ℝ) / (4 * length m d) := by
  cases d <;> simp [gatherEdges, edgeDensity, edgeSum, forward, Axis.next, length, vector,
    component, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]
  all_goals ring

private theorem gather_face_component (m : Grid Site) (b : Cochain Site) (i : Site) (d : Axis) :
    component (gatherFaces m (faceDensity m b) i) d =
      (faceSum m.wraps b i d : ℝ) / (2 * area m d) := by
  cases d <;> simp [gatherFaces, faceDensity, faceSum, forward, vector, component,
    Field.ofComponents, Field.x, Field.y, Field.z]
  all_goals ring

private theorem wedge_component (m : Grid Site) (a b : Cochain Site) (i : Site) (d : Axis) :
    8 * m.volume * (component (gatherEdges m (edgeDensity m a) i) d *
      component (gatherFaces m (faceDensity m b) i) d) =
        (edgeSum m.wraps a i d : ℝ) * faceSum m.wraps b i d := by
  rw [gather_edge_component, gather_face_component, volume_eq_length_area m d]
  field_simp [(length_pos m d).ne', (area_pos m d).ne']
  ring

/-- The stored signed integer sum equals eight times the native metric wedge. -/
theorem wedge8_eq [Fintype Site] (m : Grid Site) (a b : Cochain Site) :
    (wedge8 m.wraps a b : ℝ) = 8 * wedge m (edgeDensity m a) (faceDensity m b) := by
  simp only [wedge8, Int.cast_sum, Int.cast_add, Int.cast_mul, wedge, metricPair,
    Mhd.HallAdjoint.Periodic.pair, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold dot
  rw [mul_add, mul_add]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (wedge_component m a b i .x)
    (wedge_component m a b i .y)) (wedge_component m a b i .z)).symm

def helicity8 [Fintype Site] (m : Grid Site) (a : Cochain Site) : ℤ :=
  wedge8 m.wraps a (circulation m.wraps a)

theorem helicity8_eq [Fintype Site] (m : Grid Site) (a : Cochain Site) :
    (helicity8 m a : ℝ) = 8 * helicity m (edgeDensity m a) := by
  rw [helicity8, wedge8_eq, helicity, curl_edgeDensity]

/-- Componentwise admission of the integral flux and constant guide identifies
the actual total field used by the native midpoint operation. -/
theorem totalField_of_rows (m : Grid Site) (g : Axis → ℤ) (a b : Cochain Site)
    (rows : ∀ i d, b i d = circulation m.wraps a i d + g d) :
    totalField m (guideDensity m g) (edgeDensity m a) = faceDensity m b := by
  rw [totalField, curl_edgeDensity]
  funext i
  apply vector_ext
  intro d
  cases d <;> simp [component, guideDensity, faceDensity, vector, constant, rows, add_div]


private theorem sum_edgeSum [Fintype Site] (w : Wraps Site) (a : Cochain Site) (d : Axis) :
    (∑ i, edgeSum w a i d) = 4 * ∑ i, a i d := by
  let s := forward w d.next
  let t := forward w d.next.next
  let f := fun i ↦ a i d
  change (∑ i, (f i + f (s i) + f (t i) + f (t (s i)))) = 4 * ∑ i, f i
  simp only [Finset.sum_add_distrib, Equiv.sum_comp s f, Equiv.sum_comp t f,
    ← Equiv.trans_apply, Equiv.sum_comp (s.trans t) f]
  ring

/-- Eight times the unaveraged edge-dot-guide sum evaluated by midpoint replay. -/
def guideDot8 [Fintype Site] (n : Cochain Site) (g : Axis → ℤ) : ℤ :=
  8 * ∑ i, (n i .x * g .x + n i .y * g .y + n i .z * g .z)

/-- Periodic reindexing reduces the guide wedge to the edge-dot-guide sum
used by the scalar comparison, including on identified rows. -/
theorem constant_guide_sum [Fintype Site] (w : Wraps Site) (n : Cochain Site) (g : Axis → ℤ) :
    wedge8 w n (fun _ ↦ g) = guideDot8 n g := by
  simp only [wedge8, guideDot8, faceSum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_edgeSum]
  ring

/-- The endpoint loop pairs potential edges with total flux minus the guide. -/
theorem endpoint_wedge8 [Fintype Site] (m : Grid Site) (a b : Cochain Site) (g : Axis → ℤ)
    (rows : ∀ i d, b i d = circulation m.wraps a i d + g d) :
    wedge8 m.wraps a (fun i d ↦ b i d - g d) = helicity8 m a := by
  simp only [helicity8, rows, add_sub_cancel_right]

/-- The stored edge numerator divided by D recovers the EMF. -/
def emfDensity (m : Grid Site) (n : Cochain Site) (D : ℤ) : Density Site :=
  (D : ℝ)⁻¹ • edgeDensity m n

private theorem component_smul (c : ℝ) (v : Triple) (d : Axis) :
    component (c • v) d = c * component v d := by cases d <;> rfl

/-- Extracting a common positive volume from the edge numerators and their
denominator preserves the decoded EMF on every edge. -/
theorem emfDensity_cancel (m : Grid Site) (r : Cochain Site) (v D : ℤ) (hv : v ≠ 0) :
    emfDensity m (fun i d ↦ v * r i d) (v * D) = emfDensity m r D := by
  funext i
  apply vector_ext
  intro d
  simp only [emfDensity, Pi.smul_apply, component_smul, edgeDensity, component_vector,
    Int.cast_mul, mul_inv_rev]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp [hv']

private theorem component_sub (u v : Triple) (d : Axis) :
    component (u - v) d = component u d - component v d := by cases d <;> rfl

/-- The integer residual on each oriented face implies the physical Faraday
equation for this same stored EMF and the rational duration p/q. -/
theorem faraday_of_rows (m : Grid Site) (b₀ b₁ n : Cochain Site) (D p q : ℤ)
    (hD : D ≠ 0) (hq : q ≠ 0)
    (rows : ∀ i d, (b₁ i d - b₀ i d) * (D * q) + circulation m.wraps n i d * p = 0) :
    faceDensity m b₁ - faceDensity m b₀ =
      (-((p : ℝ) / q)) • curl m (emfDensity m n D) := by
  rw [emfDensity, map_smul, curl_edgeDensity]
  funext i
  apply vector_ext
  intro d
  simp only [Pi.sub_apply, Pi.smul_apply, component_smul, component_sub, faceDensity,
    component_vector]
  have heq : ((b₁ i d : ℝ) - b₀ i d) * (D * (q : ℝ)) +
      (circulation m.wraps n i d : ℝ) * p = 0 := by exact_mod_cast rows i d
  field_simp [(area_pos m d).ne', show (D : ℝ) ≠ 0 by exact_mod_cast hD,
    show (q : ℝ) ≠ 0 by exact_mod_cast hq]
  linear_combination heq

private theorem wedge_smul (m : Grid Site) [Fintype Site] (a b : Density Site) (c : ℝ) :
    wedge m (c • a) b = c * wedge m a b := by
  simp only [wedge, map_smul, metricPair, Mhd.HallAdjoint.Periodic.pair, Pi.smul_apply,
    dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem guide_wedge8_eq [Fintype Site] (m : Grid Site) (n : Cochain Site)
    (g : Axis → ℤ) (D : ℤ) (hD : D ≠ 0) :
    (wedge8 m.wraps n (fun _ ↦ g) : ℝ) =
      8 * D * wedge m (emfDensity m n D) (constant (guideDensity m g)) := by
  rw [wedge8_eq, emfDensity, wedge_smul]
  change 8 * wedge m (edgeDensity m n) _ =
    8 * (D : ℝ) * ((D : ℝ)⁻¹ * wedge m (edgeDensity m n) (faceDensity m (fun _ ↦ g)))
  field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast hD]

/-- Both endpoint numbers and the guide product use the same signed integral
wedge. The comparison therefore measures the physical guide exchange. -/
theorem signed_exchange_of_row [Fintype Site] (m : Grid Site) (g : Axis → ℤ)
    (a₀ a₁ n : Cochain Site) (D p q : ℤ) (hD : D ≠ 0) (hq : q ≠ 0)
    (row : (helicity8 m a₁ - helicity8 m a₀) * (D * q) =
      wedge8 m.wraps n (fun _ ↦ g) * (2 * p)) :
    helicity m (edgeDensity m a₁) - helicity m (edgeDensity m a₀) =
      2 * ((p : ℝ) / q) * wedge m (emfDensity m n D) (constant (guideDensity m g)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) row
  push_cast at h
  rw [helicity8_eq, helicity8_eq, guide_wedge8_eq _ _ _ _ hD] at h
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp [hq']
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD')
  linear_combination h

/-- Eight times the anchored readout combines endpoint helicity eighths and
history sixteenths in the same unit on every grid. -/
theorem anchored_units [Fintype Site] (m : Grid Site) (a : Cochain Site) (s : ℤ) :
    ((helicity8 m a + s : ℤ) : ℝ) = 8 * anchored m (edgeDensity m a) (s / 16) := by
  rw [Int.cast_add, helicity8_eq, anchored]
  ring

/-- The accepted history update and the measured endpoint numbers imply the
physical signed history law. -/
theorem history_of_rows [Fintype Site] (m : Grid Site) (g : Axis → ℤ)
    (a₀ a₁ n : Cochain Site) (D p q s₀ s₁ : ℤ) (hD : D ≠ 0) (hq : q ≠ 0)
    (exchange : (helicity8 m a₁ - helicity8 m a₀) * (D * q) =
      wedge8 m.wraps n (fun _ ↦ g) * (2 * p))
    (history : s₀ - (helicity8 m a₁ - helicity8 m a₀) = s₁) :
    (s₁ : ℝ) / 16 = s₀ / 16 - ((p : ℝ) / q) *
      wedge m (emfDensity m n D) (constant (guideDensity m g)) := by
  have hs := congrArg (Int.cast : ℤ → ℝ) history
  push_cast at hs
  rw [helicity8_eq, helicity8_eq] at hs
  linear_combination -hs / 16 -
    signed_exchange_of_row m g a₀ a₁ n D p q hD hq exchange / 2

open Mhd.HelicityRestriction.SixLayer (grid coarseGrid blockNode restrictPotential blockLoss)

/-- Two fine axial edge integrals form one coarse axial edge. Transverse edges
are inherited at the lower endpoint of the block. -/
def restrictEdges (a : Cochain (Fin 6)) (j : Fin 3) : Axis → ℤ
  | .x => a (blockNode j 0) .x
  | .y => a (blockNode j 0) .y
  | .z => a (blockNode j 0) .z + a (blockNode j 1) .z

theorem edgeDensity_restrict (a : Cochain (Fin 6)) :
    edgeDensity coarseGrid (restrictEdges a) = restrictPotential (edgeDensity grid a) := by
  funext j
  apply vector_ext
  intro d
  have hf : grid.spacing = (1, 1, 1) := rfl
  have hc : coarseGrid.spacing = (1, 1, 2) := rfl
  cases d <;> simp [edgeDensity, restrictPotential, restrictEdges, component, vector,
    length, hf, hc]

/-- The signed coarse-minus-fine integer measures the actual three periodic
block losses, including the seam, in eighths of helicity. -/
theorem strip_remap_units (a : Cochain (Fin 6)) (s : ℤ) :
    ((helicity8 coarseGrid (restrictEdges a) - helicity8 grid a : ℤ) : ℝ) =
      8 * (anchored coarseGrid (restrictPotential (edgeDensity grid a)) (s / 16) -
        anchored grid (edgeDensity grid a) (s / 16)) ∧
    ((helicity8 coarseGrid (restrictEdges a) - helicity8 grid a : ℤ) : ℝ) =
      -8 * ∑ j, blockLoss (edgeDensity grid a) j := by
  rw [Int.cast_sub, helicity8_eq, helicity8_eq, edgeDensity_restrict, anchored_remap_jump]
  constructor
  · ring
  · linear_combination 8 * (Mhd.HelicityRestriction.SixLayer.periodic_coarsening
      (edgeDensity grid a)).2

/-- The coarse endpoint may supply a different primitive. Equal admitted
circulations transfer the measured jump to the restricted potential. -/
theorem strip_remap_gauge (a : Cochain (Fin 6)) (c : Cochain (Fin 3))
    (same : circulation coarseGrid.wraps c = circulation coarseGrid.wraps (restrictEdges a)) :
    ((helicity8 coarseGrid c - helicity8 grid a : ℤ) : ℝ) =
      -8 * ∑ j, blockLoss (edgeDensity grid a) j := by
  have hc : curl coarseGrid (edgeDensity coarseGrid c) =
      curl coarseGrid (edgeDensity coarseGrid (restrictEdges a)) := by
    rw [curl_edgeDensity, curl_edgeDensity, same]
  have he := helicity_gauge_invariant _ _ _ hc
  calc
    _ = ((helicity8 coarseGrid (restrictEdges a) - helicity8 grid a : ℤ) : ℝ) := by
      simp only [Int.cast_sub, helicity8_eq, he]
    _ = _ := (strip_remap_units a 0).2

/-- info: 'Mhd.NativeHelicityReceipt.curl_edgeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curl_edgeDensity

/-- info: 'Mhd.NativeHelicityReceipt.wedge8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wedge8_eq

/-- info: 'Mhd.NativeHelicityReceipt.constant_guide_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_guide_sum

/-- info: 'Mhd.NativeHelicityReceipt.emfDensity_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emfDensity_cancel

/-- info: 'Mhd.NativeHelicityReceipt.faraday_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faraday_of_rows

/-- info: 'Mhd.NativeHelicityReceipt.signed_exchange_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_exchange_of_row

/-- info: 'Mhd.NativeHelicityReceipt.history_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms history_of_rows

/-- info: 'Mhd.NativeHelicityReceipt.anchored_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_units

/-- info: 'Mhd.NativeHelicityReceipt.strip_remap_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strip_remap_units

/-- info: 'Mhd.NativeHelicityReceipt.strip_remap_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strip_remap_gauge

end

end Mhd.NativeHelicityReceipt
