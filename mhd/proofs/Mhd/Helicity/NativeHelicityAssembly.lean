import Mhd.Helicity.NativeHelicityReceipt

/-!
# Integer midpoint Hall assembly

The current and face pairing each carry a factor of their component edge
length. The ordered Hall product uses the other two components, so integration
on the target edge combines those factors into the full cell volume.
-/

namespace Mhd.NativeHelicityAssembly

open Mhd.HallAdjoint (Triple hallCross)
open Mhd.HallAdjoint.Periodic (Wraps Field)
open Mhd.NativeHallGuide
open Mhd.NativeHelicityReceipt (Axis Cochain area component component_vector edgeDensity edgeSum
  emfDensity faceDensity faceSum forward length vector volume_eq_length_area)

noncomputable section

variable {Site : Type*}

/-- Integral volume in the common geometric unit. -/
def volumeWord (h : Axis → ℤ) : ℤ := h .x * h .y * h .z

/-- Common denominator of the full integrated EMF numerators. -/
def emfDenominator (h : Axis → ℤ) : ℤ := 2048 * volumeWord h ^ 3

private def midpointSums (b₀ b₁ : Cochain Site) : Cochain Site :=
  fun i d ↦ b₀ i d + b₁ i d

private def currentNumerators (w : Wraps Site) (h : Axis → ℤ) (b : Cochain Site) : Cochain Site :=
  fun i d ↦
    let j := d.next
    let k := j.next
    let weighted q e := h e ^ 2 * b q e
    (weighted i k - weighted ((forward w j).symm i) k) -
      (weighted i j - weighted ((forward w k).symm i) j)

private def backwardSum (w : Wraps Site) (a : Cochain Site) : Cochain Site :=
  fun i d ↦
    let s := (forward w d.next).symm
    let t := (forward w d.next.next).symm
    a i d + a (s i) d + a (t i) d + a (t (s i)) d

private def hallProduct (samples : Site → ℤ) (j p : Cochain Site) : Cochain Site :=
  fun i d ↦ samples i * (j i d.next * p i d.next.next - j i d.next.next * p i d.next)

/-- The four-corner scatter after applying the signed cell Hall coefficient,
with the common volume factor deferred. -/
def reducedEmfNumerators (w : Wraps Site) (h : Axis → ℤ) (samples : Site → ℤ)
    (b₀ b₁ : Cochain Site) : Cochain Site :=
  let b := midpointSums b₀ b₁
  let j := edgeSum w (currentNumerators w h b)
  let p := edgeSum w (backwardSum w (faceSum w b))
  backwardSum w (hallProduct samples j p)

/-- The full signed integral edge numerators checked against the stored EMF. -/
def emfNumerators (w : Wraps Site) (h : Axis → ℤ) (samples : Site → ℤ)
    (b₀ b₁ : Cochain Site) : Cochain Site :=
  fun i d ↦ volumeWord h * reducedEmfNumerators w h samples b₀ b₁ i d

private def weightedDensity (a : Cochain Site) (scale : Axis → ℝ) : Density Site :=
  fun i ↦ vector fun d ↦ scale d * (a i d : ℝ)

private theorem density_ext {a b : Density Site} (h : ∀ i d,
    component (a i) d = component (b i) d) : a = b := by
  funext i
  exact Prod.ext (h i .x) (Prod.ext (h i .y) (h i .z))

private theorem component_smul (c : ℝ) (a : Triple) (d : Axis) :
    component (c • a) d = c * component a d := by cases d <;> rfl

private theorem component_add (a b : Triple) (d : Axis) :
    component (a + b) d = component a d + component b d := by cases d <;> rfl

private theorem weighted_component (a : Cochain Site) (scale : Axis → ℝ) (i : Site)
    (d : Axis) : component (weightedDensity a scale i) d = scale d * (a i d : ℝ) :=
  component_vector _ d

private theorem length_pos (m : Grid Site) (d : Axis) : 0 < length m d := by
  cases d
  exacts [m.spacing_pos.1, m.spacing_pos.2.1, m.spacing_pos.2.2]

private theorem length_ne_zero (m : Grid Site) (d : Axis) : length m d ≠ 0 :=
  (length_pos m d).ne'

private theorem area_ne_zero (m : Grid Site) (d : Axis) : area m d ≠ 0 :=
  mul_ne_zero (length_ne_zero m d.next) (length_ne_zero m d.next.next)

private theorem cast_volume (m : Grid Site) (h : Axis → ℤ)
    (hh : ∀ d, (h d : ℝ) = length m d) : (volumeWord h : ℝ) = m.volume := by
  simp only [volumeWord, Int.cast_mul, hh, length, Grid.volume]

private theorem backward_corner_commutes (w : Wraps Site) (d : Axis) (i : Site) :
    (forward w d.next).symm ((forward w d.next.next).symm i) =
      (forward w d.next.next).symm ((forward w d.next).symm i) := by
  have hs : Commute (forward w d.next) (forward w d.next.next) := by
    cases d
    exacts [w.yz, w.xz.symm, w.xy]
  exact congrArg (fun s : Equiv.Perm Site ↦ s i) hs.inv_inv.eq

private theorem current_component (m : Grid Site) (b : Density Site) (i : Site) (d : Axis) :
    component (current m b i) d =
      (length m d.next)⁻¹ *
        (component (b i) d.next.next -
          component (b ((forward m.wraps d.next).symm i)) d.next.next) -
      (length m d.next.next)⁻¹ *
        (component (b i) d.next -
          component (b ((forward m.wraps d.next.next).symm i)) d.next) := by
  cases d <;> simp [current, component, forward, Axis.next, length, Field.ofComponents,
    Field.x, Field.y, Field.z]

private theorem gather_face_component (m : Grid Site) (b : Density Site) (i : Site) (d : Axis) :
    component (gatherFaces m b i) d =
      (component (b i) d + component (b (forward m.wraps d i)) d) / 2 := by
  cases d <;> simp [gatherFaces, component, forward, Field.ofComponents,
    Field.x, Field.y, Field.z]

private theorem gather_edge_component (m : Grid Site) (a : Density Site) (i : Site) (d : Axis) :
    component (gatherEdges m a i) d =
      (component (a i) d + component (a (forward m.wraps d.next i)) d +
        component (a (forward m.wraps d.next.next i)) d +
        component (a (forward m.wraps d.next.next (forward m.wraps d.next i))) d) / 4 := by
  cases d <;> simp [gatherEdges, component, forward, Axis.next, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, Field.z] <;> ring

private theorem scatter_component (m : Grid Site) (a : Density Site) (i : Site) (d : Axis) :
    component (scatter m a i) d =
      (component (a i) d + component (a ((forward m.wraps d.next).symm i)) d +
        component (a ((forward m.wraps d.next.next).symm i)) d +
        component (a ((forward m.wraps d.next.next).symm ((forward m.wraps d.next).symm i))) d) /
        4 := by
  rw [← backward_corner_commutes m.wraps d i]
  cases d <;> simp [scatter, component, forward, Axis.next, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, Field.z] <;> ring

private theorem hall_product_component (sample : ℝ) (u v : Triple) (d : Axis) :
    component (hallCross sample u v) d = sample *
      (component u d.next * component v d.next.next -
        component u d.next.next * component v d.next) := by cases d <;> rfl

private theorem midpoint_words (m : Grid Site) (b₀ b₁ : Cochain Site) :
    NativeHallGuide.midpoint (faceDensity m b₀) (faceDensity m b₁) =
      weightedDensity (midpointSums b₀ b₁) (fun d ↦ length m d / (2 * m.volume)) := by
  apply density_ext
  intro i d
  simp only [NativeHallGuide.midpoint, Pi.smul_apply, Pi.add_apply, component_smul, component_add,
    faceDensity, component_vector, weighted_component, midpointSums, Int.cast_add]
  rw [volume_eq_length_area m d]
  field_simp [length_ne_zero m d, area_ne_zero m d]

private theorem current_words (m : Grid Site) (h : Axis → ℤ) (b : Cochain Site)
    (hh : ∀ d, (h d : ℝ) = length m d) :
    current m (weightedDensity b (fun d ↦ length m d / (2 * m.volume))) =
      weightedDensity (currentNumerators m.wraps h b) (fun d ↦ length m d / (2 * m.volume ^ 2)) := by
  apply density_ext
  intro i d
  simp only [current_component, weighted_component, currentNumerators, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, hh]
  rw [volume_eq_length_area m d]
  simp only [area]
  field_simp [length_ne_zero m]

private theorem gather_face_words (m : Grid Site) (b : Cochain Site) (scale : Axis → ℝ) :
    gatherFaces m (weightedDensity b scale) =
      weightedDensity (faceSum m.wraps b) (fun d ↦ scale d / 2) := by
  apply density_ext
  intro i d
  simp only [gather_face_component, weighted_component, faceSum, Int.cast_add]
  ring

private theorem gather_edge_words (m : Grid Site) (a : Cochain Site) (scale : Axis → ℝ) :
    gatherEdges m (weightedDensity a scale) =
      weightedDensity (edgeSum m.wraps a) (fun d ↦ scale d / 4) := by
  apply density_ext
  intro i d
  simp only [gather_edge_component, weighted_component, edgeSum, Int.cast_add]
  ring

private theorem scatter_words (m : Grid Site) (a : Cochain Site) (scale : Axis → ℝ) :
    scatter m (weightedDensity a scale) =
      weightedDensity (backwardSum m.wraps a) (fun d ↦ scale d / 4) := by
  apply density_ext
  intro i d
  simp only [scatter_component, weighted_component, backwardSum, Int.cast_add]
  ring

private theorem cross_words (m : Grid Site) (samples : Site → ℤ) (j p : Cochain Site) :
    (fun i ↦ hallCross (samples i : ℝ)
      (weightedDensity j (fun d ↦ length m d / (2 * m.volume ^ 2) / 4) i)
      (weightedDensity p (fun d ↦ length m d / (2 * m.volume) / 2 / 4 / 4) i)) =
      weightedDensity (hallProduct samples j p) (fun d ↦ area m d / (512 * m.volume ^ 3)) := by
  apply density_ext
  intro i d
  simp only [hall_product_component, weighted_component, hallProduct, Int.cast_sub, Int.cast_mul,
    area]
  field_simp [m.volume_pos.ne']
  ring

private theorem decoded_words (m : Grid Site) (h : Axis → ℤ) (a : Cochain Site)
    (hh : ∀ d, (h d : ℝ) = length m d) :
    emfDensity m (fun i d ↦ volumeWord h * a i d) (emfDenominator h) =
      weightedDensity a (fun d ↦ area m d / (512 * m.volume ^ 3) / 4) := by
  apply density_ext
  intro i d
  simp only [emfDensity, edgeDensity, Pi.smul_apply, component_smul, component_vector,
    weighted_component, emfDenominator, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_volume m h hh]
  rw [volume_eq_length_area m d]
  field_simp [length_ne_zero m d, area_ne_zero m d]
  ring

/-- The full native edge numerator and denominator decode to the physical Hall
EMF evaluated at the midpoint of the supplied oriented face fluxes. -/
theorem emfNumerators_eq (m : Grid Site) (h : Axis → ℤ) (samples : Site → ℤ)
    (b₀ b₁ : Cochain Site) (hh : ∀ d, (h d : ℝ) = length m d) :
    emfDensity m (emfNumerators m.wraps h samples b₀ b₁) (emfDenominator h) =
      electricField m (fun i ↦ (samples i : ℝ))
        (NativeHallGuide.midpoint (faceDensity m b₀) (faceDensity m b₁)) := by
  rw [midpoint_words, electricField]
  simp only [current_words m h _ hh, pairing, LinearMap.comp_apply, gather_face_words, scatter_words,
    gather_edge_words]
  rw [cross_words, scatter_words]
  exact decoded_words m h (reducedEmfNumerators m.wraps h samples b₀ b₁) hh

/-- info: 'Mhd.NativeHelicityAssembly.emfNumerators_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emfNumerators_eq

end

end Mhd.NativeHelicityAssembly
