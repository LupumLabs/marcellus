import Mhd.Helicity.HelicityCochainHomotopy
import Mhd.Hall.NativeHallGuide
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Helicity through restriction

On the exact fine space the native helicity is the diagonal of a symmetric form.
The kernel criterion concerns this instantaneous readout. A later Hall evolution
also uses the intervening EMF. A second result certifies a signed coarsening jump
from a primitive of the discarded field. On the six-layer unit strip a zero-period
test certifies that the anchored prefix really is a primitive. The rational curl,
wedge and energy evaluations agree with the shared real native stencil. Coarsening
to three layers with fixed history charges the negative sum of the block losses.
-/

namespace Mhd.HelicityRestriction

open LinearMap (BilinForm)

/-- Equality on fibers of a record, which can include nonlinear data such as energy. -/
def ConstantOnFibers {X C V : Type*} (record : X → C) (q : X → V) : Prop :=
  ∀ x y, record x = record y → q x = q y

/-- A scalar can be recovered on every attainable record exactly when it is constant on fibers. -/
theorem exists_readout_iff {X C V : Type*} (record : X → C) (q : X → V) :
    (∃ read : Set.range record → V, ∀ x, read ⟨record x, x, rfl⟩ = q x) ↔
      ConstantOnFibers record q := by
  constructor
  · rintro ⟨read, h⟩ x y heq
    rw [← h x, ← h y]
    exact congrArg read (Subtype.ext heq)
  · intro h
    refine ⟨fun c ↦ q (Classical.choose c.property), fun x ↦ ?_⟩
    exact h _ _ (Classical.choose_spec (show record x ∈ Set.range record from ⟨x, rfl⟩))

section Descent

variable {X C : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup C] [Module ℝ C]

/-- A symmetric quadratic readout together with a reference term and a fixed offset. -/
noncomputable def affineReadout (B : BilinForm ℝ X) (ell : X →ₗ[ℝ] ℝ) (offset : ℝ)
    (x : X) : ℝ := B x x + ell x + offset

private theorem affineReadout_add (B : BilinForm ℝ X) (hB : B.IsSymm)
    (ell : X →ₗ[ℝ] ℝ) (offset : ℝ) (x v : X) :
    affineReadout B ell offset (x + v) =
      affineReadout B ell offset x + 2 * B x v + B v v + ell v := by
  simp only [affineReadout, map_add, LinearMap.add_apply, hB.eq v x]
  ring

/-- The lost vectors must annihilate both the bilinear form and the linear reference term. -/
theorem affine_on_fibers_iff (R : X →ₗ[ℝ] C) (B : BilinForm ℝ X) (hB : B.IsSymm)
    (ell : X →ₗ[ℝ] ℝ) (offset : ℝ) :
    ConstantOnFibers R (affineReadout B ell offset) ↔
      LinearMap.ker R ≤ LinearMap.ker B ∧ LinearMap.ker R ≤ LinearMap.ker ell := by
  constructor
  · intro h
    have shift (v : X) (hv : R v = 0) (x : X) :
        2 * B x v + B v v + ell v = 0 := by
      have eq := h (x + v) x (by simp [hv])
      rw [affineReadout_add B hB] at eq
      linarith
    have radical : LinearMap.ker R ≤ LinearMap.ker B := by
      intro v hv
      change B v = 0
      ext x
      change B v x = 0
      rw [hB.eq v x]
      have hz := shift v hv 0
      simp only [map_zero, LinearMap.zero_apply, mul_zero, zero_add] at hz
      linarith [shift v hv x]
    refine ⟨radical, ?_⟩
    intro v hv
    have hvB : B v = 0 := radical hv
    simpa [hvB] using shift v hv 0
  · rintro ⟨hBker, hell⟩ x y hxy
    have hv : x - y ∈ LinearMap.ker R := by simp [LinearMap.mem_ker, hxy]
    have hvB : B (x - y) = 0 := hBker hv
    have hvell : ell (x - y) = 0 := hell hv
    calc
      affineReadout B ell offset x = affineReadout B ell offset (y + (x - y)) := by
        rw [add_sub_cancel]
      _ = affineReadout B ell offset y := by
        rw [affineReadout_add B hB, hB.eq y (x - y), hvB, hvell]
        simp

/-- Descent of the native quadratic is equivalent to inclusion in the radical. -/
theorem quadratic_on_fibers_iff (R : X →ₗ[ℝ] C) (B : BilinForm ℝ X) (hB : B.IsSymm) :
    ConstantOnFibers R (fun x ↦ B x x) ↔ LinearMap.ker R ≤ LinearMap.ker B := by
  have eq : affineReadout B 0 0 = fun x ↦ B x x := by ext; simp [affineReadout]
  simpa only [eq, LinearMap.ker_zero, le_top, and_true] using affine_on_fibers_iff R B hB 0 0

/-- Agreement with a specified coarse polynomial fixes its shifted linear term and
offset on the image of restriction. -/
theorem coarse_affine_agreement_iff (R : X →ₗ[ℝ] C) (B : BilinForm ℝ X) (hB : B.IsSymm)
    (A : BilinForm ℝ C) (hA : A.IsSymm) (ell : X →ₗ[ℝ] ℝ) (m : C →ₗ[ℝ] ℝ)
    (b c : ℝ) (d : C) :
    (∀ x, affineReadout B ell b x = affineReadout A m c (R x + d)) ↔
      (∀ x y, B x y = A (R x) (R y)) ∧
      (∀ x, ell x = m (R x) + 2 * A (R x) d) ∧ b = affineReadout A m c d := by
  constructor
  · intro h
    have hz : b = affineReadout A m c d := by simpa [affineReadout] using h 0
    have shifted (x : X) :
        B x x + ell x = A (R x) (R x) + m (R x) + 2 * A (R x) d := by
      have hx := h x
      rw [add_comm (R x) d, affineReadout_add A hA, hA.eq d (R x)] at hx
      unfold affineReadout at hx hz
      linarith
    have diagonal (x : X) : B x x = A (R x) (R x) := by
      have hn := shifted (-x)
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at hn
      linarith [shifted x]
    refine ⟨?_, fun x ↦ by linarith [diagonal x, shifted x], hz⟩
    intro x y
    have hp := diagonal (x + y)
    simp only [map_add, LinearMap.add_apply, hB.eq y x, hA.eq (R y) (R x)] at hp
    linarith [diagonal x, diagonal y]
  · rintro ⟨hform, hlinear, hoffset⟩ x
    rw [add_comm (R x) d, affineReadout_add A hA, hA.eq d (R x)]
    simp only [affineReadout, hform, hlinear, hoffset]
    ring

/-- A primitive for the loss turns the fine-minus-coarse defect into one signed
edge contraction. The coarse readout must agree on the prolongation image, and the
supplied pairing must represent the fine form on curls. -/
theorem primitive_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : X →ₗ[ℝ] C) (S : C →ₗ[ℝ] X) (D : E →ₗ[ℝ] X) (P : X →ₗ[ℝ] E)
    (B : BilinForm ℝ X) (hB : B.IsSymm) (qC : C → ℝ)
    (hS : ∀ c, qC c = B (S c) (S c))
    (hpair : ∀ a z, B (D a) z = inner ℝ a (P z))
    (x : X) (a : E) (ha : D a = x - S (R x)) :
    B x x - qC (R x) = inner ℝ a (P (x + S (R x))) ∧
      |B x x - qC (R x)| ≤ ‖a‖ * ‖P (x + S (R x))‖ := by
  have eq : B x x - qC (R x) = inner ℝ a (P (x + S (R x))) := by
    rw [← hpair, ha, hS, map_sub, LinearMap.sub_apply, map_add, map_add, hB.eq (S (R x)) x]
    ring
  exact ⟨eq, eq ▸ abs_real_inner_le_norm a _⟩

end Descent

/-- Two inputs with equal records force half their separation as a worst-case error. -/
theorem decoder_lower_bound {X C : Type*} (record : X → C) (q : X → ℝ) (decode : C → ℝ)
    {x y : X} (h : record x = record y) :
    |q x - q y| / 2 ≤ max |q x - decode (record x)| |q y - decode (record y)| := by
  rw [h]
  have ht := abs_sub_le (q x) (decode (record y)) (q y)
  rw [abs_sub_comm (decode _) (q y)] at ht
  linarith [le_max_left |q x - decode (record y)| |q y - decode (record y)|,
    le_max_right |q x - decode (record y)| |q y - decode (record y)|]

/-- A common enclosing interval must cover the full separation. -/
theorem interval_width {a b lo hi : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) :
    |a - b| ≤ hi - lo := by
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

namespace Axial

variable {I k : Type*} [Field k]

/-- The two transverse components on a periodic axial line of unit fine spacing. -/
abbrev Field₂ (I k : Type*) := I → k × k

/-- Positive axial forward incidence gives `B_x = -Δa_y` and `B_y = Δa_x`. -/
def curl (next : Equiv.Perm I) (a : Field₂ I k) (i : I) : k × k :=
  ((a i).2 - (a (next i)).2, (a (next i)).1 - (a i).1)

/-- The fine-cell contraction gathers the two nodal potential values to the face midpoint. -/
def cellPair (next : Equiv.Perm I) (a b : Field₂ I k) (i : I) : k :=
  (((a i).1 + (a (next i)).1) * (b i).1 + ((a i).2 + (a (next i)).2) * (b i).2) / 2

def wedge [Fintype I] (next : Equiv.Perm I) (a b : Field₂ I k) : k :=
  ∑ i, cellPair next a b i

/-- The antisymmetric part of the gathered pairing is a telescoping difference. -/
theorem wedge_curl_symm [Fintype I] [CharZero k] (next : Equiv.Perm I) (a p : Field₂ I k) :
    wedge next a (curl next p) = wedge next p (curl next a) := by
  let f (i : I) := (a i).2 * (p i).1 - (a i).1 * (p i).2
  have localEq (i : I) :
      cellPair next a (curl next p) i - cellPair next p (curl next a) i = f (next i) - f i := by
    dsimp [cellPair, curl, f]
    ring
  apply sub_eq_zero.mp
  simp only [wedge, ← Finset.sum_sub_distrib, localEq]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp next, sub_self]

/-- On exact face data a change of primitive with the same curl leaves the pairing invariant. -/
theorem wedge_primitive_independent [Fintype I] [CharZero k] (next : Equiv.Perm I)
    {a a' : Field₂ I k} (ha : curl next a = curl next a') (p : Field₂ I k) :
    wedge next a (curl next p) = wedge next a' (curl next p) := by
  rw [wedge_curl_symm next a p, ha, wedge_curl_symm next p a']

end Axial

namespace SixLayer

open Matrix Axial

abbrev Plane (n : ℕ) := Field₂ (Fin n) ℚ

def next : Equiv.Perm (Fin 6) := Equiv.addRight 1

/-- The primitive is anchored at node zero. A full turn closes for zero-period data. -/
def primitive (b : Plane 6) (i : Fin 6) : ℚ × ℚ :=
  (∑ j, if j < i then (b j).2 else 0, -(∑ j, if j < i then (b j).1 else 0))

def periods (b : Plane 6) : ℚ × ℚ := (∑ i, (b i).1, ∑ i, (b i).2)

private theorem prefix_step (f : Fin 6 → ℚ) (h : ∑ j, f j = 0) (i : Fin 6) :
    (∑ j, if j < next i then f j else 0) - (∑ j, if j < i then f j else 0) = f i := by
  let χ (t j : Fin 6) : ℚ := if j < t then 1 else 0
  have row : ∀ t j : Fin 6, χ (next t) j - χ t j =
      (if j = t then 1 else 0) - (if t = 5 then 1 else 0) := by decide +revert +kernel
  have weighted (t : Fin 6) : (∑ j, if j < t then f j else 0) = ∑ j, χ t j * f j := by
    simp [χ, ite_mul]
  calc
    _ = ∑ j, (χ (next i) j - χ i j) * f j := by
      rw [weighted, weighted]
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = f i := by
      by_cases hi : i = 5 <;> simp [row, sub_mul, Finset.sum_sub_distrib, ite_mul, hi, h]

theorem periods_curl (a : Plane 6) : periods (curl next a) = 0 := by
  simp [periods, curl, Finset.sum_sub_distrib, Equiv.sum_comp next (fun i ↦ (a i).1),
    Equiv.sum_comp next (fun i ↦ (a i).2)]

/-- The final wrap of the prefix closes exactly when both transverse periods vanish. -/
theorem curl_primitive_iff (b : Plane 6) : curl next (primitive b) = b ↔ periods b = 0 := by
  constructor
  · intro h
    rw [← h]
    exact periods_curl _
  · intro h
    have hx : ∑ j, (b j).1 = 0 := congrArg Prod.fst h
    have hy : ∑ j, (b j).2 = 0 := congrArg Prod.snd h
    funext i
    apply Prod.ext
    · simpa only [curl, primitive, neg_sub_neg] using prefix_step (fun j ↦ (b j).1) hx i
    · exact prefix_step (fun j ↦ (b j).2) hy i

/-- Purely transverse strip fields with a periodic primitive. -/
abbrev ExactPlane := {b : Plane 6 // periods b = 0}

def helicity (b : ExactPlane) : ℚ := wedge next (primitive b.val) b.val

theorem nonzero_period_obstruction :
    let b : Plane 6 := ![(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]
    periods b = (1, 1) ∧ ¬ ∃ a : Plane 6, curl next a = b := by
  intro b
  have hp : periods b = (1, 1) := by decide +revert +kernel
  refine ⟨hp, ?_⟩
  rintro ⟨a, ha⟩
  have hz := periods_curl a
  rw [ha, hp] at hz
  norm_num at hz

def normSq (b : Plane 6) : ℚ := ∑ i, ((b i).1 ^ 2 + (b i).2 ^ 2)

/-- Restrict transverse face densities by averaging both fine faces in the coarse strip. -/
def restrict (b : Plane 6) (j : Fin 3) : ℚ × ℚ :=
  (1 / 2 : ℚ) • (b ⟨2 * j.val, by omega⟩ + b ⟨2 * j.val + 1, by omega⟩)

def prolong (c : Plane 3) (i : Fin 6) : ℚ × ℚ := c ⟨i.val / 2, by omega⟩

def lost : Plane 6 := ![(1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

def retained : Plane 6 := ![(0, 1), (0, 1), (0, -1), (0, -1), (0, 0), (0, 0)]

/-- The two cancelling fine fluxes see distinct retained-potential midpoints. -/
theorem retained_samples :
    primitive retained = ![(0, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0)] ∧
    restrict retained = ![(0, 1), (0, -1), (0, 0)] ∧
    cellPair next (primitive retained) lost 0 = 1 / 2 ∧
    cellPair next (primitive retained) lost 1 = -(3 / 2) := by
  decide +kernel

/-- Both curls use the periodic seam. Only the retained polarization is in the
reconstruction image. Its potential samples the two lost faces at different heights. -/
theorem oriented_cross :
    curl next (primitive lost) = lost ∧ curl next (primitive retained) = retained ∧
    restrict lost = 0 ∧ prolong (restrict retained) = retained ∧
    helicity ⟨lost, by decide +kernel⟩ = 0 ∧ helicity ⟨retained, by decide +kernel⟩ = 0 ∧
    wedge next (primitive retained) lost = -1 ∧ wedge next (primitive lost) retained = -1 := by
  decide +kernel

/-- The record includes both fine transverse periods and the fine magnetic norm squared.
The normal period and divergence are zero for these purely transverse axial fields. -/
def record (b : Plane 6) := (restrict b, periods b, normSq b)

private theorem rational_witness :
    record (retained + lost) = (restrict retained, (0, 0), 6) ∧
    record (retained - lost) = (restrict retained, (0, 0), 6) ∧
    helicity ⟨retained + lost, by decide +kernel⟩ = -2 ∧
    helicity ⟨retained - lost, by decide +kernel⟩ = 2 := by
  decide +kernel

open HallAdjoint.Periodic (Wraps Field)

private def wrap : Wraps (Fin 6) where
  x := Equiv.refl _
  y := Equiv.refl _
  z := next
  xy := Commute.refl _
  xz := Commute.one_left _
  yz := Commute.one_left _

/-- One cell in each transverse direction and six unit-height axial layers. -/
def grid : NativeHallGuide.Grid (Fin 6) where
  wraps := wrap
  spacing := (1, 1, 1)
  spacing_pos := by norm_num

noncomputable def realizePair (p : ℚ × ℚ) : HallAdjoint.Triple := (p.1, p.2, 0)

noncomputable def realize {n : ℕ} (a : Plane n) : NativeHallGuide.Density (Fin n) :=
  fun i ↦ realizePair (a i)

theorem curl_realize (a : Plane 6) :
    NativeHallGuide.curl grid (realize a) = realize (curl next a) := by
  funext i
  simp [NativeHallGuide.curl, grid, wrap, curl, Field.ofComponents, Field.x, Field.y, Field.z,
    realize, realizePair]

theorem wedge_realize (a b : Plane 6) :
    NativeHallGuide.wedge grid (realize a) (realize b) = ((wedge next a b : ℚ) : ℝ) := by
  simp [NativeHallGuide.wedge, NativeHallGuide.metricPair, NativeHallGuide.Grid.volume,
    NativeHallGuide.gatherEdges, NativeHallGuide.gatherFaces, grid, wrap, Module.End.mul_apply,
    HallAdjoint.Periodic.pair, HallAdjoint.dot, Field.ofComponents, Field.x, Field.y, Field.z,
    realize, realizePair, wedge, cellPair]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem curl_realize_primitive (b : ExactPlane) :
    NativeHallGuide.curl grid (realize (primitive b.val)) = realize b.val := by
  rw [curl_realize, (curl_primitive_iff b.val).mpr b.property]

theorem helicity_realize (b : ExactPlane) :
    NativeHallGuide.helicity grid (realize (primitive b.val)) = (helicity b : ℝ) := by
  rw [NativeHallGuide.helicity, curl_realize_primitive, wedge_realize]
  rfl

/-- Any shared native periodic primitive of the admitted field has the same readout. -/
theorem helicity_of_native_curl (b : ExactPlane) (a : NativeHallGuide.Density (Fin 6))
    (ha : NativeHallGuide.curl grid a = realize b.val) :
    NativeHallGuide.helicity grid a = (helicity b : ℝ) :=
  (NativeHallGuide.helicity_gauge_invariant grid a _ (ha.trans (curl_realize_primitive b).symm)).trans
    (helicity_realize b)

/-- The two transverse densities average on a coarse strip. Its normal density
is read on the inherited axial cut. -/
noncomputable def restrictDensity (b : NativeHallGuide.Density (Fin 6)) (j : Fin 3) :
    HallAdjoint.Triple :=
  let i : Fin 6 := ⟨2 * j.val, by omega⟩
  let i' : Fin 6 := ⟨2 * j.val + 1, by omega⟩
  (((b i).1 + (b i').1) / 2, ((b i).2.1 + (b i').2.1) / 2, (b i).2.2)

/-- All retained native face densities, the three fine cut fluxes, and the
fine native magnetic energy. The axial cut passes through node zero. -/
noncomputable def nativeRecord (b : NativeHallGuide.Density (Fin 6)) :=
  (restrictDensity b, (∑ i, (b i).1, ∑ i, (b i).2.1, (b 0).2.2),
    NativeHallGuide.energy grid b)

theorem nativeRecord_realize (b : Plane 6) :
    nativeRecord (realize b) = (realize (restrict b), realizePair (periods b), (normSq b : ℝ) / 2) := by
  have hr : restrictDensity (realize b) = realize (restrict b) := by
    funext j
    simp [restrictDensity, restrict, realize, realizePair]
    constructor <;> ring
  simp [nativeRecord, hr, NativeHallGuide.energy, NativeHallGuide.metricPair,
    NativeHallGuide.Grid.volume, grid, HallAdjoint.Periodic.pair, HallAdjoint.dot,
    realize, realizePair, periods, normSq, sq]

/-- The shared periodic curl realizes the two fine fields. Their native records,
including magnetic energy three, coincide despite opposite native helicity. -/
theorem opposite_helicities :
    let aPlus := realize (primitive (retained + lost))
    let aMinus := realize (primitive (retained - lost))
    NativeHallGuide.curl grid aPlus = realize (retained + lost) ∧
    NativeHallGuide.curl grid aMinus = realize (retained - lost) ∧
    nativeRecord (NativeHallGuide.curl grid aPlus) = (realize (restrict retained), (0, 0, 0), 3) ∧
    nativeRecord (NativeHallGuide.curl grid aMinus) = (realize (restrict retained), (0, 0, 0), 3) ∧
    NativeHallGuide.helicity grid aPlus = -2 ∧ NativeHallGuide.helicity grid aMinus = 2 := by
  intro aPlus aMinus
  obtain ⟨rPlus, rMinus, qPlus, qMinus⟩ := rational_witness
  have hp := curl_realize_primitive ⟨retained + lost, by decide +kernel⟩
  have hm := curl_realize_primitive ⟨retained - lost, by decide +kernel⟩
  have record_of (b : Plane 6) (h : record b = (restrict retained, (0, 0), 6)) :
      nativeRecord (realize b) = (realize (restrict retained), (0, 0, 0), 3) := by
    have h' := congrArg (fun c : Plane 3 × (ℚ × ℚ) × ℚ ↦
      (realize c.1, realizePair c.2.1, (c.2.2 : ℝ) / 2)) h
    rw [nativeRecord_realize]
    norm_num [record, realizePair] at h' ⊢
    exact h'
  refine ⟨hp, hm, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    exact record_of _ rPlus
  · rw [hm]
    exact record_of _ rMinus
  · calc
      _ = _ := helicity_realize ⟨retained + lost, by decide +kernel⟩
      _ = -2 := by norm_num [qPlus]
  · calc
      _ = _ := helicity_realize ⟨retained - lost, by decide +kernel⟩
      _ = 2 := by norm_num [qMinus]

/-- Even with topology and energy supplied, any real decoder misses one input by at least two. -/
theorem energy_decoder_lower_bound
    (decode : (NativeHallGuide.Density (Fin 3) × HallAdjoint.Triple × ℝ) → ℝ) :
    let aPlus := realize (primitive (retained + lost))
    let aMinus := realize (primitive (retained - lost))
    2 ≤ max |NativeHallGuide.helicity grid aPlus - decode (nativeRecord (NativeHallGuide.curl grid aPlus))|
      |NativeHallGuide.helicity grid aMinus - decode (nativeRecord (NativeHallGuide.curl grid aMinus))| := by
  intro aPlus aMinus
  obtain ⟨_, _, hplus, hminus, qplus, qminus⟩ := opposite_helicities
  calc
    (2 : ℝ) = |NativeHallGuide.helicity grid aPlus - NativeHallGuide.helicity grid aMinus| / 2 := by
      norm_num [aPlus, aMinus, qplus, qminus]
    _ ≤ _ := decoder_lower_bound (fun a ↦ nativeRecord (NativeHallGuide.curl grid a))
      (NativeHallGuide.helicity grid) decode (hplus.trans hminus.symm)

section Coarsening

open HelicityCochainHomotopy (blockPair difference edgeMean)

private def stripGrid {I : Type*} (step : Equiv.Perm I) (h : ℝ) (hh : 0 < h) :
    NativeHallGuide.Grid I where
  wraps := ⟨Equiv.refl _, Equiv.refl _, step, Commute.refl _,
    Commute.one_left _, Commute.one_left _⟩
  spacing := (1, 1, h)
  spacing_pos := ⟨zero_lt_one, zero_lt_one, hh⟩

private def coarseNext : Equiv.Perm (Fin 3) := Equiv.addRight 1

/-- The three coarse layers have axial spacing two and unit transverse spacing. -/
def coarseGrid : NativeHallGuide.Grid (Fin 3) := stripGrid coarseNext 2 (by norm_num)

/-- Fine node at a local offset from an inherited vertex. In block two the
offsets zero, one and two are nodes four, five and zero. -/
def blockNode (j : Fin 3) (k : ℕ) : Fin 6 := Fin.ofNat 6 (2 * j.val + k)

private theorem block_steps : ∀ j, next (blockNode j 0) = blockNode j 1 ∧
    next (blockNode j 1) = blockNode j 2 := by decide +kernel

private theorem next_inherited : ∀ j, blockNode (coarseNext j) 0 = blockNode j 2 := by
  decide +kernel

/-- Restrict the transverse edge densities at inherited nodes and average the
axial edge density over the two fine segments of the coarse edge. -/
noncomputable def restrictPotential (a : NativeHallGuide.Density (Fin 6)) (j : Fin 3) :
    HallAdjoint.Triple :=
  let u := a (blockNode j 0)
  (u.1, u.2.1, (u.2.2 + (a (blockNode j 1)).2.2) / 2)

private theorem strip_curl {I : Type*} (s : Equiv.Perm I) (h : ℝ) (hh : 0 < h)
    (a : NativeHallGuide.Density I) (i : I) :
    NativeHallGuide.curl (stripGrid s h hh) a i =
      (((a i).2.1 - (a (s i)).2.1) / h, ((a (s i)).1 - (a i).1) / h, 0) := by
  simp [NativeHallGuide.curl, stripGrid, Field.ofComponents, Field.x, Field.y, Field.z]
  constructor <;> ring

theorem curl_restrictPotential (a : NativeHallGuide.Density (Fin 6)) :
    NativeHallGuide.curl coarseGrid (restrictPotential a) =
      restrictDensity (NativeHallGuide.curl grid a) := by
  have index : ∀ j : Fin 3, blockNode j 0 = ⟨2 * j.val, by omega⟩ ∧
      blockNode j 1 = ⟨2 * j.val + 1, by omega⟩ := by decide +kernel
  funext j
  change NativeHallGuide.curl (stripGrid coarseNext 2 (by norm_num)) (restrictPotential a) j =
    restrictDensity (NativeHallGuide.curl (stripGrid next 1 zero_lt_one) a) j
  rw [strip_curl]
  simp only [restrictDensity, ← (index j).1, ← (index j).2, strip_curl, restrictPotential,
    next_inherited, (block_steps j).1, (block_steps j).2, div_one, Prod.mk.injEq, and_true]
  constructor <;> ring

private noncomputable def orientedEdge (u v : HallAdjoint.Triple) : ℝ :=
  u.2.1 * v.1 - u.1 * v.2.1

/-- The volume in the native wedge cancels the axial spacing in its curl. -/
private theorem strip_helicity {I : Type*} [Fintype I] (s : Equiv.Perm I) (h : ℝ)
    (hh : 0 < h) (a : NativeHallGuide.Density I) :
    NativeHallGuide.helicity (stripGrid s h hh) a = ∑ i, orientedEdge (a i) (a (s i)) := by
  have hc := funext (strip_curl s h hh a)
  rw [NativeHallGuide.helicity, hc]
  simp [NativeHallGuide.wedge, NativeHallGuide.metricPair, NativeHallGuide.Grid.volume,
    NativeHallGuide.gatherEdges, NativeHallGuide.gatherFaces, stripGrid, Module.End.mul_apply,
    HallAdjoint.Periodic.pair, HallAdjoint.dot, Field.ofComponents, Field.x, Field.y, Field.z,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold orientedEdge
  field_simp
  ring

/-- The measured fine-minus-coarse block contribution uses the fine midpoint
quadrature and the two restricted curl densities from those same layers. -/
noncomputable def blockLoss (a : NativeHallGuide.Density (Fin 6)) (j : Fin 3) : ℝ :=
  let ax (k : ℕ) := (a (blockNode j k)).1
  let ay (k : ℕ) := (a (blockNode j k)).2.1
  blockPair 1 2 ax (fun i ↦ -difference 1 ay i) + blockPair 1 2 ay (difference 1 ax) -
    2 * (((ax 0 + ax 2) / 2) * edgeMean 2 (fun i ↦ -difference 1 ay i) +
      ((ay 0 + ay 2) / 2) * edgeMean 2 (difference 1 ax))

private theorem blockLoss_eq_polygon (a : NativeHallGuide.Density (Fin 6)) (j : Fin 3) :
    blockLoss a j =
      orientedEdge (a (blockNode j 0)) (a (blockNode j 1)) +
      orientedEdge (a (blockNode j 1)) (a (blockNode j 2)) -
      orientedEdge (a (blockNode j 0)) (a (blockNode j 2)) := by
  have hj := HelicityCochainHomotopy.axial_block_jump (d := 1) (r := 2) (by norm_num) (by decide)
      (fun k ↦ (a (blockNode j k)).1) (fun k ↦ (a (blockNode j k)).2.1)
  simp [blockLoss, orientedEdge, Finset.sum_range_succ] at hj ⊢
  linarith only [hj]

private theorem sum_three_blocks (f : Fin 6 → ℝ) :
    (∑ i, f i) = ∑ j : Fin 3, (f (blockNode j 0) + f (blockNode j 1)) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) =
    (f 0 + f 1) + ((f 2 + f 3) + (f 4 + f 5))
  ring

/-- The actual coarse-minus-fine native helicity jump is the negative sum of
the three fine-minus-coarse block losses. Restriction commutes with the native
curl at every coarse layer, including the final block across the seam. -/
theorem periodic_coarsening (a : NativeHallGuide.Density (Fin 6)) :
    NativeHallGuide.curl coarseGrid (restrictPotential a) =
        restrictDensity (NativeHallGuide.curl grid a) ∧
      NativeHallGuide.helicity coarseGrid (restrictPotential a) - NativeHallGuide.helicity grid a =
        -(∑ j : Fin 3, blockLoss a j) := by
  refine ⟨curl_restrictPotential a, ?_⟩
  change NativeHallGuide.helicity (stripGrid coarseNext 2 (by norm_num)) (restrictPotential a) -
    NativeHallGuide.helicity (stripGrid next 1 zero_lt_one) a = _
  rw [strip_helicity, strip_helicity, sum_three_blocks, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [blockLoss_eq_polygon, (block_steps j).1, (block_steps j).2]
  simp only [orientedEdge, restrictPotential, next_inherited]
  ring

/-- Keeping the same accumulated EMF history charges the signed remap jump
exactly once to the anchored ledger. -/
theorem anchored_periodic_coarsening (a : NativeHallGuide.Density (Fin 6)) (s : ℝ) :
    NativeHallGuide.anchored coarseGrid (restrictPotential a) s - NativeHallGuide.anchored grid a s =
      -(∑ j : Fin 3, blockLoss a j) := by
  rw [NativeHallGuide.anchored_remap_jump]
  exact (periodic_coarsening a).2

end Coarsening

end SixLayer

/-- info: 'Mhd.HelicityRestriction.exists_readout_iff' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_readout_iff

/-- info: 'Mhd.HelicityRestriction.affine_on_fibers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine_on_fibers_iff

/-- info: 'Mhd.HelicityRestriction.quadratic_on_fibers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_on_fibers_iff

/-- info: 'Mhd.HelicityRestriction.coarse_affine_agreement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_affine_agreement_iff

/-- info: 'Mhd.HelicityRestriction.primitive_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_defect

/-- info: 'Mhd.HelicityRestriction.decoder_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoder_lower_bound

/-- info: 'Mhd.HelicityRestriction.Axial.wedge_curl_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Axial.wedge_curl_symm

/-- info: 'Mhd.HelicityRestriction.Axial.wedge_primitive_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Axial.wedge_primitive_independent

/-- info: 'Mhd.HelicityRestriction.SixLayer.curl_primitive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.curl_primitive_iff

/-- info: 'Mhd.HelicityRestriction.SixLayer.nonzero_period_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.nonzero_period_obstruction

/-- info: 'Mhd.HelicityRestriction.SixLayer.curl_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.curl_realize

/-- info: 'Mhd.HelicityRestriction.SixLayer.wedge_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.wedge_realize

/-- info: 'Mhd.HelicityRestriction.SixLayer.helicity_of_native_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.helicity_of_native_curl

/-- info: 'Mhd.HelicityRestriction.SixLayer.nativeRecord_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.nativeRecord_realize

/-- info: 'Mhd.HelicityRestriction.SixLayer.retained_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.retained_samples

/-- info: 'Mhd.HelicityRestriction.SixLayer.oriented_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.oriented_cross

/-- info: 'Mhd.HelicityRestriction.SixLayer.opposite_helicities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.opposite_helicities

/-- info: 'Mhd.HelicityRestriction.SixLayer.energy_decoder_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.energy_decoder_lower_bound

/-- info: 'Mhd.HelicityRestriction.SixLayer.curl_restrictPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.curl_restrictPotential

/-- info: 'Mhd.HelicityRestriction.SixLayer.periodic_coarsening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.periodic_coarsening

/-- info: 'Mhd.HelicityRestriction.SixLayer.anchored_periodic_coarsening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SixLayer.anchored_periodic_coarsening

end Mhd.HelicityRestriction
