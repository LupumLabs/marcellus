import Max.Remeshing.RemeshingJumpEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Signed helicity under a fixed linear coarsening

A finite probe checks the quadratic reading on each registered mode and each distinct
pair sum. The conclusion covers their entire rational span, including dependent modes.
For a periodic shear the reading comes from the potential paired with the signed,
integrated curl. The chart is right-handed and the traversal follows increasing z,
including across the seam. The transverse area is one.
-/

namespace Max.MagneticHelicityCoarsening

open LinearMap (BilinForm)
open RemeshingJumpEnergy (transferDeficit transferDeficit_apply)
open scoped BigOperators

set_option autoImplicit false

section Certificate

variable {V W F : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup F] [Module ℚ F] {n : ℕ}

/-- Signed potential paired with the curl of a second potential. Its diagonal is helicity. -/
def potentialCurl (pair : V →ₗ[ℚ] F →ₗ[ℚ] ℚ) (curl : V →ₗ[ℚ] F) : BilinForm ℚ V :=
  pair.compl₂ curl

/-- Gauge independence requires every invisible potential to annihilate every exact flux
in the physical pairing. -/
theorem gauge_iff (pair : V →ₗ[ℚ] F →ₗ[ℚ] ℚ) (curl : V →ₗ[ℚ] F) :
    (∀ a g, curl g = 0 → potentialCurl pair curl (a+g) (a+g) = potentialCurl pair curl a a) ↔
      ∀ a g, curl g = 0 → pair g (curl a) = 0 := by
  constructor <;> intro h a g hg <;> simpa [potentialCurl, map_add, hg] using h a g hg

/-- Exact finite replay using the submitted forms, transfer and original mode vectors. -/
def check (fine : BilinForm ℚ V) (coarse : BilinForm ℚ W) (T : V →ₗ[ℚ] W) (mode : Fin n → V) : Bool :=
  let d := transferDeficit fine coarse T
  decide ((∀ i, d (mode i) (mode i) = 0) ∧
    ∀ i j, i < j → d (mode i + mode j) (mode i + mode j) = 0)

/-- The symmetric part of the signed transfer deficit is determined by these probes
on the entire registered span. Each input is tested after the actual linear transfer. -/
theorem check_iff (fine : BilinForm ℚ V) (coarse : BilinForm ℚ W) (T : V →ₗ[ℚ] W)
    (mode : Fin n → V) :
    check fine coarse T mode = true ↔
      ∀ x ∈ Submodule.span ℚ (Set.range mode), fine x x = coarse (T x) (T x) := by
  let d := transferDeficit fine coarse T
  change decide ((∀ i, d (mode i) (mode i) = 0) ∧
    ∀ i j, i < j → d (mode i+mode j) (mode i+mode j) = 0) = true ↔ _
  rw [decide_eq_true_eq]
  have physical (x : V) : d x x = 0 ↔ fine x x = coarse (T x) (T x) := by
    rw [show d x x = _ from transferDeficit_apply fine coarse T x x, sub_eq_zero]
  constructor
  · rintro ⟨diag, pairs⟩ x hx
    have off (i j) (hij : i < j) : d (mode i) (mode j) + d (mode j) (mode i) = 0 := by
      have h := pairs i j hij
      simp only [map_add, LinearMap.add_apply] at h
      linarith only [h, diag i, diag j]
    let polar : BilinForm ℚ V := d + d.flip
    have onModes (i j) : polar (mode i) (mode j) = 0 := by
      change d (mode i) (mode j) + d (mode j) (mode i) = 0
      rcases lt_trichotomy i j with h | rfl | h
      · exact off i j h
      · simp [diag]
      · rw [add_comm]
        exact off j i h
    have fixedMode (i) : polar (mode i) x = 0 := by
      apply LinearMap.eqOn_span (f := polar (mode i)) (g := 0) _ hx
      rintro _ ⟨j, rfl⟩
      exact onModes i j
    have self : polar.flip x x = 0 := by
      apply LinearMap.eqOn_span (f := polar.flip x) (g := 0) _ hx
      rintro _ ⟨i, rfl⟩
      exact fixedMode i
    change d x x + d x x = 0 at self
    exact (physical x).mp (by linarith)
  · intro h
    have mem (i) : mode i ∈ Submodule.span ℚ (Set.range mode) := Submodule.subset_span ⟨i,rfl⟩
    exact ⟨fun i => (physical _).mpr (h _ (mem i)), fun i j _ =>
      (physical _).mpr (h _ (Submodule.add_mem _ (mem i) (mem j)))⟩

variable {U : Type*} [AddCommGroup U] [Module ℚ U] {m : ℕ}

/-- After an accepted first transfer, the second check on its image modes gives exactly
the verdict for the composition. -/
theorem check_comp_iff {fine : BilinForm ℚ V} {middle : BilinForm ℚ W} (coarse : BilinForm ℚ U)
    {first : V →ₗ[ℚ] W} (next : W →ₗ[ℚ] U) {mode : Fin n → V}
    (accepted : check fine middle first mode = true) :
    check fine coarse (next.comp first) mode = true ↔
      check middle coarse next (first ∘ mode) = true := by
  rw [check_iff, check_iff, Set.range_comp, ← Submodule.map_span]
  have preserve := (check_iff fine middle first mode).mp accepted
  constructor
  · intro composed y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact (preserve x hx).symm.trans (composed x hx)
  · intro second x hx
    exact (preserve x hx).trans (second (first x) (Submodule.mem_map_of_mem hx))

/-- A previously accepted second check can be reused when its span contains every
image mode from the first transfer. -/
theorem check_comp {fine : BilinForm ℚ V} {middle : BilinForm ℚ W} {coarse : BilinForm ℚ U}
    {first : V →ₗ[ℚ] W} {next : W →ₗ[ℚ] U} {mode : Fin n → V} {targetMode : Fin m → W}
    (accepted : check fine middle first mode = true)
    (second : check middle coarse next targetMode = true)
    (covered : ∀ i, first (mode i) ∈ Submodule.span ℚ (Set.range targetMode)) :
    check fine coarse (next.comp first) mode = true := by
  apply (check_comp_iff coarse next accepted).mpr
  apply (check_iff middle coarse next _).mpr
  have inclusion : Submodule.span ℚ (Set.range (first ∘ mode)) ≤
      Submodule.span ℚ (Set.range targetMode) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact covered i
  intro x hx
  exact (check_iff middle coarse next targetMode).mp second x (inclusion hx)

end Certificate

namespace Shear

abbrev Point := ℚ × ℚ
abbrev Samples (n : ℕ) := Fin n → Point

/-- Signed integral of curl A=(-v',u',0) along a positive-z interval. -/
def flux (p q : Point) : Point := (p.2-q.2, q.1-p.1)

def segment (p q : Point) : ℚ := p.2*q.1 - p.1*q.2

/-- Real density along an affine segment with rational potential samples at its endpoints. -/
noncomputable def density (p q : Point) (h z : ℝ) : ℝ :=
  ((p.1 : ℝ) + (z/h)*(q.1-p.1)) * ((flux p q).1/h) +
  ((p.2 : ℝ) + (z/h)*(q.2-p.2)) * ((flux p q).2/h)

theorem segment_integral (p q : Point) {h : ℝ} (hh : 0 < h) :
    ∫ z in (0:ℝ)..h, density p q h z = (segment p q : ℝ) := by
  have same : density p q h = fun _ => (segment p q : ℝ)/h := by
    funext z
    unfold density flux segment
    push_cast
    field_simp
    ring
  rw [same, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

variable {n : ℕ}

private def xAt (i : Fin n) : Samples n →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.proj i)
private def yAt (i : Fin n) : Samples n →ₗ[ℚ] ℚ := (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.proj i)

/-- Each edge runs from its own node to its registered successor; a permutation closes
each loop, and each node stores a single shared sample across its incident edges. -/
def curl (next : Equiv.Perm (Fin n)) : Samples n →ₗ[ℚ] Samples n :=
  LinearMap.pi fun i => ((yAt i - yAt (next i)).prod (xAt (next i) - xAt i))

theorem curl_apply (next : Equiv.Perm (Fin n)) (A : Samples n) (i : Fin n) :
    curl next A i = flux (A i) (A (next i)) := rfl

/-- The exact affine potential mean on each segment pairs with its signed integrated flux. -/
def pairing (next : Equiv.Perm (Fin n)) : BilinForm ℚ (Samples n) :=
  ∑ i, (BilinForm.linMulLin ((1/2 : ℚ) • (xAt i + xAt (next i))) (xAt i) +
       BilinForm.linMulLin ((1/2 : ℚ) • (yAt i + yAt (next i))) (yAt i))

def form (next : Equiv.Perm (Fin n)) : BilinForm ℚ (Samples n) := potentialCurl (pairing next) (curl next)

/-- Original-coordinate integral for the periodic array. -/
theorem form_eq_segments (next : Equiv.Perm (Fin n)) (A : Samples n) :
    form next A A = ∑ i, segment (A i) (A (next i)) := by
  change pairing next A (curl next A) = _
  simp only [pairing, LinearMap.sum_apply, LinearMap.add_apply, BilinForm.linMulLin_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (1/2)*((A i).1+(A (next i)).1)*((A i).2-(A (next i)).2) +
    (1/2)*((A i).2+(A (next i)).2)*((A (next i)).1-(A i).1) = _
  unfold segment
  ring

private theorem translate_segment (p q g : Point) :
    segment (p+g) (q+g) = segment p q + (segment g q - segment g p) := by
  simp [segment]
  ring

/-- Every zero-curl gauge field is constant along each oriented loop. Its contribution
to helicity telescopes around the closed loop. -/
theorem gauge_invariance (next : Equiv.Perm (Fin n)) (A G : Samples n) (hg : curl next G = 0) :
    form next (A+G) (A+G) = form next A A := by
  have neighbor (i : Fin n) : G (next i) = G i := by
    have he := congrFun hg i
    change ((G i).2-(G (next i)).2, (G (next i)).1-(G i).1) = ((0,0):Point) at he
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.snd he)) (sub_eq_zero.mp (congrArg Prod.fst he)).symm
  rw [form_eq_segments, form_eq_segments]
  have localEq (i : Fin n) : segment ((A+G) i) ((A+G) (next i)) =
      segment (A i) (A (next i)) + (segment (G (next i)) (A (next i)) - segment (G i) (A i)) := by
    simp only [Pi.add_apply, neighbor, translate_segment]
  simp only [localEq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp next (fun i => segment (G i) (A i))]
  ring

end Shear
end Max.MagneticHelicityCoarsening
