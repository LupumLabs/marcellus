import Mhd.Helicity.HelicityRestriction

/-!
# Terminal helicity from native face observations

An exact linear record for the native quadratic helicity must determine the
paired curl on periodic edge potentials. On a rectangular dyadic grid,
transverse four-face patches at all fine anchors supply this information by
a further normal average.
-/

namespace Mhd.TerminalHelicityObservation

noncomputable section

open Mhd.NativeHallGuide
open Mhd.HallAdjoint (Triple dot)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.HelicityRestriction (ConstantOnFibers)
open scoped BigOperators

variable {Site : Type*}

/-- The native pairing applied to the exact magnetic field of a potential. -/
def pairedCurl (m : Grid Site) : Density Site →ₗ[ℝ] Density Site :=
  (pairing m).comp (curl m)

private theorem dot_add_left (u v w : Triple) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem dot_smul_left (c : ℝ) (u v : Triple) : dot (c • u) v = c * dot u v := by
  simp [dot, smul_eq_mul]
  ring

private theorem dot_symm (u v : Triple) : dot u v = dot v u := by simp [dot, mul_comm]

section Finite

variable [Fintype Site]

private theorem metric_symm (m : Grid Site) (a b : Density Site) :
    metricPair m a b = metricPair m b a := by
  simp only [metricPair, HallAdjoint.Periodic.pair, dot_symm]

private theorem metric_add (m : Grid Site) (a b c : Density Site) :
    metricPair m (a + b) c = metricPair m a c + metricPair m b c := by
  simp [metricPair, HallAdjoint.Periodic.pair, dot_add_left, Finset.sum_add_distrib, mul_add]

private theorem metric_smul (m : Grid Site) (c : ℝ) (a b : Density Site) :
    metricPair m (c • a) b = c * metricPair m a b := by
  simp only [metricPair, HallAdjoint.Periodic.pair, Pi.smul_apply, dot_smul_left, ← Finset.mul_sum]
  ring

private def metricForm (m : Grid Site) : LinearMap.BilinForm ℝ (Density Site) :=
  LinearMap.mk₂ ℝ (metricPair m) (metric_add m) (metric_smul m)
    (fun a b c ↦ by rw [metric_symm, metric_add, metric_symm m b a, metric_symm m c a])
    (fun c a b ↦ by rw [metric_symm, metric_smul, metric_symm m b a]; rfl)

private def helicityForm (m : Grid Site) : LinearMap.BilinForm ℝ (Density Site) :=
  (metricForm m).compl₂ (pairedCurl m)

private theorem helicityForm_apply (m : Grid Site) (a b : Density Site) :
    helicityForm m a b = wedge m a (curl m b) := (wedge_eq_edgePair m a (curl m b)).symm

private theorem helicityForm_symm (m : Grid Site) : (helicityForm m).IsSymm := by
  constructor
  intro a b
  simp only [helicityForm_apply, wedge_curl_symmetric m a b]

private theorem metric_self_eq_zero (m : Grid Site) (u : Density Site)
    (h : metricPair m u u = 0) : u = 0 := by
  have hs : ∑ q, dot (u q) (u q) = 0 := (mul_eq_zero.mp h).resolve_left m.volume_pos.ne'
  have hn (q : Site) : 0 ≤ dot (u q) (u q) := by
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  funext q
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hs q (Finset.mem_univ q)
  unfold dot at hz
  apply Prod.ext
  · change (u q).1 = 0
    nlinarith [sq_nonneg (u q).2.1, sq_nonneg (u q).2.2, sq_nonneg (u q).1]
  · apply Prod.ext <;> change _ = (0 : ℝ) <;>
      nlinarith [sq_nonneg (u q).1, sq_nonneg (u q).2.1, sq_nonneg (u q).2.2]

private theorem helicityForm_ker (m : Grid Site) :
    LinearMap.ker (helicityForm m) = LinearMap.ker (pairedCurl m) := by
  ext a
  constructor
  · intro ha
    have hz : helicityForm m a = 0 := ha
    apply metric_self_eq_zero
    change helicityForm m (pairedCurl m a) a = 0
    rw [(helicityForm_symm m).eq, hz, LinearMap.zero_apply]
  · intro ha
    have hz : pairedCurl m a = 0 := ha
    change helicityForm m a = 0
    ext b
    rw [(helicityForm_symm m).eq a b]
    change metricForm m b (pairedCurl m a) = 0
    rw [hz, map_zero]

/-- Among linear observations of potentials, exactly the records that retain the
paired curl determine the native helicity, even with an arbitrary nonlinear decoder. -/
theorem linear_record_iff {C : Type*} [AddCommGroup C] [Module ℝ C] (m : Grid Site)
    (R : Density Site →ₗ[ℝ] C) :
    ConstantOnFibers R (helicity m) ↔ LinearMap.ker R ≤ LinearMap.ker (pairedCurl m) := by
  have h : (fun a ↦ helicityForm m a a) = helicity m := by
    funext a
    exact helicityForm_apply m a a
  rw [← h, ← helicityForm_ker]
  exact HelicityRestriction.quadratic_on_fibers_iff R (helicityForm m) (helicityForm_symm m)

/-- For linear measurements on face fields, only invisible *exact* face modes
have to be annihilated by the pairing. No harmonic face mode is assumed
to admit a periodic potential. -/
theorem linear_face_record_iff {C : Type*} [AddCommGroup C] [Module ℝ C] (m : Grid Site)
    (R : Density Site →ₗ[ℝ] C) :
    ConstantOnFibers (R.comp (curl m)) (helicity m) ↔
      ∀ b ∈ LinearMap.range (curl m), R b = 0 → pairing m b = 0 := by
  rw [linear_record_iff]
  constructor
  · rintro h _ ⟨a, rfl⟩ ha
    exact h (show a ∈ LinearMap.ker (R.comp (curl m)) from ha)
  · intro h a ha
    exact h (curl m a) ⟨a, rfl⟩ ha

/-- Paired-curl equality suffices at an endpoint independently of its representative
potential. The observation can be applied to the magnetic field directly. -/
theorem helicity_eq_of_pairedCurl_eq (m : Grid Site) {a b : Density Site}
    (h : pairedCurl m a = pairedCurl m b) : helicity m a = helicity m b :=
  ((linear_record_iff m (pairedCurl m)).mpr le_rfl) a b h

end Finite

/-- Apply the supplied grid's transverse gather to face densities. Cartesian
wraps give the four parallel fine faces of a dyadic coarse face. Each offset
contributes even when the wraps identify sites. -/
def facePatches (m : Grid Site) : Density Site →ₗ[ℝ] Density Site := gatherEdges m

/-- Density mean over the four transverse offsets, with periodic multiplicity. -/
def faceMean (s t : Equiv.Perm Site) (f : Site → ℝ) (q : Site) : ℝ :=
  (f q + f (s q) + f (t q) + f (t (s q))) / 4

/-- The transverse indices and normalization of each observed face patch. -/
theorem facePatches_apply (m : Grid Site) (b : Density Site) (q : Site) :
    facePatches m b q = (faceMean m.wraps.y m.wraps.z b.x q,
      faceMean m.wraps.z m.wraps.x b.y q, faceMean m.wraps.x m.wraps.y b.z q) := by
  simp [facePatches, gatherEdges, Module.End.mul_apply, Field.ofComponents, faceMean, Prod.ext_iff]
  (repeat' apply And.intro) <;> ring

/-- Reindex each component by its two inverse transverse wraps. On a
Cartesian grid this places the patch at its upper transverse corner. -/
def atUpperCorner (m : Grid Site) (p : Density Site) (q : Site) : Triple :=
  ((p (m.wraps.y.symm (m.wraps.z.symm q))).1,
   (p (m.wraps.z.symm (m.wraps.x.symm q))).2.1,
   (p (m.wraps.x.symm (m.wraps.y.symm q))).2.2)

private theorem reversePatch {s t : Equiv.Perm Site} (h : Commute s t) (f : Site → ℝ) (q : Site) :
    forwardAverage t.symm (forwardAverage s.symm f) q =
      forwardAverage s (forwardAverage t f) (s.symm (t.symm q)) := by
  have heq : t (s.symm (t.symm q)) = s.symm q := by
    have hc : t (s.symm (t.symm q)) = s.symm (t (t.symm q)) :=
      DFunLike.congr_fun h.symm.inv_right.eq (t.symm q)
    simpa using hc
  simp only [forwardAverage_apply, Equiv.apply_symm_apply, heq]
  ring

private theorem scatter_eq_patches (m : Grid Site) (b : Density Site) :
    scatter m b = atUpperCorner m (facePatches m b) := by
  funext q
  exact Prod.ext (reversePatch m.wraps.yz b.x q)
    (Prod.ext (reversePatch m.wraps.xz.symm b.y q) (reversePatch m.wraps.xy b.z q))

private theorem swapAverage {s t : Equiv.Perm Site} (h : Commute s t) (f : Site → ℝ) :
    forwardAverage s (forwardAverage t f) = forwardAverage t (forwardAverage s f) := by
  funext q
  have heq : s (t q) = t (s q) := DFunLike.congr_fun h.eq q
  simp only [forwardAverage_apply, heq]
  ring

private theorem normalAverage {s t r : Equiv.Perm Site} (hs : Commute s r) (ht : Commute t r)
    (f : Site → ℝ) : forwardAverage s (forwardAverage t (forwardAverage r f)) =
      forwardAverage r (forwardAverage s (forwardAverage t f)) := by
  rw [swapAverage ht, swapAverage hs]

/-- Recover the native paired field by reindexing the supplied transverse
gather samples and taking one normal mean. This holds for any fine face data. -/
theorem pairing_from_facePatches (m : Grid Site) (b : Density Site) :
    pairing m b = gatherFaces m (atUpperCorner m (facePatches m b)) := by
  rw [← scatter_eq_patches]
  funext q
  exact Prod.ext (congrFun (normalAverage m.wraps.xz.symm.inv_left m.wraps.xy.symm.inv_left b.x) q)
    (Prod.ext (congrFun (normalAverage m.wraps.xy.inv_left m.wraps.yz.symm.inv_left b.y) q)
      (congrFun (normalAverage m.wraps.yz.inv_left m.wraps.xz.inv_left b.z) q))

/-- The endpoint helicity of any exact curl factors through the translated
patch data even when the patches fail to identify the entire fine field. -/
theorem helicity_eq_of_facePatches_eq [Fintype Site] (m : Grid Site) {a b : Density Site}
    (h : facePatches m (curl m a) = facePatches m (curl m b)) : helicity m a = helicity m b := by
  apply helicity_eq_of_pairedCurl_eq
  change pairing m (curl m a) = pairing m (curl m b)
  rw [pairing_from_facePatches, pairing_from_facePatches, h]

abbrev Box (nx ny nz : ℕ) := Fin nx × Fin ny × Fin nz

/-- Fine lower anchor of a coarse face for a given parity of the translated mesh. -/
def fineAnchor {n : ℕ} (c : Fin n) (e : Fin 2) : Fin (2 * n) :=
  ⟨2 * c.val + e.val, by omega⟩

private theorem fineAnchor_surjective {n : ℕ} (q : Fin (2 * n)) :
    ∃ (c : Fin n) (e : Fin 2), fineAnchor c e = q := by
  refine ⟨⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩, Fin.ext ?_⟩
  change 2 * (q.val / 2) + q.val % 2 = q.val
  omega

/-- Sample the supplied wrap stencil at anchors grouped by their eight
parities. With Cartesian wraps, these are the eight translated dyadic
coarse-face records. -/
def translatedCuts {nx ny nz : ℕ} (m : Grid (Box (2 * nx) (2 * ny) (2 * nz)))
    (b : Density (Box (2 * nx) (2 * ny) (2 * nz))) (origin : Box 2 2 2)
    (c : Box nx ny nz) : Triple :=
  facePatches m b (fineAnchor c.1 origin.1, fineAnchor c.2.1 origin.2.1,
    fineAnchor c.2.2 origin.2.2)

/-- Sampling all parity origins recovers all translated face patches. -/
theorem translatedCuts_eq_iff {nx ny nz : ℕ} (m : Grid (Box (2 * nx) (2 * ny) (2 * nz)))
    (u v : Density (Box (2 * nx) (2 * ny) (2 * nz))) :
    translatedCuts m u = translatedCuts m v ↔ facePatches m u = facePatches m v := by
  constructor
  · intro h
    funext q
    obtain ⟨x, y, z⟩ := q
    obtain ⟨i, ei, rfl⟩ := fineAnchor_surjective x
    obtain ⟨j, ej, rfl⟩ := fineAnchor_surjective y
    obtain ⟨k, ek, rfl⟩ := fineAnchor_surjective z
    exact congrFun (congrFun h (ei, ej, ek)) (i, j, k)
  · intro h
    funext e c
    simp only [translatedCuts, h]

/-- Native Cartesian periodic geometry at any positive physical spacings. -/
def boxGrid (nx ny nz : ℕ) (d : Triple) (hd : 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2) :
    Grid (Box nx ny nz) where
  wraps := HallAdjoint.Periodic.cartesian nx ny nz
  spacing := d
  spacing_pos := hd

/-- On even rectangular boxes with Cartesian periodic wraps, the records of
the eight translated coarse meshes determine exact fine terminal helicity. -/
theorem helicity_eq_of_translatedCuts_eq {nx ny nz : ℕ}
    (d : Triple) (hd : 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2)
    (a b : Density (Box (2 * nx) (2 * ny) (2 * nz))) :
    let m := boxGrid (2 * nx) (2 * ny) (2 * nz) d hd
    translatedCuts m (curl m a) = translatedCuts m (curl m b) → helicity m a = helicity m b := by
  intro m h
  exact helicity_eq_of_facePatches_eq m ((translatedCuts_eq_iff m _ _).mp h)

end

/-- info: 'Mhd.TerminalHelicityObservation.linear_face_record_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linear_face_record_iff

/-- info: 'Mhd.TerminalHelicityObservation.pairing_from_facePatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_from_facePatches

/-- info: 'Mhd.TerminalHelicityObservation.helicity_eq_of_translatedCuts_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms helicity_eq_of_translatedCuts_eq

end Mhd.TerminalHelicityObservation
