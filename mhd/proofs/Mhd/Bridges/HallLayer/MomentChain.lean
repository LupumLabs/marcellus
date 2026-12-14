import Mhd.Bridges.HallLayer.Moments
import Mhd.Hall.Layer.DualFlux

/-! The local stiffness correction transports one endpoint moment across each chain edge. -/

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance

variable {x : Slice HatMoments} {buf y : Slice Link}

structure Assembled (x : Slice HatMoments) (y : Slice Link) : Prop where
  extent : 3 ≤ x.length
  valid : ∀ j, Valid (x.val.get j)
  filled : Filled x y x.length

theorem assembled (valid : ∀ j, Valid (x.val.get j))
    (run : corrected_links x buf = ok (.Ok (), y)) : Assembled x y := by
  have h := corrected_links_spec x buf valid
  split at h
  · rw [run] at h; cases h
  rename_i hn
  split at h
  · rw [run] at h; cases h
  obtain ⟨z, hz, vz⟩ := h
  rw [run] at hz
  cases hz
  exact ⟨by omega, valid, vz⟩

theorem Assembled.length (a : Assembled x y) : y.length = x.length := a.filled.1

private theorem Assembled.row (a : Assembled x y) (j : Fin y.length) :
    Matches x (Fin.cast a.length j) (atSite y j) := by
  obtain ⟨t, ht, vt⟩ := a.filled.2 (Fin.cast a.length j) (Fin.cast a.length j).isLt
  have eq : atSite y j = t := by
    change y.val[j.val]? = some t at ht
    rw [List.getElem?_eq_getElem j.isLt] at ht
    exact Option.some.inj ht
  rwa [eq]

/-- The output satisfies every precondition of the existing resistance comparison. -/
theorem compare_assembled (a : Assembled x y) :
    ∃ report, Mhd.Generated.HallResistance.compare y = ok (.Ok report) ∧ Report y report := by
  obtain ⟨o, run, ho⟩ := compare_spec y
  cases o with
  | Ok report => exact ⟨report, run, ho⟩
  | Err e =>
    change Invalid y e at ho
    cases e with
    | ShortPeriod =>
      change y.length < 3 at ho
      rw [a.length] at ho
      exact (not_lt_of_ge a.extent ho).elim
    | Zero c =>
      obtain ⟨j, _, bad⟩ := ho
      have h := a.row j
      have v := a.valid (Fin.cast a.length j)
      unfold Valid at v
      unfold positive at bad
      rw [h.1, h.2] at bad
      omega

def sample (hn : 3 ≤ x.length) (start i : ℕ) := x.val.get (link hn start i)

theorem Assembled.edge_eq (a : Assembled x y) (hn : 3 ≤ y.length) (start i : ℕ) :
    let here := sample a.extent start i
    let following := sample a.extent start (i + 1)
    let row := edge hn start i
    row.discrete.val = here.right.val + following.left.val ∧
      row.reference.val = here.left.val + here.right.val := by
  have h := a.row (link hn start i)
  have he : Fin.cast a.length (link hn start i) = link a.extent start i := by
    apply Fin.ext
    simp only [Fin.val_cast, link, center, a.length]
  unfold Matches at h
  rw [he, rotate_link, rotate_node] at h
  exact h

def offset (hn : 3 ≤ x.length) (start i : ℕ) : ℤ := (sample hn start i).left.val

/-- The discrepancy telescopes without a per-link absolute value or rounding budget. -/
theorem prefix_eq (a : Assembled x y) (hn : 3 ≤ y.length) (start k : ℕ) :
    drift hn start k = offset a.extent start k - offset a.extent start 0 := by
  rw [← sum_range_sub (offset a.extent start) k]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := a.edge_eq hn start i
  unfold difference offset
  rw [h.1, h.2]
  omega

/-- Both the upper bound and its witness refer to actual left hat observations. -/
theorem corrected_report (a : Assembled x y) {report : Chains} {start : ℕ} {b : Discrepancy}
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b) :
    let d := fun j ↦ |offset a.extent start j - offset a.extent start 0|
    b.total.val = 0 ∧ (∀ j ≤ count x.length, d j ≤ (b.peak.val : ℤ)) ∧
      ∃ j ≤ count x.length, d j = (b.peak.val : ℤ) := by
  obtain ⟨hn, m⟩ := measured_of_compare run sel
  have sum := m.sum
  have bound := m.bound
  have attained := m.attained
  simp only [prefix_eq a hn, a.length] at sum bound attained
  refine ⟨?_, bound, attained⟩
  simpa [offset, sample, show link a.extent start (count x.length) = link a.extent start 0
    from by simpa using link_period a.extent start 0] using sum

end Mhd.LayerCertificate.Moments
