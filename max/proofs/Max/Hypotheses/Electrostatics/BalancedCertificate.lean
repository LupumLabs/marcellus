import Max.Hypotheses.Electrostatics.FacetCapture
import Max.Hypotheses.Electrostatics.EllipsoidExamples
import Max.Hypotheses.Electrostatics.EllipsoidConvex

/-! # Containment, separation and absence of bounded holes across one window -/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

open Aeneas Aeneas.Std Result MaxFacetSource.facet

set_option autoImplicit false

variable {f : Form} {upper : ℚ} {s : ℝ}

/-- A proof for each of the four *specified* normals is essential. -/
theorem Form.contained_of_extracted (pos : f.positive) {n d : U32} {ls : Fin 4 → Facet}
    (binds : ∀ i, Encodes (ls i) (planes i) f)
    (pass : ∀ i, (ls i).clears n d = ok true) :
    0 < (n.val : ℚ) / d.val ∧ (n.val : ℚ) / d.val < 1 ∧
      f.contained (1 + (n.val : ℚ) / d.val) := by
  have h i := (clears_iff (binds i) n d).mp (pass i)
  have hn : 0 < (n.val : ℚ) := by exact_mod_cast (h 0).1
  have hd : (n.val : ℚ) < d.val := by exact_mod_cast (h 0).2.1
  have hp := hn.trans hd
  refine ⟨div_pos hn hp, (div_lt_one hp).mpr hd, ?_⟩
  simp only [contained, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨pos, by positivity⟩, fun i _ => (h i).2.2⟩

theorem Form.compact (h : f.contained upper) (hs : s ≤ upper) :
    IsCompact {p | f.Q p ≤ s} := by
  apply (isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) 1).of_isClosed_subset
    (isClosed_le f.continuous continuous_const)
  intro p hp
  obtain ⟨ha, hb⟩ := Form.inside h (le_trans hp hs)
  have hc := (abs_nonneg _).trans ha.le
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff,
    abs_of_nonneg hc]
  constructor
  · constructor <;> linarith [abs_nonneg p.1.2]
  · linarith [abs_nonneg p.1.2]

def Form.verify (f : Form) (steps depth : ℕ) (η : ℚ) (rs : List Rect) : Bool :=
  decide (0 < η ∧ η < 1) && f.contained (1 + η) &&
    f.checkAll steps depth (1 - η) (1 + η) rs

/-- The same certificate applies at every height, including singular ones. -/
theorem Form.sound {steps depth : ℕ} {η : ℚ} {rs : List Rect}
    (ok : f.verify steps depth η rs) (hs : s ∈ Set.Icc (1 - (η : ℝ)) (1 + η)) :
    (∀ z, f.Q z ≤ s → |z.1.1| < z.2 ∧ |z.1.2| < 1 - z.2) ∧
    Nonempty (Fin rs.length ↪ ConnectedComponents {p // p ∈ diamond ∧ restrict f.Q p = s}) ∧
    ∀ p, p ∉ sublevel f.Q s → ¬ Bornology.IsBounded (connectedComponentIn (sublevel f.Q s)ᶜ p) := by
  simp only [verify, Bool.and_eq_true] at ok
  have hc := ok.1.2
  have hi : s ≤ ((1 + η : ℚ) : ℝ) := by push_cast; exact hs.2
  have pos : f.positive := by
    simp only [contained, Bool.and_eq_true] at hc
    exact hc.1.1
  exact ⟨fun _ h => inside hc (h.trans hi), components ok.2 (by push_cast; exact hs),
    fun _ hp => no_holes (strictConvex pos) (compact hc hi) (fun _ h => project hc (h.trans hi)) hp⟩

theorem central_verified : central.verify 0 0 (1 / 100) [disk] := by decide +kernel

/-- The tilt gives different support radii on the two opposing a faces. -/
private def tiltedData (i : Fin 4) : Facet :=
  ⟨15#i32, ![5#u64, 13#u64, 8#u64, 8#u64] i⟩

theorem tilted_verified : tilted.verify 4 1 (1 / 100) [disk] := by
  have binds : ∀ i, Encodes (tiltedData i) (planes i) tilted := by
    intro i
    refine ⟨1/30, by norm_num, ?_⟩
    fin_cases i <;> decide +kernel
  have pass : ∀ i, (tiltedData i).clears 1#u32 100#u32 = ok true := by
    intro i
    rw [exact_clearance, ok.injEq, decide_eq_true_eq]
    fin_cases i <;> decide +kernel
  obtain ⟨hn, hd, hc⟩ := Form.contained_of_extracted (by decide) binds pass
  simp only [show (1#u32).val = 1 from rfl, show (100#u32).val = 100 from rfl,
    Nat.cast_one, Nat.cast_ofNat] at hn hd hc
  simp only [Form.verify, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hn, hd⟩, hc⟩, by convert tilted_check using 1; norm_num⟩

theorem duplicate_rejected : central.verify 0 0 (1 / 100) [disk, disk] = false := by
  decide +kernel

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
