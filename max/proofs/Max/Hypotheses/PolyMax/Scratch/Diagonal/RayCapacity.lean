import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTransverse

/-! # At most two starts per transverse point

On a target line the shifted coordinates still lie on a line. Each
incoming component crosses a common small sphere, so its point there
must be one of two opposite points. Their preimages identify the starts.
Neither a fold normal form nor a bound on the total number of critical
times is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCapacity

open Electrostatics RayChart RayEnd RayTransverse Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {x c : Space} {u : ℝ}

/-- Injective target motion along a fixed line. The origin is allowed. -/
structure Line (v : unitInterval → Space) (c : Space) : Prop where
  live : c ≠ 0
  cont : Continuous v
  inj : Function.Injective v
  direct : ∀ t, ∃ r : ℝ, v t = r • c

theorem same (h : Line v c) {a b : locus p q v} (eq : point a = point b) : a = b := by
  refine Subtype.ext (Prod.ext (h.inj ?_) eq)
  exact (reg a).value.symm.trans ((congrArg (field p q) eq).trans (reg b).value)

theorem coordinate (h : Line v c) (b : locus p q v) (L : Space →L[ℝ] ℝ) :
    ∃ r : ℝ, shift p q c L (point b) = r • c := by
  obtain ⟨r,eq⟩ := h.direct (time b)
  exact ⟨r+L (point b),by rw [shift,(reg b).value,eq,add_smul]⟩

theorem two {J : Type*} [Fintype J] (h : Line v c) (trans : Transverse p q c x)
    (a : J → locus p q v) (inj : Function.Injective a) (zero : ∀ i, time (a i) = 0)
    (hit : ∀ i, ∃ t, Reaches (a i) t x) :
    Fintype.card J ≤ 2 := by
  classical
  rcases isEmpty_or_nonempty J with empty | populated
  · simp
  obtain ⟨j⟩ := populated
  choose t endpt using hit
  obtain ⟨L,e,hx,form⟩ := RayTransverse.chart (endpt j).1.1 trans
  obtain ⟨r,eq⟩ := h.direct (t j)
  let b := r + L x
  have center : e x = b • c := by rw [form,shift,(endpt j).2.1,eq,add_smul]
  obtain ⟨u,all⟩ := (eventually_all.mpr fun i => cross h.cont (endpt i) hx form).exists
  choose z join inside radius using all
  choose d val using fun i => coordinate h (z i) L
  have size (i) : |d i - b| * ‖c‖ = u := by
    have gap := radius i
    rw [form,val,center,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs] at gap
    exact gap
  let side (i : J) := decide (b ≤ d i)
  have mono : Function.Injective side := by
    intro i k sameSide
    have iff : b ≤ d i ↔ b ≤ d k := by simpa [side] using sameSide
    have abs := mul_right_cancel₀ (norm_ne_zero_iff.mpr h.live) ((size i).trans (size k).symm)
    have eq : d i = d k := by
      by_cases le : b ≤ d i
      · rw [abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg (sub_nonneg.mpr (iff.mp le))] at abs
        linarith only [abs]
      rw [abs_of_neg (sub_neg.mpr (not_le.mp le)),
        abs_of_neg (sub_neg.mpr (not_le.mp (iff.not.mp le)))] at abs
      linarith only [abs]
    have pair : z i = z k := by
      apply same h
      apply e.injOn (inside i) (inside k)
      rw [form,form,val,val,eq]
    exact inj (same_start h.cont ((zero i).trans (zero k).symm) (join i) (pair.symm ▸ join k))
  simpa using Fintype.card_le_of_injective side mono

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCapacity
