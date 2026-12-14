import Mhd.Hall.Reversal.Panel
import Mhd.Hall.Reversal.PanelMap
import Mhd.Hall.Reversal.Residual

/-! Convert each accepted polynomial row into one continuous cell segment. -/

namespace Mhd.HallReversal.Graded

open Mhd.Certificates Profile PanelPoly CellLift Set

noncomputable section

def forcing (c : Case) (second : Bool) (s : ℝ) : ℂ :=
  Complex.I * ((if second then -ω c + (if c.ramp then (ω c + ω c) * φ s else 0)
    else ω c * φ s : ℝ) : ℂ)

def reference (second : Bool) (s : ℝ) : ℂ := ((if second then φ s else 1 : ℝ) : ℂ)

def flux (z : Trace) := pair (z.1 / (grid : ℝ)) (z.2.1 / (grid : ℝ))
def field (z : Trace) := pair (z.2.2.1 / (grid : ℝ)) (z.2.2.2 / (grid : ℝ))

private theorem drive_holds (c : Case) (second : Bool) {r : Poly} {f : ℝ → ℝ}
    (hf : Holds r f) :
    Holds (drive c second r) (fun x => if second then
      -ω c + (if c.ramp then (ω c + ω c) * f x else 0) else ω c * f x) := by
  have hw := omegaB_holds c
  unfold drive
  split
  · split
    · exact (holds_const hw.neg).add (hf.scale (hw.add hw))
    · exact (holds_const hw.neg).add Holds.nil
  · exact hf.scale hw

private theorem timesK_holds {k dk : Band} {x dx : ℝ} {p : Poly} {f : ℝ → ℝ}
    (hk : k.Holds x) (hd : dk.Holds dx) (hf : Holds p f) :
    Holds (timesK k dk p) (fun t => (x + dx * t) * f t) := by
  simpa only [timesK, add_mul, mul_assoc] using (hf.scale hk).add (hf.shift.scale hd)

private theorem norm_bound {p q : Poly} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Holds p f) (hg : Holds q g) (hp : tiny p = true) (hq : tiny q = true)
    (hx : x ∈ Icc (0 : ℝ) 1) {z : ℂ} (he : z = pair (f x) (g x)) :
    ‖z‖ ≤ 2 / 1000000000000000 := by
  subst z
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (hf.small hp hx) (hg.small hq hx)).trans (by norm_num)

private theorem mass_bound {a b : ℝ} {g : Band} {m : ℕ}
    (h : g.Holds (a * b)) (hm : fits g m = true) : a * b ≤ m / (1000000000000 : ℝ) := by
  apply h.bounds.hi.trans
  rw [div_le_div_iff₀ h.pos (by norm_num)]
  simp only [fits, decide_eq_true_eq] at hm
  exact_mod_cast hm

private theorem flux_pair (u v h e f : ℝ) :
    pair u v + (h : ℂ) * (e * (Complex.I * f)) = pair u (v + h * e * f) := by
  apply Complex.ext <;> simp [pair, mul_assoc]

private theorem field_pair (k n u v h x y : ℝ) :
    ((k : ℂ) + n * Complex.I) * pair u v - h * pair x y =
      pair (k * u + -(n * v) + -(h * x)) (k * v + n * u + -(h * y)) := by
  apply Complex.ext <;> simp [pair, sub_eq_add_neg]

theorem panel_sound {c : Case} {second : Bool} {i : ℕ} {t : Trial}
    (ok : panel c second i t = true) :
    Chain (θ c) (ε c) (ν c) (K c) (forcing c second) (reference second)
      (pos c i) (pos c t.stop) (flux t.start) (field t.start) (flux t.finish) (field t.finish)
      (2 / 1000000000000000) (2 / 1000000000000000) (t.mass / 1000000000000) := by
  simp only [panel, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hv, hp⟩, hq⟩, hj⟩, hl⟩, hm⟩ := ok
  obtain ⟨k, dk, r, dr, hk, hdk, hr, hdr, hgeo⟩ := affine hv
  have h := pos_lt hv
  have hh := hB_holds hv
  have hα := hh.mul (thetaB_holds c)
  have ha := holds_exact t.pr
  have hb := holds_exact t.pi
  have hu := holds_exact t.jr
  have hw := holds_exact t.ji
  have hr' := holds_affine hr hdr
  have hu' := hu.diff.add (hw.scale hα).neg
  have hw' := hw.diff.add (hu.scale hα)
  let a := pos c i
  let b := pos c t.stop
  have hc : coord a b a = 0 ∧ coord a b b = 1 := by
    simp [coord, a, b, (sub_pos.mpr h).ne']
  let P := mapped a b (eval t.pr) (eval t.pi)
  let J := mapped a b (eval t.jr) (eval t.ji)
  have ends : flux t.start = P a ∧ field t.start = J a ∧
      flux t.finish = P b ∧ field t.finish = J b := by
    simp only [P, J, mapped, hc.1, hc.2, eval_zero, eval_one, flux, field, Trial.start, Trial.finish,
      and_self]
  rw [ends.1, ends.2.1, ends.2.2.1, ends.2.2.2]
  refine Chain.leaf h P J (mapped_diff ha hb _ _) (mapped_diff hu hw _ _)
    (mapped_deriv_continuous ha hb _ _) (mapped_deriv_continuous hu hw _ _) ?_ ?_ ?_
  · intro s hs
    rw [← Real.norm_of_nonneg (sub_pos.mpr h).le, ← Complex.norm_real, ← norm_mul]
    refine norm_bound (ha.diff.add (hb.scale hα).neg)
      ((hb.diff.add (ha.scale hα)).add
        ((drive_holds c second hr').scale (hh.mul (epsB_holds c)))) hp hq (coord_mem h hs) ?_
    rw [mul_add, mapped_covariant ha hb h, forcing, (hgeo s hs).2]
    exact flux_pair _ _ _ _ _
  · intro s hs
    rw [← Real.norm_of_nonneg (sub_pos.mpr h).le, ← Complex.norm_real, ← norm_mul]
    refine norm_bound
      (((timesK_holds hk hdk hu').add (hw'.scale (nuB_holds c)).neg).add (ha.scale hh).neg)
      (((timesK_holds hk hdk hw').add (hu'.scale (nuB_holds c))).add (hb.scale hh).neg)
      hj hl (coord_mem h hs) ?_
    rw [mul_sub, mul_left_comm, mapped_covariant hu hw h, material, (hgeo s hs).1]
    exact field_pair _ _ _ _ _ _ _
  · have he : Holds (if second then [phiB c i t.stop, dphiB c i t.stop] else [Band.pt 1])
        (fun x => if second then r + dr * x else 1) := by
      split
      · exact hr'
      · exact holds_const Band.one
    rw [mapped_mass hu hw he h (fun s hs => by simp only [reference, (hgeo s hs).2, coord])]
    exact mass_bound (hh.mul ((hu.add he.neg).integralSq.add hw.integralSq)) hm

end

end Mhd.HallReversal.Graded
