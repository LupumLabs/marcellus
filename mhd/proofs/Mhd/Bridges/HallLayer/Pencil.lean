import Mhd.Bridges.HallLayer.PencilArithmetic
import Mhd.Hall.Layer.LinkPencil

/-! Exact completion of the signed link response from five machine words. -/

namespace Mhd.LayerCertificate.Pencil

open Aeneas Aeneas.Std Result core.convert.num
open Mhd.Generated.HallPencil
open Mhd.HallLayer.LinkPencil
open Wide

def det (m : LinkMoments) : ℤ :=
  (m.scale.val : ℤ) * m.second.val - m.first.val * m.first.val

def projection (m : LinkMoments) : ℤ :=
  (m.second.val : ℤ) * m.compliance.val * m.compliance.val -
    2 * m.first.val * m.compliance.val * m.coupling.val +
    (m.scale.val : ℤ) * m.coupling.val * m.coupling.val

/-- Every intermediate fits, including for rejected inputs and extreme signed couplings. -/
theorem complete_spec (m : LinkMoments) :
    if m.scale.val = 0 then complete m = ok (.Err .ZeroScale)
    else if det m ≤ 0 then complete m = ok (.Err .NonPositiveMass)
    else if m.compliance.val = 0 then complete m = ok (.Err .ZeroCompliance)
    else ∃ p, complete m = ok (.Ok p) ∧ p.moments = m ∧
      p.numerator.val = 60 * projection m + m.compliance.val * det m ∧
      p.denominator.val = 60 * (m.compliance.val * det m) := by
  have hd := u32_bound m.scale
  have ht := signed_bound m.first
  have hv := u32_bound m.second
  have hw := u32_bound m.compliance
  have hz := signed_bound m.coupling
  have sixty : |(60#i128).val| ≤ (60 : ℤ) := by decide
  obtain ⟨Δ, eΔ, vΔ, hΔ⟩ := determinant_spec hd ht hv
  have determinant_eq : Δ.val = det m := by
    simp only [vΔ, widen_u32, FromI128I32.from_val_eq, det]
  simp only [complete, lift, bind_tc_ok, eΔ, IScalar.eq_equiv, IScalar.le_equiv,
    show (0#i128).val = 0 by rfl, widen_u32, Int.natCast_eq_zero, determinant_eq]
  split_ifs <;> try rfl
  obtain ⟨proj, ep, vp, hp⟩ := adjugate_spec hd ht hv hw hz hw hz
  have vp' : proj.val = projection m := by
    simp only [vp, widen_u32, FromI128I32.from_val_eq, projection]
    ring
  obtain ⟨base, eb, vb, hb⟩ := product _ _ hw hΔ (by decide)
  obtain ⟨term, ea, va, ha⟩ := product _ _ sixty hp (by decide)
  obtain ⟨num, en, vn, _⟩ := Wide.sum _ _ ha hb (by decide)
  obtain ⟨den, eq, vq, _⟩ := product _ _ sixty hb (by decide)
  refine ⟨⟨m, num, den⟩, ?_, rfl, ?_, ?_⟩
  · simp only [ep, eb, ea, en, eq, bind_tc_ok]
  · change num.val = _
    rw [vn, va, vp', vb, determinant_eq, widen_u32]; rfl
  · change den.val = _
    rw [vq, vb, determinant_eq, widen_u32]; rfl

noncomputable def bubbleMass (p : LinkPencil) : ℝ := p.numerator.val / (p.denominator.val : ℝ)

structure Certified (m : LinkMoments) (p : LinkPencil) : Prop where
  retained : p.moments = m
  scale : 0 < (m.scale.val : ℝ)
  gram : 0 < (m.scale.val : ℝ) * m.second.val - m.first.val * (m.first.val : ℝ)
  compliance : 0 < (m.compliance.val : ℝ)
  denominator : 0 < p.denominator.val
  completion : Completion m.scale.val m.first.val m.second.val m.compliance.val m.coupling.val
    (bubbleMass p)

theorem certified {m : LinkMoments} {p : LinkPencil} (run : complete m = ok (.Ok p)) :
    Certified m p := by
  have h := complete_spec m
  split_ifs at h with hd hdet hw <;> try simp [run] at h
  obtain ⟨keep, num, den⟩ := h
  have pos := lt_of_not_ge hdet
  have base : 0 < p.denominator.val := by rw [den]; positivity
  refine ⟨keep, by positivity, ?_, by positivity, base, ?_⟩
  · unfold det at pos
    exact_mod_cast pos
  · unfold Completion bubbleMass
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : (p.denominator.val : ℝ) ≠ 0)]
    simp only [num, den, projection, det]
    push_cast
    ring

theorem positive_ratio {m : LinkMoments} {p : LinkPencil} (run : complete m = ok (.Ok p)) :
    0 < p.numerator.val ∧ 0 < p.denominator.val := by
  have c := certified run
  have hd : 0 < (p.denominator.val : ℝ) := by exact_mod_cast c.denominator
  have h := mu_pos c.scale c.gram c.compliance c.completion
  exact ⟨by exact_mod_cast (div_pos_iff_of_pos_right hd).mp h, c.denominator⟩

theorem complex_mass_pos {m : LinkMoments} {p : LinkPencil} (run : complete m = ok (.Ok p))
    {x y a : ℂ} (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0) :
    0 < complexMass m.scale.val m.first.val m.second.val m.compliance.val m.coupling.val
      (bubbleMass p) x y a := by
  have c := certified run
  exact complexMass_pos c.scale c.gram c.compliance c.completion hne

end Mhd.LayerCertificate.Pencil
