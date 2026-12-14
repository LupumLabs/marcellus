import Mhd.Bridges.HallLayer.Pencil
import Mhd.Hall.Layer.PairResponse

/-! Exact machine factors and the two-bubble link they implement. -/

namespace Mhd.LayerCertificate.Pair

open Aeneas Aeneas.Std Result core.convert.num
open Mhd.Generated.HallPencil
open Mhd.HallLayer
open Pencil Wide

def response (m : PairMoments) : ℤ :=
  (m.link.compliance.val : ℤ) * m.linear_compliance.val -
    m.link.coupling.val * m.link.coupling.val

def pivot (m : PairMoments) : ℤ :=
  det m.link * m.bubble_mass.val - projection m.link

def mixed (m : PairMoments) : ℤ :=
  let a := (m.link.compliance.val : ℤ)
  let b := m.link.coupling.val
  let e := (m.linear_compliance.val : ℤ)
  det m.link * m.bubble_coupling.val -
    (m.link.second.val * a * b - m.link.first.val * (a * e + b * b) +
      m.link.scale.val * b * e)

def second (m : PairMoments) : ℤ :=
  let b := m.link.coupling.val
  let e := (m.linear_compliance.val : ℤ)
  m.link.second.val * b * b - m.link.first.val * (b * e + e * b) + m.link.scale.val * e * e

structure Factors (m : PairMoments) (p : PairPencil) : Prop where
  retained : p.moments = m
  gram : p.second_mass.determinant.val = det m.link
  stiffness : p.second_mass.margin.val = response m
  diagonal : p.second_mass.projection.val = second m
  offDiagonal : p.second_mass.mixed.val = mixed m
  firstPivot : p.second_mass.pivot.val = pivot m
  divisor : p.second_mass.divisor.val = 140 * (m.link.compliance.val : ℤ)

/-- All guards and every signed intermediate for arbitrary machine words. -/
theorem complete_pair_spec (m : PairMoments) :
    if m.link.scale.val = 0 then complete_pair m = ok (.Err .ZeroScale)
    else if det m.link ≤ 0 then complete_pair m = ok (.Err .NonPositiveMass)
    else if response m ≤ 0 then complete_pair m = ok (.Err .NonPositiveResponse)
    else if pivot m ≤ 0 then complete_pair m = ok (.Err .NonPositivePivot)
    else ∃ p, complete_pair m = ok (.Ok p) ∧ Factors m p := by
  have hd := u32_bound m.link.scale
  have ht := signed_bound m.link.first
  have hv := u32_bound m.link.second
  have hw := u32_bound m.link.compliance
  have hz := signed_bound m.link.coupling
  have hu := u32_bound m.linear_compliance
  have hp := u32_bound m.bubble_mass
  have hq := signed_bound m.bubble_coupling
  obtain ⟨D, eD, vD, hD⟩ := determinant_spec hd ht hv
  obtain ⟨W, eW, vW, _⟩ := determinant_spec hw hz hu
  obtain ⟨dp, edp, vdp, hdp⟩ := product _ _ hD hp (by decide)
  obtain ⟨j, ej, vj, hj⟩ := adjugate_spec hd ht hv hw hz hw hz
  obtain ⟨P, eP, vP, _⟩ := difference _ _ hdp hj (by decide)
  have gram : D.val = det m.link := by
    simp only [vD, widen_u32, FromI128I32.from_val_eq, det]
  have stiff : W.val = response m := by
    simp only [vW, widen_u32, FromI128I32.from_val_eq, response]
  have first : P.val = pivot m := by
    simp only [vP, vdp, gram, vj, widen_u32, FromI128I32.from_val_eq, pivot, projection]
    ring
  simp only [complete_pair, lift, bind_tc_ok, eD, eW, edp, ej, eP, IScalar.eq_equiv,
    IScalar.le_equiv, show (0#i128).val = 0 by rfl, widen_u32, Int.natCast_eq_zero,
    gram, stiff, first]
  split_ifs <;> try rfl
  obtain ⟨dq, edq, vdq, hdq⟩ := product _ _ hD hq (by decide)
  obtain ⟨k, ek, vk, hk⟩ := adjugate_spec hd ht hv hw hz hz hu
  obtain ⟨Q, eQ, vQ, _⟩ := difference _ _ hdq hk (by decide)
  obtain ⟨L, eL, vL, _⟩ := adjugate_spec hd ht hv hz hu hz hu
  have hcal : |(140#i128).val| ≤ (140 : ℤ) := by decide
  obtain ⟨div, ediv, vdiv, _⟩ := product _ _ hcal hw (by decide)
  refine ⟨⟨m, L, Q, P, D, W, div⟩, ?_, rfl, gram, stiff, ?_, ?_, first, ?_⟩
  · simp only [edq, ek, eQ, eL, ediv, bind_tc_ok]
  · change L.val = _
    simp only [vL, widen_u32, FromI128I32.from_val_eq, second]
  · change Q.val = _
    simp only [vQ, vdq, gram, vk, widen_u32, FromI128I32.from_val_eq, mixed]
  · change div.val = _
    rw [vdiv, widen_u32]; rfl

/-- The six words denote a rational in the same units as the measured Z entries. -/
noncomputable def lastMass (f : SecondMass) : ℝ :=
  (f.projection.val + (f.mixed.val : ℝ) ^ 2 / f.pivot.val) / f.determinant.val +
    (f.margin.val : ℝ) / f.divisor.val

structure Certified (m : PairMoments) (p : PairPencil) : Prop where
  exactFactors : Factors m p
  scale : 0 < (m.link.scale.val : ℝ)
  gram : 0 < PairMass.det m.link.scale.val m.link.first.val m.link.second.val
  compliance : 0 < (m.link.compliance.val : ℝ)
  stiffness : 0 < PairMass.det m.link.compliance.val m.link.coupling.val m.linear_compliance.val
  first : 0 < PairMass.pivot m.link.scale.val m.link.first.val m.link.second.val
    m.link.compliance.val m.link.coupling.val m.bubble_mass.val
  positive : 0 < p.second_mass.pivot.val ∧ 0 < p.second_mass.determinant.val ∧
    0 < p.second_mass.divisor.val
  calibrated : lastMass p.second_mass =
    PairMass.completion m.link.scale.val m.link.first.val m.link.second.val
      m.link.compliance.val m.link.coupling.val m.linear_compliance.val
      m.bubble_mass.val m.bubble_coupling.val

variable {m : PairMoments} {p : PairPencil}

theorem certified (run : complete_pair m = ok (.Ok p)) : Certified m p := by
  have h := complete_pair_spec m
  split_ifs at h with hd hM hW hp <;> simp [run] at h
  have hw : m.link.compliance.val ≠ 0 := by
    intro zero
    apply hW
    simp [response, zero, mul_self_nonneg]
  refine ⟨h, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · unfold PairMass.det
    unfold det at hM
    exact_mod_cast lt_of_not_ge hM
  · unfold PairMass.det
    unfold response at hW
    exact_mod_cast lt_of_not_ge hW
  · have pos : (0 : ℝ) < (pivot m : ℝ) := by exact_mod_cast lt_of_not_ge hp
    unfold PairMass.pivot PairMass.det PairMass.adj
    unfold pivot det projection at pos
    push_cast at pos
    linarith only [pos]
  · rw [h.firstPivot, h.gram, h.divisor]
    exact ⟨lt_of_not_ge hp, lt_of_not_ge hM, by positivity⟩
  · rw [lastMass, h.diagonal, h.offDiagonal, h.firstPivot, h.gram, h.stiffness, h.divisor]
    unfold second mixed pivot det projection response
    unfold PairMass.completion PairMass.pivot PairMass.mixed PairMass.adj PairMass.det
    dsimp only
    push_cast
    ring

theorem complex_mass_pos (run : complete_pair m = ok (.Ok p))
    {x y a b : ℂ} (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    0 < PairMass.complexMass m.link.scale.val m.link.first.val m.link.second.val
      m.link.compliance.val m.link.coupling.val m.linear_compliance.val
      m.bubble_mass.val m.bubble_coupling.val (lastMass p.second_mass) x y a b := by
  have c := certified run
  rw [c.calibrated]
  exact PairMass.complexMass_pos c.scale c.gram c.compliance c.stiffness c.first hne

theorem local_response (run : complete_pair m = ok (.Ok p)) :
    PairResponse.LocalResponse m.link.scale.val m.link.first.val m.link.second.val
      m.link.compliance.val m.link.coupling.val m.linear_compliance.val
      m.bubble_mass.val m.bubble_coupling.val (lastMass p.second_mass) := by
  have c := certified run
  exact PairResponse.local_response c.compliance c.stiffness _ _ _ _ _ _

end Mhd.LayerCertificate.Pair
