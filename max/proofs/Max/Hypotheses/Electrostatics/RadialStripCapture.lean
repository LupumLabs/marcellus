import Max.Generated.StripSource
import Max.Hypotheses.Electrostatics.KernelJetsHalfRule
import Max.Hypotheses.Electrostatics.KernelJetsRadialJets
import Max.Hypotheses.Electrostatics.KernelJetsRadialBounds
import Max.Hypotheses.Electrostatics.KernelJetsHalfBounds

/-! # Captured selection of degree-eight separators and supported rules -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open Aeneas Aeneas.Std Result WP MaxStripSource.strip
open core.convert.num.FromU128U32

set_option autoImplicit false

private theorem moving_width {n d a b : ℕ} (hd : 0 < d) (hb : 0 < b) :
    1000*n*b ≤ (200*b+a)*d ↔ (n:ℝ)/d ≤ 1/5 + (a:ℝ)/b/1000 := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ pd, ← mul_le_mul_iff_of_pos_left (show 0 < 1000 * (b:ℝ) by positivity),
    show 1000*(b:ℝ) * ((1/5 + (a:ℝ)/b/1000) * d) = (200*b+a)*(d:ℝ) by field_simp; ring,
    mul_right_comm]
  norm_cast

private theorem at_half {a b : ℕ} (hb : 0 < b) :
    4*a = b ↔ (a:ℝ)/b = 1/4 := by
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, mul_comm]
  norm_cast

private theorem quarter {n d : ℕ} (hd : 0 < d) :
    4*n ≤ d ↔ (n:ℝ)/d ≤ 1/4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  norm_cast

private theorem rule_width {n d : ℕ} (hd : 0 < d) :
    25159*d ≤ 100000*n ↔ (25159:ℝ)/100000 ≤ (n:ℝ)/d := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm (n:ℝ)]
  norm_cast

/-- Exact behavior on all four raw words, including validation priority. -/
theorem radial_verdict (n d a b : U32) :
    radial_strip n d a b = ok (if d.val = 0 ∨ d.val < n.val then .InvalidWidth
      else if a.val = 0 ∨ b.val < a.val then .InvalidRadius
      else if (n.val:ℝ)/d.val ≤ 1/5 + (a.val:ℝ)/b.val/1000 ∨
        (a.val:ℝ)/b.val = 1/4 ∧ (n.val:ℝ)/d.val ≤ 1/4 then .Safe
      else if (a.val:ℝ)/b.val = 1/4 ∧ 25159/100000 ≤ (n.val:ℝ)/d.val then .Bad
      else .Unknown) := by
  simp only [radial_strip, lift, bind_tc_ok, UScalar.eq_equiv,
    show (0#u32).val = 0 from rfl, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, ite_or, ite_and, apply_ite (ok : RadialVerdict → _)]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have hd : 0 < d.val := by omega
  have hb : 0 < b.val := by omega
  have bound (x : U32) : («from» x).val ≤ 4294967295 := by rw [from_val_eq]; scalar_tac
  obtain ⟨u,mu,vu⟩ := spec_imp_exists (U128.mul_spec (x := 1000#u128) (y := «from» n)
    (by scalar_tac))
  change u.val = 1000 * («from» n).val at vu
  obtain ⟨l,ml,vl⟩ := spec_imp_exists (U128.mul_spec (x := u) (y := «from» b)
    (by rw [vu]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 (bound n)) (bound b)).trans (by scalar_tac)))
  obtain ⟨v,mv,vv⟩ := spec_imp_exists (U128.mul_spec (x := 200#u128) (y := «from» b)
    (by scalar_tac))
  change v.val = 200 * («from» b).val at vv
  obtain ⟨w,mw,vw⟩ := spec_imp_exists (U128.add_spec (x := v) (y := «from» a)
    (by scalar_tac))
  obtain ⟨r,mr,vr⟩ := spec_imp_exists (U128.mul_spec (x := w) (y := «from» d)
    (by rw [vw,vv]
        exact (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left 200 (bound b)) (bound a))
          (bound d)).trans (by scalar_tac)))
  obtain ⟨x,mx,vx⟩ := spec_imp_exists (U128.mul_spec (x := 4#u128) (y := «from» a)
    (by scalar_tac))
  obtain ⟨y,my,vy⟩ := spec_imp_exists (U128.mul_spec (x := 4#u128) (y := «from» n)
    (by scalar_tac))
  obtain ⟨z,mz,vz⟩ := spec_imp_exists (U128.mul_spec (x := 100000#u128) (y := «from» n)
    (by scalar_tac))
  obtain ⟨t,mt,vt⟩ := spec_imp_exists (U128.mul_spec (x := 25159#u128) (y := «from» d)
    (by scalar_tac))
  change z.val = 100000 * («from» n).val at vz
  change t.val = 25159 * («from» d).val at vt
  simp only [mu,ml,mv,mw,mr,mx,my,mz,mt,bind_tc_ok,vl,vu,vr,vw,vv,vx,vy,vz,vt,from_val_eq,
    show (4#u128).val = 4 from rfl, moving_width hd hb, at_half hb, quarter hd, rule_width hd]
  split_ifs <;> rfl

/-- A safe verdict supplies a strict separator for the two marked supports. -/
theorem radial_certificate {n d a b : U32} (safe : radial_strip n d a b = ok .Safe) :
    ∃ c : OcticProfile, c.Separates ((a.val:ℝ)/b.val) ((n.val:ℝ)/d.val) := by
  rw [radial_verdict] at safe
  split at safe
  · simp at safe
  split at safe
  · simp at safe
  next valid =>
    have ha : 0 < a.val := by omega
    have hb : a.val ≤ b.val := by omega
    have pos : 0 < (a.val:ℝ)/b.val := div_pos (by exact_mod_cast ha)
      (by exact_mod_cast ha.trans_le hb)
    have le : (a.val:ℝ)/b.val ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)
    split at safe
    · rename_i cert
      rcases cert with width | ⟨q,width⟩
      · refine ⟨Radial.profile ((a.val:ℝ)/b.val), fun ht ht' lo hi => ⟨fun site => ?_, fun site => ?_⟩⟩
        · exact Radial.outer pos le ht ht' lo hi (site.imp_right (·.trans width))
        · exact Radial.inner pos le ht ht' lo hi (site.imp_right (·.trans width))
      · rw [q]
        refine ⟨Half.profile, fun ht ht' lo hi => ⟨fun site => ?_, fun site => ?_⟩⟩
        · exact Half.outer ht ht' lo hi (site.imp_right (·.trans width))
        · exact lt_trans (by norm_num : (0:ℝ) < 1/4)
            (Half.inner ht ht' lo hi (site.imp_right (·.trans width)))
    · split at safe <;> simp at safe

private theorem radial_bad_domain {n d a b : U32} (bad : radial_strip n d a b = ok .Bad) :
    (a.val:ℝ)/b.val = 1/4 ∧ 25159/100000 ≤ (n.val:ℝ)/d.val := by
  rw [radial_verdict] at bad
  split_ifs at bad <;> first | assumption | simp at bad

theorem radial_bad_rule {n d a b : U32} (bad : radial_strip n d a b = ok .Bad) :
    SupportedRule (Real.sqrt ((a.val:ℝ)/b.val)) ((n.val:ℝ)/d.val) := by
  obtain ⟨q,width⟩ := radial_bad_domain bad
  rw [q, (Real.sqrt_eq_iff_eq_sq (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (0:ℝ) ≤ 1/2)).mpr (by norm_num)]
  exact Half.rule width

/-- A negative verdict exhibits a rule with vanishing outer values and inner jets. -/
theorem radial_counterexample {n d a b : U32} (bad : radial_strip n d a b = ok .Bad) :
    MissedJets (Real.sqrt ((a.val:ℝ)/b.val)) ((n.val:ℝ)/d.val) :=
  supportedRule_iff_missedJets.mp (radial_bad_rule bad)

open JetControl Cubic in
/-- The radius words must describe the actual squared radius in the moment law. -/
theorem radial_detection {n d a b : U32} (safe : radial_strip n d a b = ok .Safe)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
    {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D k : ℕ} {F : Ambient → ℝ}
    (mom : TwoRadius x y w v r D) (radius : r^2 = (a.val:ℝ)/b.val) (budget : 8 ≤ D)
    (hF : F ∈ space Ambient k)
    (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ (n.val:ℝ)/d.val)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+k) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  obtain ⟨_,sep⟩ := radial_certificate safe
  rw [← radius] at sep
  exact sep.detect mom budget hF strip outer

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
