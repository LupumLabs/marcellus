import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChecks

/-! # Recovering the four-row gain from the three physical checks -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPhysical

open Electrostatics Conditioned Resolution.SplitScale SignSpread FoldSpectral FoldDetRate
open JointMixedRows JointMixedChecks JointWeakDeleteSpine JointMixedComponent
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q b Q : Fin n → ℝ}
  {x : Space} {w : Input} {K R : ℝ} {E : Axes}

private theorem parallel (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0)
    (one : 1 ≤ K) (rp : 0 ≤ R)
    (e : Space) (lo : slope p q x ^ 3 ≤ K^3 * gap p x * |JointMixedVolume.linear p q b x 0 e|)
    (u t : ℝ) (v y : Space) (split : v = y + t • e)
    (small : JointMixedGain.radius p q b x u y ≤ 2*K^2*R)
    (det : |JointMixedVolume.linear p q b x u v| ≤ R * slope p q x ^ 3) :
    |t| / gap p x ≤ 32769*K^5*R := by
  let J := JointMixedVolume.linear p q b x
  have kp := zero_lt_one.trans_le one
  have sp := slope_pos active off
  have gp := gap_pos off
  have eq : J u v = J u y + t * J 0 e := by
    have h := congrArg (rows p q b x)
      (show ((u,v) : Input) = (u,y) + t • ((0:ℝ),e) by simp [split])
    rw [map_add,map_smul] at h
    exact congrArg Prod.snd h
  have part : |t| * |J 0 e| ≤ R * slope p q x ^ 3 + 16384*(2*K^2*R)*slope p q x^3 := by
    rw [← abs_mul,← sub_eq_iff_eq_add'.mpr eq]
    refine (abs_sub ..).trans (add_le_add det ?_)
    exact (JointMixedRowBound.bound off active b u y).trans (by gcongr)
  have lift := (mul_le_mul_of_nonneg_left lo (abs_nonneg t)).trans_eq
    (show |t| * (K^3*gap p x* |J 0 e|) = K^3*gap p x*(|t| * |J 0 e|) by ring)
  apply (div_le_iff₀ gp).mpr
  apply le_of_mul_le_mul_right _ (pow_pos sp 3)
  have pay := lift.trans (mul_le_mul_of_nonneg_left part (by positivity))
  have pow : K^3 ≤ K^5 := pow_le_pow_right₀ one (by decide)
  linarith only [pay,mul_le_mul_of_nonneg_right pow (show 0 ≤ gap p x*R*slope p q x^3 by positivity)]

theorem estimate (checks : Checks p q b x (E 1) K) (one : 1 ≤ K)
    (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0) (h : Frame (fderiv ℝ (field p q) x) E)
    (eq : JointMixedVolume.linear p q b x 0 (E 1) =
      -(‖fderiv ℝ (field p q) x‖^2) * cubic p q x (E 1))
    (u : ℝ) (v : Space) (rp : 0 ≤ R)
    (force : ‖JointMixedImpulse.linear p q b x u v‖ ≤ R * (gap p x * slope p q x))
    (det : |JointMixedVolume.linear p q b x u v| ≤ R * slope p q x ^ 3) :
    JointMixedGain.radius p q b x u v ≤ 65536*K^5*R := by
  let e := E 1
  let t := ⟪e,v⟫
  let y := v - t • e
  have gp := gap_pos off
  have kp := zero_lt_one.trans_le one
  have split : v = y + t • e := (sub_add_cancel ..).symm
  have small : JointMixedGain.radius p q b x u y ≤ 2*K^2*R :=
    transverse checks one off active h u v rp force
  have z := parallel off active one rp e (lower checks one off eq) u t v y split small det
  have le : 2*K^2*R ≤ 2*K^5*R := by gcongr; norm_num
  have len : ‖v‖ ≤ ‖y‖ + |t| := by
    have s := norm_add_le y (t • e)
    rwa [← split,norm_smul,Real.norm_eq_abs,show ‖e‖ = 1 from E.norm_eq_one _,mul_one] at s
  have a := (max_le_iff.mp small).1.trans le
  have b' := (max_le_iff.mp small).2.trans le
  have pos : 0 ≤ K^5 * R := by positivity
  apply max_le
  · refine (div_le_div_of_nonneg_right len gp.le).trans ?_
    rw [add_div]
    linarith only [a,z,pos]
  linarith only [b',pos]

theorem controlled (s : w ∈ singular p q Q) (live : JointMixedTube.ActiveLine q Q)
    (h : Frame (fderiv ℝ (field p (load q Q w.1)) w.2) E)
    (checks : Checks p (load q Q w.1) (Q-q) w.2 (E 1) (2^m)) :
    JointMixedIsolation.Controlled p q Q w (5*m+16) := by
  let a := load q Q w.1
  have gp := gap_pos s.2.1.1
  have sp : 0 < slope p a w.2 := slope_pos (live _ s.1) s.2.1.1
  intro u v
  let f := ‖JointMixedImpulse.linear p a (Q-q) w.2 u v‖
  let d := |JointMixedVolume.linear p a (Q-q) w.2 u v|
  let R := f / (gap p w.2 * slope p a w.2) + d / slope p a w.2 ^ 3
  have zf : 0 ≤ f := norm_nonneg _
  have zd : 0 ≤ d := abs_nonneg _
  have rp : 0 ≤ R := by unfold R; positivity
  have fs : f ≤ R * (gap p w.2 * slope p a w.2) :=
    (div_le_iff₀ (mul_pos gp sp)).mp (le_add_of_nonneg_right (by positivity))
  have ds : d ≤ R * slope p a w.2 ^ 3 :=
    (div_le_iff₀ (pow_pos sp _)).mp (le_add_of_nonneg_left (by positivity))
  refine (estimate checks (one_le_pow₀ (by norm_num)) s.2.1.1 (live _ s.1) h
    (axial s live h) u v rp fs ds).trans_eq ?_
  rw [pow_add,mul_comm 5 m,pow_mul]
  change 65536*((2:ℝ)^m)^5*R = ((2:ℝ)^m)^5 * 2^16 * R
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPhysical
