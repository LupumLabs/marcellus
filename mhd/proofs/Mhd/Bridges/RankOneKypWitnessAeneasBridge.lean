import Mhd.Bridges.RankOneKypWitnessPencilGrid

/-! The extracted grid witness checker refines the original real pencil. -/

open Aeneas Aeneas.Std Result
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace Mhd.RankOneKypWitnessAeneasBridge

open Matrix Mhd.RankOneKypWitness Mhd.RankOneKypWitnessArithmetic Mhd.RankOneKypWitnessPencilGrid
open Mhd.Generated.RankOneKypWitness.grid_witness.kernel

private theorem bind_ok_iff {α β : Type} {action : Result α} {next : α → Result β} {out : β} :
    (do let x ← action; next x) = .ok out ↔ ∃ x, action = .ok x ∧ next x = .ok out := by
  refine ⟨bind_eq_ok, ?_⟩
  rintro ⟨x, hx, hout⟩
  simpa only [hx, bind_tc_ok] using hout

private theorem ilt (x y : I128) : x < y ↔ x.val < y.val := Iff.rfl

private theorem ile (x y : I128) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

private abbrev RMat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Interpret an extracted rational pair over the reals. Successful replay validates its denominator. -/
noncomputable def ratioValue (r : Ratio) : ℝ := (r.num.val : ℝ) / r.den.val

private theorem det2_value {a b c d out : I128} (h : det2 a b c d = .ok out) :
    out.val = a.val * d.val - b.val * c.val := by
  simp only [det2, bind_ok_iff] at h
  obtain ⟨_, hp, _, hq, hs⟩ := h
  rw [sub_val hs, mul_val hp, mul_val hq]

private theorem det3_value {m : Symmetric4} {out : I128} (h : det3 m = .ok out) :
    out.val = m.a00.val * (m.a11.val * m.a22.val - m.a12.val * m.a12.val)
      - m.a01.val * (m.a01.val * m.a22.val - m.a12.val * m.a02.val)
      + m.a02.val * (m.a01.val * m.a12.val - m.a11.val * m.a02.val) := by
  simp only [det3, bind_ok_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  grind only [→ det2_value, → mul_val, → sub_val, → add_val]

private theorem det4_value {m : Symmetric4} {out : I128} (h : det4 m = .ok out) :
    (out.val : ℝ) = leadingMinor4 (matrix m) := by
  simp only [det4, bind_ok_iff] at h
  rcases h with
    ⟨_, h00, _, h01, _, h02, _, h03, _, h04, _, h05, _, h06, _, h07, _, h08, _, h09,
      _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, h16, _, h17, _, h18, _, h19,
      _, h20, _, h21, h22⟩
  simp [leadingMinor4, leadingMinor2, minor2, matrix, add_val h22, mul_val h21, det2_value h20, det2_value h19,
    sub_val h18, mul_val h17, det2_value h16, det2_value h15, add_val h14,
    mul_val h13, det2_value h12, det2_value h11, add_val h10, mul_val h09,
    det2_value h08, det2_value h07, sub_val h06, mul_val h05, det2_value h04,
    det2_value h03, mul_val h02, det2_value h01, det2_value h00]

private theorem positive_minors_sound {m : Symmetric4} (h : positive_minors m = .ok true) :
    (matrix m).PosDef := by
  simp only [positive_minors, bind_ok_iff, ok.injEq, Bool.and_eq_true, decide_eq_true_eq, ilt] at h
  obtain ⟨_, hp, _, hq, _, hr, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  rw [det2_value hp] at h1
  rw [det3_value hq] at h2
  apply posDef_of_positive_minors (matrix_isSymm m)
  · change 0 < (m.a00.val : ℝ)
    exact_mod_cast h0
  · change 0 < (m.a00.val : ℝ) * m.a11.val - (m.a01.val : ℝ) * m.a01.val
    exact_mod_cast h1
  · change 0 < (m.a00.val : ℝ) * ((m.a11.val : ℝ) * m.a22.val - (m.a12.val : ℝ) * m.a12.val)
      - (m.a01.val : ℝ) * ((m.a01.val : ℝ) * m.a22.val - (m.a12.val : ℝ) * m.a02.val)
      + (m.a02.val : ℝ) * ((m.a01.val : ℝ) * m.a12.val - (m.a11.val : ℝ) * m.a02.val)
    exact_mod_cast h2
  · rw [← det4_value hr]
    exact_mod_cast h3

private theorem denominator_pos {d cap : I128} (h : valid_denominator d cap = .ok true) :
    0 < d.val := by
  simp only [valid_denominator, ok.injEq, Bool.and_eq_true, decide_eq_true_eq, ilt] at h
  exact h.1

private structure Domain (w : Witness) : Prop where
  storage_den : 0 < w.u_den.val
  skew_den : 0 < w.skew_den.val
  t_den : 0 < w.t.den.val
  w_den : 0 < w.w.den.val
  rho_den : 0 < w.rho.den.val
  margin_den : 0 < w.margin.den.val
  t_lower : w.t.den.val < w.t.num.val
  t_upper : 3 * w.t.num.val < 4 * w.t.den.val
  w_pos : 0 < w.w.num.val
  rho_lower : w.rho.den.val < w.rho.num.val
  rho_upper : 5 * w.rho.num.val < 7 * w.rho.den.val
  margin_pos : 0 < w.margin.num.val

private theorem valid_parameters_domain {w : Witness} (h : valid_parameters w = .ok true) :
    Domain w := by
  simp only [valid_parameters, bind_ok_iff] at h
  obtain ⟨d, hd, e, he, t, ht, f, hf, r, hr, m, hm, h⟩ := h
  split at h
  · rename_i hall
    simp only [Bool.and_eq_true] at hall
    obtain ⟨⟨⟨⟨⟨hd', he'⟩, ht'⟩, hf'⟩, hr'⟩, hm'⟩ := hall
    subst d e t f r m
    simp only [bind_ok_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · rename_i hrat
      simp only [Bool.and_eq_true, decide_eq_true_eq, ilt, ile] at hrat
      obtain ⟨⟨⟨⟨⟨⟨⟨ht0, _⟩, hf0⟩, _⟩, hr0⟩, _⟩, hm0⟩, _⟩ := hrat
      simp only [bind_ok_iff] at h
      obtain ⟨_, ht1, _, ht2, _, hr1, _, hr2, _, _, _, _, _, _, _, _, _, _, h⟩ := h
      simp only [ok.injEq, Bool.and_eq_true, decide_eq_true_eq, ilt] at h
      obtain ⟨⟨⟨⟨ht3, hr3⟩, _⟩, _⟩, _⟩ := h
      rw [mul_val ht1, mul_val ht2] at ht3
      rw [mul_val hr1, mul_val hr2] at hr3
      exact ⟨denominator_pos hd, denominator_pos he, denominator_pos ht,
        denominator_pos hf, denominator_pos hr, denominator_pos hm,
        ht0, ht3, hf0, hr0, hr3, hm0⟩
    · simp at h
  · simp at h

private theorem upper_frequency_values {w rho v : Ratio} (h : upper_frequency w rho = .ok v) :
    v.num.val = w.num.val * rho.num.val ∧ v.den.val = w.den.val * rho.den.val := by
  simp only [upper_frequency, bind_ok_iff, ok.injEq] at h
  obtain ⟨_, hn, _, hd, rfl⟩ := h
  exact ⟨mul_val hn, mul_val hd⟩

private theorem objective_values {w rho j : Ratio} (h : objective w rho = .ok j) :
    j.num.val = 32 * w.num.val * w.num.val * rho.num.val * (7 * rho.den.val - 5 * rho.num.val) ∧
      j.den.val = w.den.val * w.den.val * rho.den.val * rho.den.val := by
  simp only [objective, bind_ok_iff, ok.injEq] at h
  rcases h with ⟨_, h0, _, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, rfl⟩
  exact ⟨by simp only [mul_val h6, mul_val h2, mul_val h1, mul_val h0,
      sub_val h5, mul_val h3, mul_val h4]; rfl,
    by simp only [mul_val h9, mul_val h8, mul_val h7]⟩


private theorem storage_grid_check {u grid : Symmetric4} {d sign diag : I128} {s c : ℝ}
    (hd : 0 < d.val) (hsgn : (sign.val : ℝ) = s)
    (hdiag : (diag.val : ℝ) + 4 = 268435456 * c)
    (hgrid : storage_grid u d sign diag = .ok grid) (hpos : (matrix grid).PosDef) :
    GridCheck (matrix grid + (4 : ℝ) • 1)
      ((s / d.val) • matrix u + c • 1) 268435456 1 := by
  have he := storage_grid_spec hd hgrid
  have diagonal {x y : I128} (h : StorageEntryError x d sign diag.val y) :
      |(y.val : ℝ) + 4 - 268435456 * (s / d.val * x.val + c)| ≤ 1 := by
    unfold StorageEntryError at h
    rw [hsgn] at h
    have heq : (y.val : ℝ) + 4 - 268435456 * (s / d.val * x.val + c) =
        (y.val : ℝ) - diag.val - 268435456 * (s * x.val / d.val) := by
      rw [mul_add, ← hdiag]
      ring
    rwa [heq]
  have off_diagonal {x y : I128} (h : StorageEntryError x d sign 0 y) :
      |(y.val : ℝ) - 268435456 * (s / d.val * x.val)| ≤ 1 := by
    unfold StorageEntryError at h
    rw [hsgn, Int.cast_zero, sub_zero, div_mul_eq_mul_div] at *
    exact h
  refine ⟨?_, ?_⟩
  · simpa only [mul_one, add_sub_cancel_right] using hpos
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix] <;>
      first
      | exact diagonal he.a00 | exact diagonal he.a11
      | exact diagonal he.a22 | exact diagonal he.a33
      | exact off_diagonal he.a01 | exact off_diagonal he.a02 | exact off_diagonal he.a03
      | exact off_diagonal he.a12 | exact off_diagonal he.a13 | exact off_diagonal he.a23

private theorem lower_storage {w : Witness} {m : Symmetric4} (d : Domain w)
    (h : storage_grid w.u w.u_den 1#i128 (-134217732)#i128 = .ok m)
    (hp : (matrix m).PosDef) :
    ((w.u_den.val : ℝ)⁻¹ • matrix w.u - (1 / 2 : ℝ) • 1).PosDef := by
  have hg := storage_grid_check d.storage_den (s := 1) (c := -(1 / 2)) (by rw [show (1#i128).val = 1 from rfl]; norm_num) (by norm_num) h hp
  have hsym := ((matrix_isSymm w.u).smul ((w.u_den.val : ℝ)⁻¹)).sub
    (Matrix.isSymm_one.smul (1 / 2 : ℝ))
  apply posDef_of_grid_entry_error (by norm_num : 0 < (268435456 : ℝ)) hsym
  simpa only [one_div, neg_smul, ← sub_eq_add_neg] using hg

private theorem upper_storage {w : Witness} {m : Symmetric4} (d : Domain w)
    (h : storage_grid w.u w.u_den (-1)#i128 536870908#i128 = .ok m)
    (hp : (matrix m).PosDef) :
    ((2 : ℝ) • 1 - (w.u_den.val : ℝ)⁻¹ • matrix w.u).PosDef := by
  have hg := storage_grid_check d.storage_den (s := -1) (c := 2) (by rw [show ((-1)#i128).val = -1 from rfl]; norm_num) (by norm_num) h hp
  have hsym := (Matrix.isSymm_one.smul (2 : ℝ)).sub
    ((matrix_isSymm w.u).smul ((w.u_den.val : ℝ)⁻¹))
  apply posDef_of_grid_entry_error (by norm_num : 0 < (268435456 : ℝ)) hsym
  simpa only [neg_div, one_div, neg_smul, add_comm, ← sub_eq_add_neg] using hg

private theorem scale_neg : -. SCALE = Result.ok (-268435456)#i128 := by unfold SCALE; rfl

private theorem half_scale_neg : (-268435456)#i128 / 2#i128 = Result.ok (-134217728)#i128 := by
  obtain ⟨q, hq, hqv⟩ := IScalar.div_spec (x := (-268435456)#i128) (y := 2#i128)
    (by decide) (by intro h; have hTwo := h.2; change (2 : ℤ) = -1 at hTwo; norm_num at hTwo)
  have hval : q = (-134217728)#i128 := IScalar.eq_of_val_eq (hqv.trans (by decide))
  simpa only [hval] using hq

private theorem lower_offset : (-134217728)#i128 - 4#i128 = Result.ok (-134217732)#i128 := by rfl

private theorem scale_double : 2#i128 * SCALE = Result.ok 536870912#i128 := by unfold SCALE; rfl

private theorem upper_offset : 536870912#i128 - 4#i128 = Result.ok 536870908#i128 := by rfl

private theorem replay_success {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) :
    ∃ l u gw gv : Symmetric4,
      Domain w ∧ storage_grid w.u w.u_den 1#i128 (-134217732)#i128 = .ok l ∧
      storage_grid w.u w.u_den (-1)#i128 536870908#i128 = .ok u ∧
      upper_frequency w.w w.rho = .ok audit.v ∧
      pencil_grid w w.w = .ok gw ∧ pencil_grid w audit.v = .ok gv ∧
      positive_minors l = .ok true ∧ positive_minors u = .ok true ∧
      positive_minors gw = .ok true ∧ positive_minors gv = .ok true ∧
      objective w.w w.rho = .ok audit.objective := by
  simp only [verify_witness, bind_ok_iff] at h
  obtain ⟨b, hb, h⟩ := h
  split at h
  · rename_i hb'
    subst b
    simp only [scale_neg, half_scale_neg, lower_offset, scale_double, upper_offset,
      bind_tc_ok, bind_ok_iff] at h
    obtain ⟨l, hl, u, hu, v, hv, gw, hgw, gv, hgv,
      _, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · simp only [bind_ok_iff] at h
      obtain ⟨bl, hbl, bu, hbu, h⟩ := h
      split at h
      · rename_i hpass
        simp only [Bool.and_eq_true] at hpass
        obtain ⟨hl', hu'⟩ := hpass
        subst bl bu
        simp only [bind_ok_iff] at h
        obtain ⟨bw, hbw, h⟩ := h
        split at h
        · rename_i hw'
          subst bw
          simp only [bind_ok_iff] at h
          obtain ⟨bv, hbv, h⟩ := h
          split at h
          · rename_i hv'
            subst bv
            simp only [bind_ok_iff, ok.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨j, hj, rfl⟩ := h
            exact ⟨l, u, gw, gv, valid_parameters_domain hb, hl, hu, hv, hgw, hgv,
              hbl, hbu, hbw, hbv, hj⟩
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h


/-- The symmetric storage matrix represented by a replay input. -/
noncomputable def storageValue (w : Witness) : RMat4 := (w.u_den.val : ℝ)⁻¹ • matrix w.u

private theorem frequency_value {w : Witness} {v : Ratio} (d : Domain w)
    (hv : upper_frequency w.w w.rho = .ok v) :
    0 < v.den.val ∧ ratioValue v = ratioValue w.w * ratioValue w.rho := by
  obtain ⟨hn, hd⟩ := upper_frequency_values hv
  refine ⟨hd ▸ Int.mul_pos d.w_den d.rho_den, ?_⟩
  simp only [ratioValue, hn, hd, Int.cast_mul, div_mul_div_comm]

private theorem objective_value {w : Witness} {j : Ratio} (d : Domain w)
    (hj : objective w.w w.rho = .ok j) :
    ratioValue j = 32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) := by
  have hw : (w.w.den.val : ℝ) ≠ 0 := by exact_mod_cast d.w_den.ne'
  have hr : (w.rho.den.val : ℝ) ≠ 0 := by exact_mod_cast d.rho_den.ne'
  obtain ⟨hn, hd⟩ := objective_values hj
  simp only [ratioValue, hn, hd, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  field_simp [hw, hr]

/-- Acceptance certifies strict storage and both original endpoint pencils at the declared
margin. The audit contains the exact upper frequency and objective of the same witness. -/
theorem verify_witness_sound {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) :
    StrictFeasible (storageValue w) ((w.a_num.val : ℝ) / w.skew_den.val)
      ((w.b_num.val : ℝ) / w.skew_den.val) (ratioValue w.w) (ratioValue w.rho)
      (ratioValue w.t) (ratioValue w.margin) ∧
    ratioValue audit.v = ratioValue w.w * ratioValue w.rho ∧
    ratioValue audit.objective =
      32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) := by
  obtain ⟨l, u, gw, gv, d, hl, hu, hv, hgw, hgv, hpl, hpu, hpw, hpv, hj⟩ := replay_success h
  obtain ⟨hvd, hv_eq⟩ := frequency_value d hv
  have htd : (0 : ℝ) < w.t.den.val := by exact_mod_cast d.t_den
  have hwd : (0 : ℝ) < w.w.den.val := by exact_mod_cast d.w_den
  have hrd : (0 : ℝ) < w.rho.den.val := by exact_mod_cast d.rho_den
  have hmd : (0 : ℝ) < w.margin.den.val := by exact_mod_cast d.margin_den
  have htn : (w.t.den.val : ℝ) < w.t.num.val := by exact_mod_cast d.t_lower
  have htu : 3 * (w.t.num.val : ℝ) < 4 * w.t.den.val := by exact_mod_cast d.t_upper
  have hrn : (w.rho.den.val : ℝ) < w.rho.num.val := by exact_mod_cast d.rho_lower
  have hru : 5 * (w.rho.num.val : ℝ) < 7 * w.rho.den.val := by exact_mod_cast d.rho_upper
  have hs : (storageValue w).IsSymm := (matrix_isSymm w.u).smul _
  have hlower : 1 < ratioValue w.t :=
    (lt_div_iff₀ htd).mpr (by simpa only [one_mul] using htn)
  have hupper : ratioValue w.t < 4 / 3 := (div_lt_iff₀ htd).mpr (by linarith only [htu])
  have hwpos : 0 < ratioValue w.w := div_pos (by exact_mod_cast d.w_pos) hwd
  have hrlower : 1 < ratioValue w.rho :=
    (lt_div_iff₀ hrd).mpr (by simpa only [one_mul] using hrn)
  have hrupper : ratioValue w.rho < 7 / 5 := (div_lt_iff₀ hrd).mpr (by linarith only [hru])
  have hmpos : 0 < ratioValue w.margin := div_pos (by exact_mod_cast d.margin_pos) hmd
  have pencil_pos {ω : Ratio} {grid : Symmetric4} (hden : 0 < ω.den.val)
      (hg : pencil_grid w ω = .ok grid) (hp : positive_minors grid = .ok true) :
      (Mhd.RankOneKypTraceGap.pencil (storageValue w)
        ((w.a_num.val : ℝ) / w.skew_den.val) ((w.b_num.val : ℝ) / w.skew_den.val)
        (ratioValue ω) (ratioValue w.t) - ratioValue w.margin • 1).PosDef := by
    apply posDef_of_grid_entry_error (by norm_num : 0 < (268435456 : ℝ))
      ((pencil_isSymm hs ..).sub (Matrix.isSymm_one.smul _))
    refine ⟨?_, pencil_grid_error d.storage_den d.skew_den hden d.t_den d.t_lower d.margin_den hg⟩
    have he : (4 : ℝ) * 6 = 24 := by norm_num
    simpa only [he, add_sub_cancel_right] using positive_minors_sound hp
  have hpencil_v := pencil_pos hvd hgv hpv
  rw [hv_eq] at hpencil_v
  exact ⟨⟨hs, hlower, hupper, hwpos, hrlower, hrupper, hmpos,
      lower_storage d hl (positive_minors_sound hpl),
      upper_storage d hu (positive_minors_sound hpu),
      pencil_pos d.w_den hgw hpw, hpencil_v⟩,
    hv_eq, objective_value d hj⟩

end Mhd.RankOneKypWitnessAeneasBridge
