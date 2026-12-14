/-
  Navier.HomPolyCapture.ContentReductionRefinement

  End-to-end refinement of the Charon/Aeneas-extracted homogeneous polynomial
  content-reduction verifier `hom_poly.kernel.check_content_reduction`, proving
  exact scaled-polynomial invariance over `ℝ` for every `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement
import Navier.HomPolyCapture.ElevateRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement

namespace Navier.HomPolyCapture.ContentReductionRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem mag4Val_make4_eq_u512Val_of_hi_zero
    (prod : Array U64 8#usize)
    (h4 : prod.val[(4#usize).val]'(by have := prod.property; scalar_tac) = 0#u64)
    (h5 : prod.val[(5#usize).val]'(by have := prod.property; scalar_tac) = 0#u64)
    (h6 : prod.val[(6#usize).val]'(by have := prod.property; scalar_tac) = 0#u64)
    (h7 : prod.val[(7#usize).val]'(by have := prod.property; scalar_tac) = 0#u64) :
    mag4Val (Array.make 4#usize
      [prod.val[(0#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(1#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(2#usize).val]'(by have := prod.property; scalar_tac),
       prod.val[(3#usize).val]'(by have := prod.property; scalar_tac)]) =
      u512Val prod := by
  have hlen : prod.val.length = 8 := by have := prod.property; scalar_tac
  have hlo :
      mag4Val (Array.make 4#usize
        [prod.val[(0#usize).val]'(by scalar_tac),
         prod.val[(1#usize).val]'(by scalar_tac),
         prod.val[(2#usize).val]'(by scalar_tac),
         prod.val[(3#usize).val]'(by scalar_tac)]) =
        (prod.val[(0#usize).val]'(by scalar_tac)).val +
        (prod.val[(1#usize).val]'(by scalar_tac)).val * 2 ^ 64 +
        (prod.val[(2#usize).val]'(by scalar_tac)).val * 2 ^ 128 +
        (prod.val[(3#usize).val]'(by scalar_tac)).val * 2 ^ 192 := by
    rw [mag4Val_eq_prefixVal]
    unfold prefixVal limbVal
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change ((([prod.val[(0#usize).val]'(by scalar_tac),
               prod.val[(1#usize).val]'(by scalar_tac),
               prod.val[(2#usize).val]'(by scalar_tac),
               prod.val[(3#usize).val]'(by scalar_tac)][0]?).map (·.val)).getD 0) * 2 ^ (64 * 0) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac)][1]?).map (·.val)).getD 0) * 2 ^ (64 * 1) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac)][2]?).map (·.val)).getD 0) * 2 ^ (64 * 2) +
      ((([prod.val[(0#usize).val]'(by scalar_tac),
          prod.val[(1#usize).val]'(by scalar_tac),
          prod.val[(2#usize).val]'(by scalar_tac),
          prod.val[(3#usize).val]'(by scalar_tac)][3]?).map (·.val)).getD 0) * 2 ^ (64 * 3) = _
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
    ring
  rw [hlo]
  unfold u512Val prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : (0#usize).val = 0 := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h2 : (2#usize).val = 2 := by scalar_tac
  have h3 : (3#usize).val = 3 := by scalar_tac
  have h4' : (4#usize).val = 4 := by scalar_tac
  have h5' : (5#usize).val = 5 := by scalar_tac
  have h6' : (6#usize).val = 6 := by scalar_tac
  have h7' : (7#usize).val = 7 := by scalar_tac
  have hv0 : limbVal prod 0 = (prod.val[(0#usize).val]'(by scalar_tac)).val := by
    simp only [h0]; exact limbVal_eq_getElem prod (by omega)
  have hv1 : limbVal prod 1 = (prod.val[(1#usize).val]'(by scalar_tac)).val := by
    simp only [h1]; exact limbVal_eq_getElem prod (by omega)
  have hv2 : limbVal prod 2 = (prod.val[(2#usize).val]'(by scalar_tac)).val := by
    simp only [h2]; exact limbVal_eq_getElem prod (by omega)
  have hv3 : limbVal prod 3 = (prod.val[(3#usize).val]'(by scalar_tac)).val := by
    simp only [h3]; exact limbVal_eq_getElem prod (by omega)
  have hv4 : limbVal prod 4 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 4) (by omega)
    have hget : prod.val[4]'(by omega) = prod.val[(4#usize).val]'(by scalar_tac) := by simp only [h4']
    rw [heq, hget, h4]; rfl
  have hv5 : limbVal prod 5 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 5) (by omega)
    have hget : prod.val[5]'(by omega) = prod.val[(5#usize).val]'(by scalar_tac) := by simp only [h5']
    rw [heq, hget, h5]; rfl
  have hv6 : limbVal prod 6 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 6) (by omega)
    have hget : prod.val[6]'(by omega) = prod.val[(6#usize).val]'(by scalar_tac) := by simp only [h6']
    rw [heq, hget, h6]; rfl
  have hv7 : limbVal prod 7 = 0 := by
    have heq := limbVal_eq_getElem prod (k := 7) (by omega)
    have hget : prod.val[7]'(by omega) = prod.val[(7#usize).val]'(by scalar_tac) := by simp only [h7']
    rw [heq, hget, h7]; rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  ring

private theorem check_mul_eq_mag4_block
    (x g target : Array U64 4#usize) (st : hom_poly.kernel.HomStatus) :
    (do
      let prod ← hom_poly.kernel.mul_mag4_full x g
      let i1 ← Array.index_usize prod 4#usize
      if i1 != 0#u64 then ok hom_poly.kernel.HomStatus.EqualityFailed
      else
        let i2 ← Array.index_usize prod 5#usize
        if i2 != 0#u64 then ok hom_poly.kernel.HomStatus.EqualityFailed
        else
          let i3 ← Array.index_usize prod 6#usize
          if i3 != 0#u64 then ok hom_poly.kernel.HomStatus.EqualityFailed
          else
            let i4 ← Array.index_usize prod 7#usize
            if i4 != 0#u64 then ok hom_poly.kernel.HomStatus.EqualityFailed
            else
              let i5 ← Array.index_usize prod 0#usize
              let i6 ← Array.index_usize prod 1#usize
              let i7 ← Array.index_usize prod 2#usize
              let i8 ← Array.index_usize prod 3#usize
              let i9 ← hom_poly.kernel.cmp_mag4 (Array.make 4#usize [i5, i6, i7, i8]) target
              if i9 != 0#i8 then ok hom_poly.kernel.HomStatus.EqualityFailed
              else ok st)
      ⦃ out => out = hom_poly.kernel.HomStatus.Ok →
          st = hom_poly.kernel.HomStatus.Ok ∧ mag4Val target = mag4Val x * mag4Val g ⦄ := by
  obtain ⟨prod, hmul_call, hmul_eq⟩ := spec_imp_exists (mul_mag4_full_spec x g)
  have hlen : prod.val.length = 8 := by have := prod.property; scalar_tac
  rw [hmul_call, bind_tc_ok]
  rw [array_index_usize_eq prod 4#usize (by scalar_tac), bind_tc_ok]
  by_cases h4 : prod.val[(4#usize).val]'(by scalar_tac) ≠ 0#u64
  · rw [if_pos (bne_iff_ne.mpr h4), WP.spec_ok]; intro h; cases h
  · push Not at h4
    rw [if_neg (by rw [h4]; decide)]
    rw [array_index_usize_eq prod 5#usize (by scalar_tac), bind_tc_ok]
    by_cases h5 : prod.val[(5#usize).val]'(by scalar_tac) ≠ 0#u64
    · rw [if_pos (bne_iff_ne.mpr h5), WP.spec_ok]; intro h; cases h
    · push Not at h5
      rw [if_neg (by rw [h5]; decide)]
      rw [array_index_usize_eq prod 6#usize (by scalar_tac), bind_tc_ok]
      by_cases h6 : prod.val[(6#usize).val]'(by scalar_tac) ≠ 0#u64
      · rw [if_pos (bne_iff_ne.mpr h6), WP.spec_ok]; intro h; cases h
      · push Not at h6
        rw [if_neg (by rw [h6]; decide)]
        rw [array_index_usize_eq prod 7#usize (by scalar_tac), bind_tc_ok]
        by_cases h7 : prod.val[(7#usize).val]'(by scalar_tac) ≠ 0#u64
        · rw [if_pos (bne_iff_ne.mpr h7), WP.spec_ok]; intro h; cases h
        · push Not at h7
          rw [if_neg (by rw [h7]; decide)]
          rw [array_index_usize_eq prod 0#usize (by scalar_tac), bind_tc_ok]
          rw [array_index_usize_eq prod 1#usize (by scalar_tac), bind_tc_ok]
          rw [array_index_usize_eq prod 2#usize (by scalar_tac), bind_tc_ok]
          rw [array_index_usize_eq prod 3#usize (by scalar_tac), bind_tc_ok]
          set lo := Array.make 4#usize
            [prod.val[(0#usize).val]'(by scalar_tac),
             prod.val[(1#usize).val]'(by scalar_tac),
             prod.val[(2#usize).val]'(by scalar_tac),
             prod.val[(3#usize).val]'(by scalar_tac)]
          obtain ⟨ord, hcmp_call, _, hcmp_eq, _⟩ := spec_imp_exists (cmp_mag4_spec lo target)
          rw [hcmp_call, bind_tc_ok]
          by_cases hord : ord ≠ 0#i8
          · rw [if_pos (bne_iff_ne.mpr hord), WP.spec_ok]; intro h; cases h
          · push Not at hord
            rw [if_neg (by simp [hord]), WP.spec_ok]
            intro hst
            have hlo_eq : mag4Val lo = mag4Val target := hcmp_eq.mp (by rw [hord]; rfl)
            have hlo_u512 : mag4Val lo = u512Val prod :=
              mag4Val_make4_eq_u512Val_of_hi_zero prod h4 h5 h6 h7
            exact ⟨hst, by omega⟩

/-- Exact loop refinement for `hom_poly.kernel.check_content_reduction_loop`. -/
theorem check_content_reduction_loop_spec
    (deg : Usize) (hdeg : deg.val ≤ 32)
    (rawCoeffs redCoeffs : Array hom_poly.kernel.I256 33#usize)
    (factor_g : Array U64 4#usize) :
    hom_poly.kernel.check_content_reduction_loop deg rawCoeffs redCoeffs factor_g
      hom_poly.kernel.HomStatus.Ok 0#usize ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          ∀ k ≤ deg.val,
            i256Val (coeffAt rawCoeffs k) =
              i256Val (coeffAt redCoeffs k) * (mag4Val factor_g : ℤ) ⦄ := by
  unfold hom_poly.kernel.check_content_reduction_loop
  have hlenr : rawCoeffs.val.length = 33 := by have := rawCoeffs.property; scalar_tac
  have hlend : redCoeffs.val.length = 33 := by have := redCoeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, k) : hom_poly.kernel.HomStatus × Usize) => deg.val + 1 - k.val)
    (inv := fun ((st, k) : hom_poly.kernel.HomStatus × Usize) =>
      k.val ≤ deg.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ j < k.val,
          i256Val (coeffAt rawCoeffs j) =
            i256Val (coeffAt redCoeffs j) * (mag4Val factor_g : ℤ)))
    (post := fun (st : hom_poly.kernel.HomStatus) =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ k ≤ deg.val,
          i256Val (coeffAt rawCoeffs k) =
            i256Val (coeffAt redCoeffs k) * (mag4Val factor_g : ℤ))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨st, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.check_content_reduction_loop.body
    dsimp only
    by_cases hle : k ≤ deg
    · rw [if_pos hle]
      have hk_le_d : k.val ≤ deg.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
      rw [homStatus_eq_ok_spec st, bind_tc_ok]
      cases hst_b : isHomOk st with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, fun hok => ?_⟩, by omega⟩
        have ht := (isHomOk_eq_true_iff st).mpr hok
        rw [hst_b] at ht; cases ht
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff st).mp hst_b
        rw [array_index_usize_eq rawCoeffs k (by omega), bind_tc_ok,
          array_index_usize_eq redCoeffs k (by omega), bind_tc_ok]
        set rc := rawCoeffs.val[k.val]'(by omega)
        set dc := redCoeffs.val[k.val]'(by omega)
        have hrc_eq : coeffAt rawCoeffs k.val = rc := coeffAt_eq_getElem rawCoeffs (by omega)
        have hdc_eq : coeffAt redCoeffs k.val = dc := coeffAt_eq_getElem redCoeffs (by omega)
        obtain ⟨rz, hrz_call, hrz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec rc)
        obtain ⟨dz, hdz_call, hdz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec dc)
        rw [hrz_call, bind_tc_ok, hdz_call, bind_tc_ok]
        cases rz <;> cases dz
        · -- both nonzero
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hneg : rc.negative ≠ dc.negative
          · rw [if_pos (bne_iff_ne.mpr hneg), bind_tc_ok, hk1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          · push Not at hneg
            rw [if_neg (by simp [hneg])]
            obtain ⟨st1, hblk_call, hblk_post⟩ :=
              spec_imp_exists (check_mul_eq_mag4_block dc.limbs factor_g rc.limbs st)
            rw [hblk_call, bind_tc_ok, hk1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            refine ⟨⟨by omega, fun hok1 j hj => ?_⟩, by omega⟩
            obtain ⟨_, hmag_eq⟩ := hblk_post hok1
            by_cases hjk : j = k.val
            · subst hjk
              rw [hrc_eq, hdc_eq]
              unfold i256Val
              have hmag_z : (mag4Val rc.limbs : ℤ) = (mag4Val dc.limbs : ℤ) * (mag4Val factor_g : ℤ) := by
                exact_mod_cast hmag_eq
              rw [hneg, hmag_z]
              cases dc.negative <;> simp [neg_mul]
            · exact hinv hst_ok j (by omega)
        · -- rz = false, dz = true
          simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
            bind_tc_ok]
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        · -- rz = true, dz = false
          simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
            bind_tc_ok]
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        · -- both zero
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          have hr0 : mag4Val rc.limbs = 0 := hrz_iff.mp rfl
          have hd0 : mag4Val dc.limbs = 0 := hdz_iff.mp rfl
          refine ⟨⟨by omega, fun hok j hj => ?_⟩, by omega⟩
          by_cases hjk : j = k.val
          · subst hjk
            rw [hrc_eq, hdc_eq]
            unfold i256Val
            simp [hr0, hd0]
          · exact hinv hok j (by omega)
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_gt : deg.val < k.val := by
        have : ¬ k.val ≤ deg.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      exact fun hok j hj => hinv hok j (by omega)
  · exact ⟨by scalar_tac, fun _ j hj => by scalar_tac⟩

/-- End-to-end Rust-to-`ℝ` scaled-polynomial invariance theorem for
    `hom_poly.kernel.check_content_reduction`:
    whenever the extracted Rust kernel returns `HomStatus.Ok`, both scales and
    the common factor are strictly positive, `raw_scale = red_scale * factor_g`,
    every coefficient satisfies `raw[k] = reduced[k] * factor_g`, and the scaled
    homogeneous Bernstein polynomials evaluate identically at EVERY `u : ℝ`. -/
theorem check_content_reduction_sound_end_to_end
    (raw1 : hom_poly.kernel.HomPoly) (raw_scale : Array U64 4#usize)
    (reduced : hom_poly.kernel.HomPoly) (red_scale : Array U64 4#usize)
    (factor_g : Array U64 4#usize)
    (hcall : hom_poly.kernel.check_content_reduction raw1 raw_scale reduced red_scale factor_g =
      ok hom_poly.kernel.HomStatus.Ok) :
    raw1.degree = reduced.degree ∧
    0 < mag4Val raw_scale ∧
    0 < mag4Val red_scale ∧
    0 < mag4Val factor_g ∧
    mag4Val raw_scale = mag4Val red_scale * mag4Val factor_g ∧
    (∀ k ≤ raw1.degree.val,
      i256Val (polyCoeff raw1 k) = i256Val (polyCoeff reduced k) * (mag4Val factor_g : ℤ)) ∧
    (∀ u : ℝ,
      homEval raw1.degree.val (fun k => (i256Val (polyCoeff raw1 k) : ℝ)) u /
          (mag4Val raw_scale : ℝ) =
        homEval reduced.degree.val (fun k => (i256Val (polyCoeff reduced k) : ℝ)) u /
          (mag4Val red_scale : ℝ)) := by
  unfold hom_poly.kernel.check_content_reduction at hcall
  obtain ⟨s1, hs1_call, hs1_post⟩ := spec_imp_exists (validate_hom_poly_spec raw1)
  rw [hs1_call, bind_tc_ok, homStatus_ne_ok_spec s1, bind_tc_ok] at hcall
  cases hs1_b : isHomOk s1 with
  | false =>
    rw [hs1_b] at hcall
    simp only [Bool.not_false, ↓reduceIte, ok.injEq] at hcall
    have ht := (isHomOk_eq_true_iff s1).mpr hcall
    rw [hs1_b] at ht; cases ht
  | true =>
    rw [hs1_b] at hcall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have hs1_ok : s1 = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff s1).mp hs1_b
    have hdeg_le : raw1.degree.val ≤ 32 := (hs1_post hs1_ok).1
    obtain ⟨s2, hs2_call, _⟩ := spec_imp_exists (validate_hom_poly_spec reduced)
    rw [hs2_call, bind_tc_ok, homStatus_ne_ok_spec s2, bind_tc_ok] at hcall
    cases hs2_b : isHomOk s2 with
    | false =>
      rw [hs2_b] at hcall
      simp only [Bool.not_false, ↓reduceIte, ok.injEq] at hcall
      have ht := (isHomOk_eq_true_iff s2).mpr hcall
      rw [hs2_b] at ht; cases ht
    | true =>
      rw [hs2_b] at hcall
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      by_cases hdeg_ne : raw1.degree ≠ reduced.degree
      · rw [if_pos (bne_iff_ne.mpr hdeg_ne)] at hcall; cases hcall
      · push Not at hdeg_ne
        rw [if_neg (by simp [hdeg_ne])] at hcall
        let zero4 := Array.repeat 4#usize 0#u64
        have hz4 : mag4Val zero4 = 0 := by
          rw [mag4Val_eq_prefixVal]; exact prefixVal_repeat_zero 4
        obtain ⟨c1, hc1_call, _, hc1_eq, _⟩ := spec_imp_exists (cmp_mag4_spec raw_scale zero4)
        rw [hc1_call, bind_tc_ok] at hcall
        by_cases h10 : c1 = 0#i8
        · rw [if_pos h10] at hcall; cases hcall
        · rw [if_neg h10] at hcall
          have hraw_pos : 0 < mag4Val raw_scale := by
            have hne : mag4Val raw_scale ≠ 0 := by
              intro h0
              have hc0 : c1.val = 0 := hc1_eq.mpr (by omega)
              exact h10 (IScalar.eq_of_val_eq (by simpa using hc0))
            omega
          obtain ⟨c2, hc2_call, _, hc2_eq, _⟩ := spec_imp_exists (cmp_mag4_spec red_scale zero4)
          rw [hc2_call, bind_tc_ok] at hcall
          by_cases h20 : c2 = 0#i8
          · rw [if_pos h20] at hcall; cases hcall
          · rw [if_neg h20] at hcall
            have hred_pos : 0 < mag4Val red_scale := by
              have hne : mag4Val red_scale ≠ 0 := by
                intro h0
                have hc0 : c2.val = 0 := hc2_eq.mpr (by omega)
                exact h20 (IScalar.eq_of_val_eq (by simpa using hc0))
              omega
            obtain ⟨c3, hc3_call, _, hc3_eq, _⟩ := spec_imp_exists (cmp_mag4_spec factor_g zero4)
            rw [hc3_call, bind_tc_ok] at hcall
            by_cases h30 : c3 = 0#i8
            · rw [if_pos h30] at hcall; cases hcall
            · rw [if_neg h30] at hcall
              have hg_pos : 0 < mag4Val factor_g := by
                have hne : mag4Val factor_g ≠ 0 := by
                  intro h0
                  have hc0 : c3.val = 0 := hc3_eq.mpr (by omega)
                  exact h30 (IScalar.eq_of_val_eq (by simpa using hc0))
                omega
              obtain ⟨sp, hsp_call, hsp_eq⟩ := spec_imp_exists (mul_mag4_full_spec red_scale factor_g)
              have hlen_sp : sp.val.length = 8 := by have := sp.property; scalar_tac
              rw [hsp_call, bind_tc_ok] at hcall
              rw [array_index_usize_eq sp 4#usize (by scalar_tac), bind_tc_ok] at hcall
              by_cases h4 : sp.val[(4#usize).val]'(by scalar_tac) ≠ 0#u64
              · rw [if_pos (bne_iff_ne.mpr h4)] at hcall; cases hcall
              · push Not at h4
                rw [if_neg (by rw [h4]; decide)] at hcall
                rw [array_index_usize_eq sp 5#usize (by scalar_tac), bind_tc_ok] at hcall
                by_cases h5 : sp.val[(5#usize).val]'(by scalar_tac) ≠ 0#u64
                · rw [if_pos (bne_iff_ne.mpr h5)] at hcall; cases hcall
                · push Not at h5
                  rw [if_neg (by rw [h5]; decide)] at hcall
                  rw [array_index_usize_eq sp 6#usize (by scalar_tac), bind_tc_ok] at hcall
                  by_cases h6 : sp.val[(6#usize).val]'(by scalar_tac) ≠ 0#u64
                  · rw [if_pos (bne_iff_ne.mpr h6)] at hcall; cases hcall
                  · push Not at h6
                    rw [if_neg (by rw [h6]; decide)] at hcall
                    rw [array_index_usize_eq sp 7#usize (by scalar_tac), bind_tc_ok] at hcall
                    by_cases h7 : sp.val[(7#usize).val]'(by scalar_tac) ≠ 0#u64
                    · rw [if_pos (bne_iff_ne.mpr h7)] at hcall; cases hcall
                    · push Not at h7
                      rw [if_neg (by rw [h7]; decide)] at hcall
                      rw [array_index_usize_eq sp 0#usize (by scalar_tac), bind_tc_ok] at hcall
                      rw [array_index_usize_eq sp 1#usize (by scalar_tac), bind_tc_ok] at hcall
                      rw [array_index_usize_eq sp 2#usize (by scalar_tac), bind_tc_ok] at hcall
                      rw [array_index_usize_eq sp 3#usize (by scalar_tac), bind_tc_ok] at hcall
                      set lo := Array.make 4#usize
                        [sp.val[(0#usize).val]'(by scalar_tac),
                         sp.val[(1#usize).val]'(by scalar_tac),
                         sp.val[(2#usize).val]'(by scalar_tac),
                         sp.val[(3#usize).val]'(by scalar_tac)]
                      obtain ⟨c4, hc4_call, _, hc4_eq, _⟩ :=
                        spec_imp_exists (cmp_mag4_spec lo raw_scale)
                      rw [hc4_call, bind_tc_ok] at hcall
                      by_cases h40 : c4 ≠ 0#i8
                      · rw [if_pos (bne_iff_ne.mpr h40)] at hcall; cases hcall
                      · push Not at h40
                        rw [if_neg (by simp [h40])] at hcall
                        have hscale_eq : mag4Val raw_scale = mag4Val red_scale * mag4Val factor_g := by
                          have h1 := hc4_eq.mp (by rw [h40]; rfl)
                          have h2 := mag4Val_make4_eq_u512Val_of_hi_zero sp h4 h5 h6 h7
                          rw [← h1, h2, hsp_eq]
                        obtain ⟨st_fin, hloop_call, hloop_post⟩ := spec_imp_exists
                          (check_content_reduction_loop_spec raw1.degree hdeg_le
                            raw1.coeffs reduced.coeffs factor_g)
                        rw [hloop_call] at hcall
                        cases hcall
                        have hcoeff := hloop_post rfl
                        refine ⟨hdeg_ne, hraw_pos, hred_pos, hg_pos, hscale_eq, hcoeff, ?_⟩
                        intro u
                        have hnum_eq :
                            homEval raw1.degree.val (fun k => (i256Val (polyCoeff raw1 k) : ℝ)) u =
                              homEval reduced.degree.val
                                (fun k => (i256Val (polyCoeff reduced k) : ℝ)) u *
                                (mag4Val factor_g : ℝ) := by
                          rw [← hdeg_ne]
                          unfold homEval
                          rw [Finset.sum_mul]
                          refine Finset.sum_congr rfl fun k hk => ?_
                          have hkd : k ≤ raw1.degree.val :=
                            Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                          have hk_eq : (i256Val (polyCoeff raw1 k) : ℝ) =
                              (i256Val (polyCoeff reduced k) : ℝ) * (mag4Val factor_g : ℝ) := by
                            change (i256Val (coeffAt raw1.coeffs k) : ℝ) =
                              (i256Val (coeffAt reduced.coeffs k) : ℝ) * (mag4Val factor_g : ℝ)
                            rw [hcoeff k hkd]
                            push_cast
                            rfl
                          dsimp only
                          rw [hk_eq]
                          ring
                        have hscale_r : (mag4Val raw_scale : ℝ) =
                            (mag4Val red_scale : ℝ) * (mag4Val factor_g : ℝ) := by
                          exact_mod_cast hscale_eq
                        have hred_ne : (mag4Val red_scale : ℝ) ≠ 0 := by exact_mod_cast hred_pos.ne'
                        have hg_ne : (mag4Val factor_g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
                        rw [hnum_eq, hscale_r]
                        field_simp [hred_ne, hg_ne]

end Navier.HomPolyCapture.ContentReductionRefinement
