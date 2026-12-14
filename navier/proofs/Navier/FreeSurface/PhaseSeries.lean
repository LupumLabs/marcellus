import Navier.FreeSurface.PhaseSource

/-! Exact execution of the sixteen rounded Taylor updates and signed sums. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfacePhaseSource

namespace Navier.FreeSurface.PhaseSource

open PhaseModel

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem constant_divisor (factor divisor : Std.U128)
    (meaning : factor.val * free_surface.phase.SCALE.val = divisor.val) :
    factor * free_surface.phase.SCALE = ok divisor := by
  obtain ⟨actual, called, value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := factor) (y := free_surface.phase.SCALE) (by
      rw [meaning]
      have := divisor.bv.isLt
      scalar_tac))
  have same : actual = divisor := by scalar_tac
  simpa only [same] using called

private theorem bounded_add (left right : Std.I64) (count : ℕ) (countBound : count ≤ 8)
    (leftLower : -((count : ℤ) * scale) ≤ left.val) (leftUpper : left.val ≤ (count : ℤ) * scale)
    (rightLower : 0 ≤ right.val) (rightUpper : right.val ≤ scale) :
    ∃ value, left + right = ok value ∧ value.val = left.val + right.val ∧
      -(((count : ℤ) + 1) * scale) ≤ value.val ∧ value.val ≤ ((count : ℤ) + 1) * scale := by
  have lower : -(((count : ℤ) + 1) * scale) ≤ left.val + right.val := by
    linarith only [leftLower, leftUpper, rightLower, rightUpper]
  have upper : left.val + right.val ≤ ((count : ℤ) + 1) * scale := by
    linarith only [leftLower, leftUpper, rightLower, rightUpper]
  have countInteger : (count : ℤ) ≤ 8 := by exact_mod_cast countBound
  obtain ⟨value, called, meaning⟩ := spec_imp_exists
    (Std.I64.add_spec (x := left) (y := right)
      (by
        rw [Std.I64.min_eq]
        exact le_trans (by norm_num [scale]; omega) lower)
      (by
        rw [Std.I64.max_eq]
        exact le_trans upper (by norm_num [scale]; omega)))
  exact ⟨value, called, meaning, by rw [meaning]; exact lower, by rw [meaning]; exact upper⟩

private theorem bounded_sub (left right : Std.I64) (count : ℕ) (countBound : count ≤ 8)
    (leftLower : -((count : ℤ) * scale) ≤ left.val) (leftUpper : left.val ≤ (count : ℤ) * scale)
    (rightLower : 0 ≤ right.val) (rightUpper : right.val ≤ scale) :
    ∃ value, left - right = ok value ∧ value.val = left.val - right.val ∧
      -(((count : ℤ) + 1) * scale) ≤ value.val ∧ value.val ≤ ((count : ℤ) + 1) * scale := by
  have lower : -(((count : ℤ) + 1) * scale) ≤ left.val - right.val := by
    linarith only [leftLower, leftUpper, rightLower, rightUpper]
  have upper : left.val - right.val ≤ ((count : ℤ) + 1) * scale := by
    linarith only [leftLower, leftUpper, rightLower, rightUpper]
  have countInteger : (count : ℤ) ≤ 8 := by exact_mod_cast countBound
  obtain ⟨value, called, meaning⟩ := spec_imp_exists
    (Std.I64.sub_spec (x := left) (y := right)
      (by
        rw [Std.I64.min_eq]
        exact le_trans (by norm_num [scale]; omega) lower)
      (by
        rw [Std.I64.max_eq]
        exact le_trans upper (by norm_num [scale]; omega)))
  exact ⟨value, called, meaning, by rw [meaning]; exact lower, by rw [meaning]; exact upper⟩

theorem octant_series_total (angle square : Std.U128)
    (angleBound : angle.val ≤ scale) (squareBound : square.val ≤ scale) :
    ∃ pair, free_surface.phase.octant_series angle square = ok pair ∧
      (arrayWord pair 0).val = series scale square.val 1 ∧
      (arrayWord pair 1).val = series angle.val square.val 2 ∧
      0 ≤ (arrayWord pair 0).val ∧ (arrayWord pair 0).val ≤ scale ∧
      0 ≤ (arrayWord pair 1).val ∧ (arrayWord pair 1).val ≤ scale := by
  have scaleValue : free_surface.phase.SCALE.val = scale := by norm_num [free_surface.phase.SCALE, scale]
  have c1divisor : 2#u128 * free_surface.phase.SCALE = ok 562949953421312#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c1, c1call, c1value, c1decreases⟩ :=
    next_term_total free_surface.phase.SCALE square 562949953421312#u128 (by rw [scaleValue]) squareBound (by norm_num [scale])
  have c1bound : c1.val ≤ scale := c1decreases.trans (by rw [scaleValue])
  have c1model : c1.val = term scale square.val 1 1 := by
    simpa [term, denominator, scale, scaleValue] using c1value
  have c2divisor : 12#u128 * free_surface.phase.SCALE = ok 3377699720527872#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c2, c2call, c2value, c2decreases⟩ :=
    next_term_total c1 square 3377699720527872#u128 c1bound squareBound (by norm_num [scale])
  have c2bound : c2.val ≤ scale := c2decreases.trans c1bound
  have c2model : c2.val = term scale square.val 1 2 := by
    simpa [term, denominator, scale, c1model] using c2value
  have c3divisor : 30#u128 * free_surface.phase.SCALE = ok 8444249301319680#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c3, c3call, c3value, c3decreases⟩ :=
    next_term_total c2 square 8444249301319680#u128 c2bound squareBound (by norm_num [scale])
  have c3bound : c3.val ≤ scale := c3decreases.trans c2bound
  have c3model : c3.val = term scale square.val 1 3 := by
    simpa [term, denominator, scale, c2model] using c3value
  have c4divisor : 56#u128 * free_surface.phase.SCALE = ok 15762598695796736#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c4, c4call, c4value, c4decreases⟩ :=
    next_term_total c3 square 15762598695796736#u128 c3bound squareBound (by norm_num [scale])
  have c4bound : c4.val ≤ scale := c4decreases.trans c3bound
  have c4model : c4.val = term scale square.val 1 4 := by
    simpa [term, denominator, scale, c3model] using c4value
  have c5divisor : 90#u128 * free_surface.phase.SCALE = ok 25332747903959040#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c5, c5call, c5value, c5decreases⟩ :=
    next_term_total c4 square 25332747903959040#u128 c4bound squareBound (by norm_num [scale])
  have c5bound : c5.val ≤ scale := c5decreases.trans c4bound
  have c5model : c5.val = term scale square.val 1 5 := by
    simpa [term, denominator, scale, c4model] using c5value
  have c6divisor : 132#u128 * free_surface.phase.SCALE = ok 37154696925806592#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c6, c6call, c6value, c6decreases⟩ :=
    next_term_total c5 square 37154696925806592#u128 c5bound squareBound (by norm_num [scale])
  have c6bound : c6.val ≤ scale := c6decreases.trans c5bound
  have c6model : c6.val = term scale square.val 1 6 := by
    simpa [term, denominator, scale, c5model] using c6value
  have c7divisor : 182#u128 * free_surface.phase.SCALE = ok 51228445761339392#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c7, c7call, c7value, c7decreases⟩ :=
    next_term_total c6 square 51228445761339392#u128 c6bound squareBound (by norm_num [scale])
  have c7bound : c7.val ≤ scale := c7decreases.trans c6bound
  have c7model : c7.val = term scale square.val 1 7 := by
    simpa [term, denominator, scale, c6model] using c7value
  have c8divisor : 240#u128 * free_surface.phase.SCALE = ok 67553994410557440#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨c8, c8call, c8value, c8decreases⟩ :=
    next_term_total c7 square 67553994410557440#u128 c7bound squareBound (by norm_num [scale])
  have c8bound : c8.val ≤ scale := c8decreases.trans c7bound
  have c8model : c8.val = term scale square.val 1 8 := by
    simpa [term, denominator, scale, c7model] using c8value
  have s1divisor : 6#u128 * free_surface.phase.SCALE = ok 1688849860263936#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s1, s1call, s1value, s1decreases⟩ :=
    next_term_total angle square 1688849860263936#u128 angleBound squareBound (by norm_num [scale])
  have s1bound : s1.val ≤ scale := s1decreases.trans angleBound
  have s1model : s1.val = term angle.val square.val 2 1 := by
    simpa [term, denominator, scale] using s1value
  have s2divisor : 20#u128 * free_surface.phase.SCALE = ok 5629499534213120#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s2, s2call, s2value, s2decreases⟩ :=
    next_term_total s1 square 5629499534213120#u128 s1bound squareBound (by norm_num [scale])
  have s2bound : s2.val ≤ scale := s2decreases.trans s1bound
  have s2model : s2.val = term angle.val square.val 2 2 := by
    simpa [term, denominator, scale, s1model] using s2value
  have s3divisor : 42#u128 * free_surface.phase.SCALE = ok 11821949021847552#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s3, s3call, s3value, s3decreases⟩ :=
    next_term_total s2 square 11821949021847552#u128 s2bound squareBound (by norm_num [scale])
  have s3bound : s3.val ≤ scale := s3decreases.trans s2bound
  have s3model : s3.val = term angle.val square.val 2 3 := by
    simpa [term, denominator, scale, s2model] using s3value
  have s4divisor : 72#u128 * free_surface.phase.SCALE = ok 20266198323167232#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s4, s4call, s4value, s4decreases⟩ :=
    next_term_total s3 square 20266198323167232#u128 s3bound squareBound (by norm_num [scale])
  have s4bound : s4.val ≤ scale := s4decreases.trans s3bound
  have s4model : s4.val = term angle.val square.val 2 4 := by
    simpa [term, denominator, scale, s3model] using s4value
  have s5divisor : 110#u128 * free_surface.phase.SCALE = ok 30962247438172160#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s5, s5call, s5value, s5decreases⟩ :=
    next_term_total s4 square 30962247438172160#u128 s4bound squareBound (by norm_num [scale])
  have s5bound : s5.val ≤ scale := s5decreases.trans s4bound
  have s5model : s5.val = term angle.val square.val 2 5 := by
    simpa [term, denominator, scale, s4model] using s5value
  have s6divisor : 156#u128 * free_surface.phase.SCALE = ok 43910096366862336#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s6, s6call, s6value, s6decreases⟩ :=
    next_term_total s5 square 43910096366862336#u128 s5bound squareBound (by norm_num [scale])
  have s6bound : s6.val ≤ scale := s6decreases.trans s5bound
  have s6model : s6.val = term angle.val square.val 2 6 := by
    simpa [term, denominator, scale, s5model] using s6value
  have s7divisor : 210#u128 * free_surface.phase.SCALE = ok 59109745109237760#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s7, s7call, s7value, s7decreases⟩ :=
    next_term_total s6 square 59109745109237760#u128 s6bound squareBound (by norm_num [scale])
  have s7bound : s7.val ≤ scale := s7decreases.trans s6bound
  have s7model : s7.val = term angle.val square.val 2 7 := by
    simpa [term, denominator, scale, s6model] using s7value
  have s8divisor : 272#u128 * free_surface.phase.SCALE = ok 76561193665298432#u128 := constant_divisor _ _ (by norm_num [free_surface.phase.SCALE])
  obtain ⟨s8, s8call, s8value, s8decreases⟩ :=
    next_term_total s7 square 76561193665298432#u128 s7bound squareBound (by norm_num [scale])
  have s8bound : s8.val ≤ scale := s8decreases.trans s7bound
  have s8model : s8.val = term angle.val square.val 2 8 := by
    simpa [term, denominator, scale, s7model] using s8value
  let ci0 := UScalar.hcast .I64 free_surface.phase.SCALE
  have ci0value : ci0.val = (free_surface.phase.SCALE.val : ℤ) := unsigned_to_signed free_surface.phase.SCALE (by rw [scaleValue])
  have ci0lo : 0 ≤ ci0.val := by rw [ci0value]; positivity
  have ci0hi : ci0.val ≤ scale := by rw [ci0value]; exact_mod_cast (by rw [scaleValue])
  let ci1 := UScalar.hcast .I64 c1
  have ci1value : ci1.val = (c1.val : ℤ) := unsigned_to_signed c1 c1bound
  have ci1lo : 0 ≤ ci1.val := by rw [ci1value]; positivity
  have ci1hi : ci1.val ≤ scale := by rw [ci1value]; exact_mod_cast c1bound
  let ci2 := UScalar.hcast .I64 c2
  have ci2value : ci2.val = (c2.val : ℤ) := unsigned_to_signed c2 c2bound
  have ci2lo : 0 ≤ ci2.val := by rw [ci2value]; positivity
  have ci2hi : ci2.val ≤ scale := by rw [ci2value]; exact_mod_cast c2bound
  let ci3 := UScalar.hcast .I64 c3
  have ci3value : ci3.val = (c3.val : ℤ) := unsigned_to_signed c3 c3bound
  have ci3lo : 0 ≤ ci3.val := by rw [ci3value]; positivity
  have ci3hi : ci3.val ≤ scale := by rw [ci3value]; exact_mod_cast c3bound
  let ci4 := UScalar.hcast .I64 c4
  have ci4value : ci4.val = (c4.val : ℤ) := unsigned_to_signed c4 c4bound
  have ci4lo : 0 ≤ ci4.val := by rw [ci4value]; positivity
  have ci4hi : ci4.val ≤ scale := by rw [ci4value]; exact_mod_cast c4bound
  let ci5 := UScalar.hcast .I64 c5
  have ci5value : ci5.val = (c5.val : ℤ) := unsigned_to_signed c5 c5bound
  have ci5lo : 0 ≤ ci5.val := by rw [ci5value]; positivity
  have ci5hi : ci5.val ≤ scale := by rw [ci5value]; exact_mod_cast c5bound
  let ci6 := UScalar.hcast .I64 c6
  have ci6value : ci6.val = (c6.val : ℤ) := unsigned_to_signed c6 c6bound
  have ci6lo : 0 ≤ ci6.val := by rw [ci6value]; positivity
  have ci6hi : ci6.val ≤ scale := by rw [ci6value]; exact_mod_cast c6bound
  let ci7 := UScalar.hcast .I64 c7
  have ci7value : ci7.val = (c7.val : ℤ) := unsigned_to_signed c7 c7bound
  have ci7lo : 0 ≤ ci7.val := by rw [ci7value]; positivity
  have ci7hi : ci7.val ≤ scale := by rw [ci7value]; exact_mod_cast c7bound
  let ci8 := UScalar.hcast .I64 c8
  have ci8value : ci8.val = (c8.val : ℤ) := unsigned_to_signed c8 c8bound
  have ci8lo : 0 ≤ ci8.val := by rw [ci8value]; positivity
  have ci8hi : ci8.val ≤ scale := by rw [ci8value]; exact_mod_cast c8bound
  have ci0lower : -((1 : ℤ) * scale) ≤ ci0.val := by
    have positive : (0 : ℤ) ≤ scale := by positivity
    linarith only [ci0lo, positive]
  have ci0upper : ci0.val ≤ (1 : ℤ) * scale := by simpa only [one_mul] using ci0hi
  obtain ⟨ca1, ca1call, ca1value, ca1lo, ca1hi⟩ :=
    bounded_sub ci0 ci1 1 (by decide) ci0lower ci0upper ci1lo ci1hi
  obtain ⟨ca2, ca2call, ca2value, ca2lo, ca2hi⟩ :=
    bounded_add ca1 ci2 2 (by decide) ca1lo ca1hi ci2lo ci2hi
  obtain ⟨ca3, ca3call, ca3value, ca3lo, ca3hi⟩ :=
    bounded_sub ca2 ci3 3 (by decide) ca2lo ca2hi ci3lo ci3hi
  obtain ⟨ca4, ca4call, ca4value, ca4lo, ca4hi⟩ :=
    bounded_add ca3 ci4 4 (by decide) ca3lo ca3hi ci4lo ci4hi
  obtain ⟨ca5, ca5call, ca5value, ca5lo, ca5hi⟩ :=
    bounded_sub ca4 ci5 5 (by decide) ca4lo ca4hi ci5lo ci5hi
  obtain ⟨ca6, ca6call, ca6value, ca6lo, ca6hi⟩ :=
    bounded_add ca5 ci6 6 (by decide) ca5lo ca5hi ci6lo ci6hi
  obtain ⟨ca7, ca7call, ca7value, ca7lo, ca7hi⟩ :=
    bounded_sub ca6 ci7 7 (by decide) ca6lo ca6hi ci7lo ci7hi
  obtain ⟨ca8, ca8call, ca8value, ca8lo, ca8hi⟩ :=
    bounded_add ca7 ci8 8 (by decide) ca7lo ca7hi ci8lo ci8hi
  dsimp only [ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8] at ca1call ca2call ca3call ca4call ca5call ca6call ca7call ca8call
  let si0 := UScalar.hcast .I64 angle
  have si0value : si0.val = (angle.val : ℤ) := unsigned_to_signed angle angleBound
  have si0lo : 0 ≤ si0.val := by rw [si0value]; positivity
  have si0hi : si0.val ≤ scale := by rw [si0value]; exact_mod_cast angleBound
  let si1 := UScalar.hcast .I64 s1
  have si1value : si1.val = (s1.val : ℤ) := unsigned_to_signed s1 s1bound
  have si1lo : 0 ≤ si1.val := by rw [si1value]; positivity
  have si1hi : si1.val ≤ scale := by rw [si1value]; exact_mod_cast s1bound
  let si2 := UScalar.hcast .I64 s2
  have si2value : si2.val = (s2.val : ℤ) := unsigned_to_signed s2 s2bound
  have si2lo : 0 ≤ si2.val := by rw [si2value]; positivity
  have si2hi : si2.val ≤ scale := by rw [si2value]; exact_mod_cast s2bound
  let si3 := UScalar.hcast .I64 s3
  have si3value : si3.val = (s3.val : ℤ) := unsigned_to_signed s3 s3bound
  have si3lo : 0 ≤ si3.val := by rw [si3value]; positivity
  have si3hi : si3.val ≤ scale := by rw [si3value]; exact_mod_cast s3bound
  let si4 := UScalar.hcast .I64 s4
  have si4value : si4.val = (s4.val : ℤ) := unsigned_to_signed s4 s4bound
  have si4lo : 0 ≤ si4.val := by rw [si4value]; positivity
  have si4hi : si4.val ≤ scale := by rw [si4value]; exact_mod_cast s4bound
  let si5 := UScalar.hcast .I64 s5
  have si5value : si5.val = (s5.val : ℤ) := unsigned_to_signed s5 s5bound
  have si5lo : 0 ≤ si5.val := by rw [si5value]; positivity
  have si5hi : si5.val ≤ scale := by rw [si5value]; exact_mod_cast s5bound
  let si6 := UScalar.hcast .I64 s6
  have si6value : si6.val = (s6.val : ℤ) := unsigned_to_signed s6 s6bound
  have si6lo : 0 ≤ si6.val := by rw [si6value]; positivity
  have si6hi : si6.val ≤ scale := by rw [si6value]; exact_mod_cast s6bound
  let si7 := UScalar.hcast .I64 s7
  have si7value : si7.val = (s7.val : ℤ) := unsigned_to_signed s7 s7bound
  have si7lo : 0 ≤ si7.val := by rw [si7value]; positivity
  have si7hi : si7.val ≤ scale := by rw [si7value]; exact_mod_cast s7bound
  let si8 := UScalar.hcast .I64 s8
  have si8value : si8.val = (s8.val : ℤ) := unsigned_to_signed s8 s8bound
  have si8lo : 0 ≤ si8.val := by rw [si8value]; positivity
  have si8hi : si8.val ≤ scale := by rw [si8value]; exact_mod_cast s8bound
  have si0lower : -((1 : ℤ) * scale) ≤ si0.val := by
    have positive : (0 : ℤ) ≤ scale := by positivity
    linarith only [si0lo, positive]
  have si0upper : si0.val ≤ (1 : ℤ) * scale := by simpa only [one_mul] using si0hi
  obtain ⟨sa1, sa1call, sa1value, sa1lo, sa1hi⟩ :=
    bounded_sub si0 si1 1 (by decide) si0lower si0upper si1lo si1hi
  obtain ⟨sa2, sa2call, sa2value, sa2lo, sa2hi⟩ :=
    bounded_add sa1 si2 2 (by decide) sa1lo sa1hi si2lo si2hi
  obtain ⟨sa3, sa3call, sa3value, sa3lo, sa3hi⟩ :=
    bounded_sub sa2 si3 3 (by decide) sa2lo sa2hi si3lo si3hi
  obtain ⟨sa4, sa4call, sa4value, sa4lo, sa4hi⟩ :=
    bounded_add sa3 si4 4 (by decide) sa3lo sa3hi si4lo si4hi
  obtain ⟨sa5, sa5call, sa5value, sa5lo, sa5hi⟩ :=
    bounded_sub sa4 si5 5 (by decide) sa4lo sa4hi si5lo si5hi
  obtain ⟨sa6, sa6call, sa6value, sa6lo, sa6hi⟩ :=
    bounded_add sa5 si6 6 (by decide) sa5lo sa5hi si6lo si6hi
  obtain ⟨sa7, sa7call, sa7value, sa7lo, sa7hi⟩ :=
    bounded_sub sa6 si7 7 (by decide) sa6lo sa6hi si7lo si7hi
  obtain ⟨sa8, sa8call, sa8value, sa8lo, sa8hi⟩ :=
    bounded_add sa7 si8 8 (by decide) sa7lo sa7hi si8lo si8hi
  dsimp only [si0, si1, si2, si3, si4, si5, si6, si7, si8] at sa1call sa2call sa3call sa4call sa5call sa6call sa7call sa8call
  let pair := Array.make 2#usize [ca8, sa8]
  have called : free_surface.phase.octant_series angle square = ok pair := by
    simp only [free_surface.phase.octant_series, c1divisor, c1call, ca1call, c2divisor, c2call, ca2call, c3divisor, c3call, ca3call, c4divisor, c4call, ca4call, c5divisor, c5call, ca5call, c6divisor, c6call, ca6call, c7divisor, c7call, ca7call, c8divisor, c8call, ca8call, s1divisor, s1call, sa1call, s2divisor, s2call, sa2call, s3divisor, s3call, sa3call, s4divisor, s4call, sa4call, s5divisor, s5call, sa5call, s6divisor, s6call, sa6call, s7divisor, s7call, sa7call, s8divisor, s8call, sa8call, lift, bind_tc_ok]
    rfl
  have cosineValue : (arrayWord pair 0).val = series scale square.val 1 := by
    change ca8.val = series scale square.val 1
    simp only [ca8value, ca7value, ca6value, ca5value, ca4value, ca3value, ca2value, ca1value, ci0value, ci1value, ci2value, ci3value, ci4value, ci5value, ci6value, ci7value, ci8value, scaleValue]
    simp only [series, term, c1model, c2model, c3model, c4model, c5model, c6model, c7model, c8model]
  have sineValue : (arrayWord pair 1).val = series angle.val square.val 2 := by
    change sa8.val = series angle.val square.val 2
    simp only [sa8value, sa7value, sa6value, sa5value, sa4value, sa3value, sa2value, sa1value, si0value, si1value, si2value, si3value, si4value, si5value, si6value, si7value, si8value]
    simp only [series, term, s1model, s2model, s3model, s4model, s5model, s6model, s7model, s8model]
  have cosineBounds := series_bounds scale square.val 1 squareBound (by decide)
  have sineBounds := series_bounds angle.val square.val 2 squareBound (by decide)
  exact ⟨pair, called, cosineValue, sineValue, by omega, by omega, by omega, by omega⟩

end Navier.FreeSurface.PhaseSource
