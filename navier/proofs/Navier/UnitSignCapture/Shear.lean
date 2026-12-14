import Navier.Analysis.ShearResponse
import Navier.UnitSignCapture.Correctness

/-!
# Replay a physical-time shear bound using the captured sign checker

For amplitude a/b and energy threshold n/d, the margin is
180 b² d (n/d − gain (a/b) x). A positive cover works for every smaller
absolute amplitude. A negative rational sample gives a realizable lower
witness for every larger one. The checks must name the exact coefficient
list, including its degree and order.
-/

namespace Navier.UnitSignCapture.Shear

open Aeneas Aeneas.Std Result NavierUnitSignCapture Navier.Shear

set_option autoImplicit false

def margin (a : ℤ) (b n d : ℕ) : List ℤ :=
  [180*b^2*n, 0, -45*a^2*d, 90*a^2*d, -(180*(b:ℤ)^2 + 46*a^2)*d,
    0, 0, 2*a^2*d, 0, 0, -a^2*d]

variable {a : ℤ} {b n d : ℕ} {p : Slice I128}

private theorem eval_margin (hb : 0 < b) (hd : 0 < d)
    (bind : p.val.map (·.val) = margin a b n d) (x : ℝ) :
    sliceValue p x =
      180 * (b:ℝ)^2 * d * ((n:ℝ)/d - Design.gain ((a:ℝ)/b) x) := by
  have eval : sliceValue p x = ∑ k ∈ Finset.range (p.val.map (·.val)).length,
      (((p.val.map (·.val))[k]?).getD 0 : ℤ) * x ^ k := by
    rw [sliceValue_eq_range, List.length_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    rw [sliceCoef_lt p lt, List.getElem?_map, List.getElem?_eq_getElem lt]
    rfl
  rw [eval, bind]
  norm_num [margin, Finset.sum_range_succ, Design.gain]
  field_simp
  ring

private theorem ordered {A B : ℝ} (h : |A| ≤ |B|) (x : ℝ) :
    Design.gain A x ≤ Design.gain B x := by
  have le := (sq_le_sq).mpr h
  unfold Design.gain
  simp only [mul_pow, div_pow]
  gcongr

theorem upper {cert : kernel.UnitSignCertificate} {proof : kernel.UnitSignProof}
    (hb : 0 < b) (hd : 0 < d) (bind : p.val.map (·.val) = margin a b n d)
    (accepted : kernel.verify_unit_sign .Positive p cert = ok (.Ok proof))
    {A t : ℝ} (ha : |A| ≤ |(a:ℝ)/b|) {q : Flow} (h : Admissible A q t) :
    observed q t < (n:ℝ)/d := by
  have pos : 0 < sliceValue p (Real.exp (-t)) :=
    verify_positive accepted _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.nonneg)⟩
  rw [eval_margin hb hd bind] at pos
  have scale : 0 < 180 * (b:ℝ)^2 * d := by positivity
  exact h.bound.trans_lt ((ordered ha _).trans_lt (sub_pos.mp (pos_of_mul_pos_right pos scale.le)))

/-- A strict margin up to initial contact rules out even a tie at the
positive onset time. The threshold is exactly one. -/
theorem below_onset {cert : kernel.UnitSignCertificate} {proof : kernel.UnitSignProof}
    (hb : 0 < b) (hd : 0 < d) (bind : p.val.map (·.val) = margin a b d d)
    (accepted : kernel.verify_unit_sign .FirstContact p cert = ok (.Ok proof)) :
    |(a:ℝ)/b| < Design.critical := by
  have pos : 0 < sliceValue p Design.onset :=
    (verify_first_contact accepted).1 _ ⟨Design.onset_mem.1.le, Design.onset_mem.2⟩
  rw [eval_margin hb hd bind, div_self (by positivity : (d:ℝ) ≠ 0)] at pos
  have scale : 0 < 180 * (b:ℝ)^2 * d := by positivity
  have lt := sub_pos.mp (pos_of_mul_pos_right pos scale.le)
  by_contra! ge
  rcases ge.eq_or_lt with e | gt
  · exact lt.ne (Design.critical_tie e.symm)
  exact lt.not_ge (Design.supercritical gt).le

theorem lower {point : kernel.UnitPoint} {w : kernel.UnitSignRefutation}
    (hb : 0 < b) (hd : 0 < d) (bind : p.val.map (·.val) = margin a b n d)
    (refuted : kernel.refute_unit_sign .Nonnegative p point = ok (.Ok w))
    {A : ℝ} (ha : |(a:ℝ)/b| ≤ |A|) :
    ∃ t q, Admissible A q t ∧ (n:ℝ)/d < observed q t := by
  obtain ⟨x,hx,h⟩ := refute_nonnegative refuted
  change sliceValue p x < 0 at h
  rw [eval_margin hb hd bind] at h
  have scale : 0 < 180 * (b:ℝ)^2 * d := by positivity
  have lt := (sub_neg.mp (neg_of_mul_neg_right h scale.le)).trans_le (ordered ha _)
  have pos : 0 < x := by
    refine hx.1.lt_of_ne ?_
    rintro rfl
    norm_num [Design.gain] at lt
    exact lt.not_ge (by positivity)
  have ht := neg_nonneg.mpr (Real.log_nonpos pos.le hx.2)
  obtain ⟨q,hq,e⟩ := (sharp A ht).1
  refine ⟨_,q,hq,?_⟩
  rwa [e, neg_neg, Real.exp_log pos]

/- The same amplitude-12 payload as the Rust regression. These execution
checks exercise the translation. The closed benchmark proof is independent. -/
private def sample (c : I128) : Slice I128 :=
  ⟨[c, 0#i128, (-6480000000000000)#i128, 12960000000000000#i128,
    (-6804000000000000)#i128, 0#i128, 0#i128, 288000000000000#i128,
    0#i128, 0#i128, (-144000000000000)#i128], by scalar_tac⟩

private def leaves : Slice kernel.DyadicLeaf :=
  ⟨[
    ⟨1#u32, 0#u64⟩, ⟨6#u32, 32#u64⟩, ⟨8#u32, 132#u64⟩,
    ⟨9#u32, 266#u64⟩, ⟨10#u32, 534#u64⟩, ⟨12#u32, 2140#u64⟩,
    ⟨13#u32, 4282#u64⟩, ⟨14#u32, 8566#u64⟩, ⟨15#u32, 17134#u64⟩,
    ⟨16#u32, 34270#u64⟩, ⟨19#u32, 274168#u64⟩, ⟨20#u32, 548338#u64⟩,
    ⟨20#u32, 548339#u64⟩, ⟨18#u32, 137085#u64⟩, ⟨17#u32, 68543#u64⟩,
    ⟨11#u32, 1071#u64⟩, ⟨7#u32, 67#u64⟩, ⟨5#u32, 17#u64⟩,
    ⟨4#u32, 9#u64⟩, ⟨3#u32, 5#u64⟩, ⟨2#u32, 3#u64⟩], by scalar_tac⟩

#guard (sample 424666910326320#i128).val.map (·.val) == margin 12 1 2359260612924 1000000000000
#guard (sample 424666910326140#i128).val.map (·.val) == margin 12 1 2359260612923 1000000000000

#guard
  let p := sample 424666910326320#i128
  match kernel.verify_unit_sign .Positive p
      ⟨1#u64, 0#usize, 0#usize, ⟨[1#i128], by scalar_tac⟩, p, leaves⟩ with
  | ok (.Ok _) => true
  | _ => false

#guard match kernel.refute_unit_sign .Nonnegative (sample 424666910326140#i128)
    ⟨522936638210#u64, 1000000000000#u64⟩ with
  | ok (.Ok _) => true
  | _ => false

end Navier.UnitSignCapture.Shear

/-- info: 'Navier.UnitSignCapture.Shear.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Shear.upper

/-- info: 'Navier.UnitSignCapture.Shear.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Shear.lower

/-- info: 'Navier.UnitSignCapture.Shear.below_onset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.Shear.below_onset
