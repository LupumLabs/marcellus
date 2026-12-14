import Mhd.Bridges.WideWitnessChecks

/-! Real entry values of the denominator-cleared endpoint pencil. -/

namespace Mhd.RankOneKypWideWitness

open Aeneas Aeneas.Std Result Matrix RankOneKypWitness RankOneKypWitnessArithmetic
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel

private def rowValues (r : Row4) : Fin 4 → ℝ :=
  ![r.x0.val, r.x1.val, r.x2.val, r.x3.val]

private noncomputable def realDot (r s : Row4) : ℝ :=
  ∑ k, rowValues r k * rowValues s k

private theorem dot2_val (A : Arithmetic) {a b c d : I128} {out : limbs.Int}
    (h : dot2 a b c d = ok (some out)) :
    A.val out = (a.val : ℝ) * c.val + (b.val : ℝ) * d.val := by
  simp (disch := rfl) only [dot2, bind_run (α := limbs.Int), bind_some] at h
  rcases h with ⟨_, ha, _, hc, _, hp, _, hb, _, hd, _, hq, h⟩
  rw [A.add h, A.mul hp, A.mul hq, A.from_i128 ha, A.from_i128 hb,
    A.from_i128 hc, A.from_i128 hd]

private theorem dot_val (A : Arithmetic) {r s : Row4} {out : limbs.Int}
    (h : dot r s = ok (some out)) : A.val out = realDot r s := by
  simp (disch := rfl) only [dot, bind_some] at h
  rcases h with ⟨_, hp, _, hq, h⟩
  rw [A.add h, dot2_val A hp, dot2_val A hq, realDot, Fin.sum_univ_four]
  simp [rowValues, add_assoc]

private def qNumerator (U : Mat4 ℝ) (D : ℝ) : Mat4 ℝ := (5 : ℝ) • U - (6 * D) • 1
private def bNumerator (U : Mat4 ℝ) (D : ℝ) : Mat4 ℝ := (2 * D) • 1 - (3 : ℝ) • U

private structure PencilRowValues (U S : Mat4 ℝ) (D : ℝ) (i : Fin 4) (r : PencilRow) : Prop where
  u : rowValues r.u = U i
  s : rowValues r.s = S i
  q2 : (r.q2.val : ℝ) = qNumerator U D i 2
  q3 : (r.q3.val : ℝ) = qNumerator U D i 3
  b2 : (r.b2.val : ℝ) = bNumerator U D i 2
  b3 : (r.b3.val : ℝ) = bNumerator U D i 3

private theorem pencil_row_values {U S : Mat4 ℝ} {D : ℝ} {i : Fin 4} {u s : Row4}
    {d2 d3 : I128} {r : PencilRow}
    (hu : rowValues u = U i) (hs : rowValues s = S i)
    (hd2 : (d2.val : ℝ) = D * (1 : Mat4 ℝ) i 2)
    (hd3 : (d3.val : ℝ) = D * (1 : Mat4 ℝ) i 3)
    (h : pencil_row u s d2 d3 = ok r) : PencilRowValues U S D i r := by
  unfold pencil_row at h
  obtain ⟨_, h5u2, h⟩ := bind_eq_ok h
  obtain ⟨_, h6d2, h⟩ := bind_eq_ok h
  obtain ⟨_, hq2, h⟩ := bind_eq_ok h
  obtain ⟨_, h5u3, h⟩ := bind_eq_ok h
  obtain ⟨_, h6d3, h⟩ := bind_eq_ok h
  obtain ⟨_, hq3, h⟩ := bind_eq_ok h
  obtain ⟨_, h2d2, h⟩ := bind_eq_ok h
  obtain ⟨_, h3u2, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  obtain ⟨_, h2d3, h⟩ := bind_eq_ok h
  obtain ⟨_, h3u3, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  cases h
  have hu2 : (u.x2.val : ℝ) = U i 2 := congrFun hu 2
  have hu3 : (u.x3.val : ℝ) = U i 3 := congrFun hu 3
  refine ⟨hu, hs, ?_, ?_, ?_, ?_⟩
  · simp [sub_val hq2, mul_val h5u2, mul_val h6d2, hu2, hd2, qNumerator, smul_eq_mul]
    ring
  · simp [sub_val hq3, mul_val h5u3, mul_val h6d3, hu3, hd3, qNumerator, smul_eq_mul]
    ring
  · simp [sub_val hb2, mul_val h2d2, mul_val h3u2, hu2, hd2, bNumerator, smul_eq_mul]
    ring
  · simp [sub_val hb3, mul_val h2d3, mul_val h3u3, hu3, hd3, bNumerator, smul_eq_mul]
    ring

private theorem skewNumerator_skew (a b E : ℝ) (i j : Fin 4) :
    skewNumerator a b E j i = -skewNumerator a b E i j := by
  fin_cases i <;> fin_cases j <;>
    simp [skewNumerator, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem commutator_eq {U S : Mat4 ℝ} {D : ℝ} {i j : Fin 4} {r s : PencilRow}
    (hU : U.IsSymm) (hS : ∀ k l, S l k = -S k l)
    (hr : PencilRowValues U S D i r) (hs : PencilRowValues U S D j s) :
    -realDot r.u s.s - realDot r.s s.u = (U * S - S * U) i j := by
  simp only [realDot, hr.u, hr.s, hs.u, hs.s, sub_apply, mul_apply, hU.apply]
  rw [← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hS k j, mul_neg, neg_neg]

private structure Coefficients (A : Arithmetic) (f : PencilCoefficients)
    (D E wn wd T H g h : ℝ) : Prop where
  comm : A.val f.comm = 120 * wn * D * T * (T - H) * h
  q : A.val f.q = -(9 * wd * E * T * (T - H) * h)
  u : A.val f.u = -(20 * wd * E * (T - H) * h * (4 * H - 3 * T))
  b : A.val f.b = -(5 * wd * E * T * h * (4 * H - 3 * T))
  first_diag : A.val f.first_diagonal =
    -(60 * wd * E * D ^ 2 * T * (T - H) * h) - 60 * wd * E * D ^ 2 * T * (T - H) * g
  second_diag : A.val f.second_diagonal =
    84 * wd * E * D ^ 2 * T * (T - H) * h - 60 * wd * E * D ^ 2 * T * (T - H) * g

private theorem coefficients_val (A : Arithmetic) {w : Witness} {ω : Frequency} {f : PencilCoefficients}
    (h : pencil_coefficients w ω = ok (some f)) :
    Coefficients A f w.u_den.val w.skew_den.val (A.val ω.num) (A.val ω.den)
      w.t.num.val w.t.den.val w.margin.num.val w.margin.den.val := by
  simp (disch := rfl) only [pencil_coefficients, bind_run (α := limbs.Int), bind_run (α := I128), bind_some, ok.injEq, Option.some.injEq] at h
  rcases h with ⟨_, h_d, _, h_e, _, h_t, _, h_i, _, h_gap, _, h_i1,
    _, h_i2, _, h_i3, _, h_delta, _, h_margin_num, _, h_margin_den, _, h_o,
    _, h_o1, _, h_o2, _, h_o3, _, h_o4, _, h_o5, _, h_o6,
    _, h_i4, _, h_o7, _, h_o8, _, h_o9, _, h_i5, _, h_o10,
    _, h_o11, _, h_o12, _, h_o13, _, h_o14, _, h_i6, _, h_o15,
    _, h_o16, _, h_i7, _, h_o17, _, h_o18, _, h_o19, _, h_o20,
    _, h_i8, _, h_o21, _, h_o22, _, h_i9, _, h_o23, rfl⟩
  constructor <;> simp [A.from_i128 h_d, A.from_i128 h_e, A.from_i128 h_t, sub_val h_i,
    A.from_i128 h_gap, mul_val h_i1, mul_val h_i2, sub_val h_i3,
    A.from_i128 h_delta, A.from_i128 h_margin_num, A.from_i128 h_margin_den, A.mul h_o,
    A.mul h_o1, A.mul h_o2, A.mul h_o3, A.mul h_o4,
    A.mul h_o5, A.mul h_o6, A.from_i128 h_i4, A.mul h_o7,
    A.mul h_o8, A.add h_o9, A.from_i128 h_i5, A.mul h_o10,
    A.add h_o11, A.mul h_o12, A.mul h_o13, A.mul h_o14,
    A.from_i128 h_i6, A.mul h_o15, A.mul h_o16, A.from_i128 h_i7,
    A.mul h_o17, A.mul h_o18, A.mul h_o19, A.mul h_o20,
    A.from_i128 h_i8, A.mul h_o21, A.mul h_o22, A.from_i128 h_i9,
    A.mul h_o23] <;> ring

private theorem pencil_entry_val (A : Arithmetic) {f : PencilCoefficients} {r s : PencilRow}
    {offset out : limbs.Int} (h : pencil_entry f r s offset = ok (some out)) :
    A.val out = A.val offset + A.val f.comm * (-realDot r.u s.s - realDot r.s s.u) +
      A.val f.q * ((r.q2.val : ℝ) * s.q2.val + (r.q3.val : ℝ) * s.q3.val) +
      A.val f.u * ((r.u.x0.val : ℝ) * s.u.x0.val + (r.u.x1.val : ℝ) * s.u.x1.val) +
      A.val f.b * ((r.b2.val : ℝ) * s.b2.val + (r.b3.val : ℝ) * s.b3.val) := by
  simp (disch := rfl) only [pencil_entry, bind_run (α := limbs.Int), bind_some] at h
  rcases h with ⟨_, hus, _, hsu, _, hsum, _, hneg, _, hq, _, hu, _, hb,
    _, hc', _, hq', _, hu', _, hb', _, hadd0, _, hadd1, _, hadd2, hadd3⟩
  rw [A.add hadd3, A.add hadd2, A.add hadd1, A.add hadd0, A.mul hc', A.mul hq', A.mul hu', A.mul hb',
    A.neg hneg, A.add hsum, dot_val A hus, dot_val A hsu, dot2_val A hq, dot2_val A hu, dot2_val A hb]
  ring

private theorem entry_cleared (A : Arithmetic) {U : Mat4 ℝ} (hU : U.IsSymm)
    {D E a b wn wd T H g h : ℝ} {i j : Fin 4} {f : PencilCoefficients} {r s : PencilRow}
    {offset out : limbs.Int} (hf : Coefficients A f D E wn wd T H g h)
    (hr : PencilRowValues U (skewNumerator a b E) D i r)
    (hs : PencilRowValues U (skewNumerator a b E) D j s)
    (hoff : A.val offset = pencilScale D E wd T H h * baseEntry i j -
      (60 * wd * E * D ^ 2 * T * (T - H) * g) * (1 : Mat4 ℝ) i j)
    (he : pencil_entry f r s offset = ok (some out)) :
    A.val out = clearedEntry U D E a b wn wd T H g h i j := by
  have hQ : (qNumerator U D).IsSymm := (hU.smul _).sub (isSymm_one.smul _)
  have hB : (bNumerator U D).IsSymm := (isSymm_one.smul _).sub (hU.smul _)
  have hC := commutator_eq hU (skewNumerator_skew _ _ _) hr hs
  have hq : ((r.q2.val : ℝ) * s.q2.val + (r.q3.val : ℝ) * s.q3.val) =
      projectedProduct (qNumerator U D) 2 3 i j := by
    rw [hr.q2, hr.q3, hs.q2, hs.q3]
    rw [projectedProduct, hQ.apply j 2, hQ.apply j 3]
  have hu0 : (r.u.x0.val : ℝ) = U i 0 := congrFun hr.u 0
  have hu1 : (r.u.x1.val : ℝ) = U i 1 := congrFun hr.u 1
  have hv0 : (s.u.x0.val : ℝ) = U j 0 := congrFun hs.u 0
  have hv1 : (s.u.x1.val : ℝ) = U j 1 := congrFun hs.u 1
  have hu : ((r.u.x0.val : ℝ) * s.u.x0.val + (r.u.x1.val : ℝ) * s.u.x1.val) =
      projectedProduct U 0 1 i j := by
    rw [hu0, hu1, hv0, hv1]
    rw [projectedProduct, hU.apply j 0, hU.apply j 1]
  have hb : ((r.b2.val : ℝ) * s.b2.val + (r.b3.val : ℝ) * s.b3.val) =
      projectedProduct (bNumerator U D) 2 3 i j := by
    rw [hr.b2, hr.b3, hs.b2, hs.b3]
    rw [projectedProduct, hB.apply j 2, hB.apply j 3]
  rw [pencil_entry_val A he, hC, hq, hu, hb, hf.comm, hf.q, hf.u, hf.b, hoff]
  unfold clearedEntry qNumerator bNumerator
  ring

set_option maxHeartbeats 1200000 in
theorem pencil_values (A : Arithmetic) {w : Witness} {ω : Frequency} {m : WideSymmetric4}
    (h : pencil w ω = ok (some m)) (i j : Fin 4) (hij : i ≤ j) :
    wideMatrix A m i j = clearedEntry (numerator w.u) w.u_den.val w.skew_den.val
      w.a_num.val w.b_num.val (A.val ω.num) (A.val ω.den)
      w.t.num.val w.t.den.val w.margin.num.val w.margin.den.val i j := by
  simp (disch := rfl) only [pencil, bind_run (α := PencilRow), bind_run (α := I128), bind_run (α := limbs.Int), bind_some, ok.injEq, Option.some.injEq] at h
  rcases h with ⟨_, hnegE, r0, hr0, _, hnegA, r1, hr1, r2, hr2, _, hnegB, r3, hr3,
    f, hf, z, hz, _, he00, _, he01, _, he02, _, he03, _, he11, _, he12, _, he13,
    _, he22, _, he23, _, he33, rfl⟩
  let U := numerator w.u
  let S := skewNumerator (w.a_num.val : ℝ) w.b_num.val w.skew_den.val
  let D := (w.u_den.val : ℝ)
  have hr0v : PencilRowValues U S D 0 r0 := by
    refine pencil_row_values rfl ?_ ?_ ?_ hr0
    · simp [rowValues, S, skewNumerator, neg_val hnegE]
      rfl
    · simp
    · simp
  have hr1v : PencilRowValues U S D 1 r1 := by
    refine pencil_row_values rfl ?_ ?_ ?_ hr1
    · simp [rowValues, S, skewNumerator, neg_val hnegA]
      rfl
    · simp
    · simp
  have hr2v : PencilRowValues U S D 2 r2 := by
    refine pencil_row_values rfl ?_ ?_ ?_ hr2
    · simp [rowValues, S, skewNumerator]
      rfl
    · simp [D]
    · simp
  have hr3v : PencilRowValues U S D 3 r3 := by
    refine pencil_row_values rfl ?_ ?_ ?_ hr3
    · simp [rowValues, S, skewNumerator, neg_val hnegB]
      rfl
    · simp
    · simp [D]
  have hcoeff := coefficients_val A hf
  let E := (w.skew_den.val : ℝ)
  let T := (w.t.num.val : ℝ)
  let H := (w.t.den.val : ℝ)
  let g := (w.margin.num.val : ℝ)
  let den := (w.margin.den.val : ℝ)
  let offset (k l : Fin 4) := pencilScale D E (A.val ω.den) T H den * baseEntry k l -
    (60 * A.val ω.den * E * D ^ 2 * T * (T - H) * g) * (1 : Mat4 ℝ) k l
  have first_diag (k : Fin 4) (hk : k.val < 2) : A.val f.first_diagonal = offset k k := by
    simp only [offset, baseEntry, ↓reduceIte, if_pos hk, Matrix.one_apply_eq, mul_one,
      pencilScale, hcoeff.first_diag, D, E, T, H, g, den]
    ring
  have second_diag (k : Fin 4) (hk : ¬ k.val < 2) : A.val f.second_diagonal = offset k k := by
    simp only [offset, baseEntry, ↓reduceIte, if_neg hk, Matrix.one_apply_eq, mul_one,
      pencilScale, hcoeff.second_diag, D, E, T, H, g, den]
    ring
  have off_diag (k l : Fin 4) (hk : k ≠ l) : A.val z = offset k l := by
    simp [offset, baseEntry, hk, A.from_i128 hz]
  have entry (k l : Fin 4) {r s : PencilRow} {d y : limbs.Int}
      (hr : PencilRowValues U S D k r) (hs : PencilRowValues U S D l s)
      (hd : A.val d = offset k l) (he : pencil_entry f r s d = ok (some y)) :=
    entry_cleared A (numerator_symm w.u) hcoeff hr hs hd he
  fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij
  · exact entry 0 0 hr0v hr0v (first_diag 0 (by decide)) he00
  · exact entry 0 1 hr0v hr1v (off_diag 0 1 (by decide)) he01
  · exact entry 0 2 hr0v hr2v (off_diag 0 2 (by decide)) he02
  · exact entry 0 3 hr0v hr3v (off_diag 0 3 (by decide)) he03
  · exact entry 1 1 hr1v hr1v (first_diag 1 (by decide)) he11
  · exact entry 1 2 hr1v hr2v (off_diag 1 2 (by decide)) he12
  · exact entry 1 3 hr1v hr3v (off_diag 1 3 (by decide)) he13
  · exact entry 2 2 hr2v hr2v (second_diag 2 (by decide)) he22
  · exact entry 2 3 hr2v hr3v (off_diag 2 3 (by decide)) he23
  · exact entry 3 3 hr3v hr3v (second_diag 3 (by decide)) he33

/-- Successful exact Sylvester tests on an endpoint certify the original real pencil
with the declared margin subtracted. -/
theorem pencil_sound (A : Arithmetic) {w : Witness} (d : Domain w) {ω : Frequency}
    (hω : 0 < A.val ω.den) {m : WideSymmetric4} (h : pencil w ω = ok (some m))
    (hp : positive_minors m = ok (some true)) :
    (RankOneKypTraceGap.pencil (storageValue w) ((w.a_num.val : ℝ) / w.skew_den.val)
      ((w.b_num.val : ℝ) / w.skew_den.val) (A.val ω.num / A.val ω.den) (ratioValue w.t) -
      ratioValue w.margin • 1).PosDef := by
  apply posDef_of_cleared_upper (positive_minors_sound A hp)
    ((pencil_isSymm ((numerator_symm w.u).smul _) ..).sub (isSymm_one.smul _))
    (pencilScale_pos d.storage_den d.skew_den hω d.t_den d.t_gap d.margin_den)
  intro i j hij
  rw [pencil_values A h i j hij]
  exact clearedEntry_eq _ (numerator_symm w.u) d.storage_den.ne' d.skew_den.ne' hω.ne'
    (d.t_den.trans d.t_gap).ne' d.t_den.ne' (sub_pos.mpr d.t_gap).ne' d.margin_den.ne' i j

end Mhd.RankOneKypWideWitness
