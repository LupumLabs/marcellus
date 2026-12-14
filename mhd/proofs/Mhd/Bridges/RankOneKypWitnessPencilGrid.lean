import Mhd.Bridges.RankOneKypWitnessArithmetic
import Mhd.Frontiers.RankOneKypWitness

/-! Soundness of the extracted dyadic grid evaluation of the normalized rank-one pencil. -/

namespace Mhd.RankOneKypWitnessPencilGrid

open Aeneas Aeneas.Std Result Matrix BigOperators
open Mhd.Generated.RankOneKypWitness.grid_witness.kernel
open Mhd.RankOneKypWitness Mhd.RankOneKypWitnessArithmetic

set_option autoImplicit false

/-- Decode the stored upper triangle as a symmetric real matrix. -/
def matrix (m : Symmetric4) : Mat4 ℝ :=
  !![m.a00.val, m.a01.val, m.a02.val, m.a03.val;
    m.a01.val, m.a11.val, m.a12.val, m.a13.val;
    m.a02.val, m.a12.val, m.a22.val, m.a23.val;
    m.a03.val, m.a13.val, m.a23.val, m.a33.val]

theorem matrix_isSymm (m : Symmetric4) : (matrix m).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def rowValues (r : Row4) : Fin 4 → ℝ :=
  ![r.x0.val, r.x1.val, r.x2.val, r.x3.val]

private theorem rowDot_eq (r s : Row4) :
    rowDot r s = ∑ k, rowValues r k * rowValues s k := by
  rw [Fin.sum_univ_four]
  rfl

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
    -rowDot r.u s.s - rowDot r.s s.u = (U * S - S * U) i j := by
  simp only [rowDot_eq, hr.u, hr.s, hs.u, hs.s, sub_apply, mul_apply, hU.apply]
  rw [← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hS k j, mul_neg, neg_neg]

private structure CoefficientValues (w : Witness) (ω : Ratio) (f : PencilCoefficients) : Prop where
  c_num : (f.c_num.val : ℝ) = 2 * ω.num.val
  c_den : (f.c_den.val : ℝ) = (ω.den.val : ℝ) * w.u_den.val * w.skew_den.val
  q_den : (f.q_den.val : ℝ) = 20 * (w.u_den.val : ℝ) ^ 2
  t_gap : (f.t_gap.val : ℝ) = 4 * (w.t.den.val : ℝ) - 3 * w.t.num.val
  u_den : (f.u_den.val : ℝ) = 3 * (w.t.num.val : ℝ) * (w.u_den.val : ℝ) ^ 2
  b_den : (f.b_den.val : ℝ) = 12 * ((w.t.num.val : ℝ) - w.t.den.val) * (w.u_den.val : ℝ) ^ 2

private theorem sum_vector_six (a b c d e f : ℝ) :
    (∑ k : Fin 6, ![a, b, c, d, e, f] k) = a + b + c + d + e + f := by
  rw [Fin.sum_univ_six]
  rfl

private theorem pencilRational_eq {w : Witness} {ω : Ratio} {f : PencilCoefficients}
    {i j : Fin 4} {r s : PencilRow}
    (hf : CoefficientValues w ω f)
    (hr : PencilRowValues (matrix w.u) (skewNumerator w.a_num.val w.b_num.val w.skew_den.val)
      w.u_den.val i r)
    (hs : PencilRowValues (matrix w.u) (skewNumerator w.a_num.val w.b_num.val w.skew_den.val)
      w.u_den.val j s) :
    let m := (w.margin.num.val : ℝ) / w.margin.den.val
    pencilRational f r s + (baseEntry i j - m * (1 : Mat4 ℝ) i j) =
      pencilEntry (matrix w.u) w.u_den.val w.skew_den.val w.a_num.val w.b_num.val
        ω.num.val ω.den.val w.t.num.val w.t.den.val m i j := by
  let U := matrix w.u
  let D := (w.u_den.val : ℝ)
  have hU : U.IsSymm := matrix_isSymm w.u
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
  simp only [pencilEntry, pencilEntryTerms, sum_vector_six,
    pencilRational, hC, hq, hu, hb, hf.c_num, hf.c_den, hf.q_den, hf.t_gap, hf.u_den, hf.b_den,
    qNumerator, bNumerator, U, D]
  ring

private def OffsetError (margin : ℝ) (i j : Fin 4) (offset : I128) : Prop :=
  |(offset.val : ℝ) + 24 * (1 : Mat4 ℝ) i j -
    268435456 * (baseEntry i j - margin * (1 : Mat4 ℝ) i j)| ≤ 2

private noncomputable def targetPencil (w : Witness) (ω : Ratio) : Mat4 ℝ :=
  RankOneKypTraceGap.pencil ((w.u_den.val : ℝ)⁻¹ • matrix w.u)
    ((w.a_num.val : ℝ) / w.skew_den.val) ((w.b_num.val : ℝ) / w.skew_den.val)
    ((ω.num.val : ℝ) / ω.den.val) ((w.t.num.val : ℝ) / w.t.den.val) -
      ((w.margin.num.val : ℝ) / w.margin.den.val) • 1

set_option maxHeartbeats 1000000 in
/-- Undoing the diagonal shift recovers a grid within six units per entry of the exact pencil
with its declared margin subtracted. -/
theorem pencil_grid_error {w : Witness} {ω : Ratio} {grid : Symmetric4}
    (hD : 0 < w.u_den.val) (hE : 0 < w.skew_den.val) (hω : 0 < ω.den.val)
    (hT0 : 0 < w.t.den.val) (hT1 : w.t.den.val < w.t.num.val) (hm : 0 < w.margin.den.val)
    (h : pencil_grid w ω = ok grid) :
    ∀ i j, |(matrix grid + (24 : ℝ) • 1) i j - 268435456 *
      (RankOneKypTraceGap.pencil ((w.u_den.val : ℝ)⁻¹ • matrix w.u)
        ((w.a_num.val : ℝ) / w.skew_den.val) ((w.b_num.val : ℝ) / w.skew_den.val)
        ((ω.num.val : ℝ) / ω.den.val) ((w.t.num.val : ℝ) / w.t.den.val) -
        ((w.margin.num.val : ℝ) / w.margin.den.val) • 1) i j| ≤ 6 := by
  change ∀ i j, |(matrix grid + (24 : ℝ) • 1) i j - 268435456 * targetPencil w ω i j| ≤ 6
  unfold pencil_grid at h
  obtain ⟨negE, hnegE, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  obtain ⟨negA, hnegA, h⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨negB, hnegB, h⟩ := bind_eq_ok h
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
  obtain ⟨_, hDsq, h⟩ := bind_eq_ok h
  obtain ⟨cNum, hcNum, h⟩ := bind_eq_ok h
  obtain ⟨_, hcDen1, h⟩ := bind_eq_ok h
  obtain ⟨cDen, hcDen2, h⟩ := bind_eq_ok h
  obtain ⟨qDen, hqDen, h⟩ := bind_eq_ok h
  obtain ⟨_, h4H, h⟩ := bind_eq_ok h
  obtain ⟨_, h3T, h⟩ := bind_eq_ok h
  obtain ⟨tGap, htGap, h⟩ := bind_eq_ok h
  obtain ⟨uDen, huDen, h⟩ := bind_eq_ok h
  obtain ⟨_, hTH, h⟩ := bind_eq_ok h
  obtain ⟨_, h12TH, h⟩ := bind_eq_ok h
  obtain ⟨bDen, hbDen, h⟩ := bind_eq_ok h
  obtain ⟨_, hnegMargin, h⟩ := bind_eq_ok h
  obtain ⟨marginFloor, hmarginFloor, h⟩ := bind_eq_ok h
  obtain ⟨_, hshift, h⟩ := bind_eq_ok h
  obtain ⟨_, hnegScale, h⟩ := bind_eq_ok h
  obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
  obtain ⟨baseFloor, hbaseFloor, h⟩ := bind_eq_ok h
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok h
  obtain ⟨g00, hg00, h⟩ := bind_eq_ok h
  obtain ⟨g01, hg01, h⟩ := bind_eq_ok h
  obtain ⟨g02, hg02, h⟩ := bind_eq_ok h
  obtain ⟨g03, hg03, h⟩ := bind_eq_ok h
  obtain ⟨g11, hg11, h⟩ := bind_eq_ok h
  obtain ⟨g12, hg12, h⟩ := bind_eq_ok h
  obtain ⟨g13, hg13, h⟩ := bind_eq_ok h
  obtain ⟨g22, hg22, h⟩ := bind_eq_ok h
  obtain ⟨g23, hg23, h⟩ := bind_eq_ok h
  obtain ⟨g33, hg33, h⟩ := bind_eq_ok h
  injection h with hgrid
  let U := matrix w.u
  let S := skewNumerator (w.a_num.val : ℝ) w.b_num.val w.skew_den.val
  let D := (w.u_den.val : ℝ)
  let f : PencilCoefficients := ⟨cNum, cDen, qDen, tGap, uDen, bDen⟩
  let m := (w.margin.num.val : ℝ) / w.margin.den.val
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
  have hf : CoefficientValues w ω f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f, mul_val hcNum]
    · simp [f, mul_val hcDen2, mul_val hcDen1]
    · simp [f, mul_val hqDen, mul_val hDsq, pow_two]
    · simp [f, sub_val htGap, mul_val h4H, mul_val h3T]
    · simp [f, mul_val huDen, mul_val h3T, mul_val hDsq, pow_two]
    · simp [f, mul_val hbDen, mul_val h12TH, sub_val hTH, mul_val hDsq, pow_two]
  have hDR : 0 < (w.u_den.val : ℝ) := by exact_mod_cast hD
  have hER : 0 < (w.skew_den.val : ℝ) := by exact_mod_cast hE
  have hωR : 0 < (ω.den.val : ℝ) := by exact_mod_cast hω
  have hT0R : 0 < (w.t.den.val : ℝ) := by exact_mod_cast hT0
  have hT1R : (w.t.den.val : ℝ) < w.t.num.val := by exact_mod_cast hT1
  have hTR := hT0R.trans hT1R
  have hTHR := sub_pos.mpr hT1R
  have hcR : 0 < (f.c_den.val : ℝ) := by rw [hf.c_den]; positivity
  have hqR : 0 < (f.q_den.val : ℝ) := by rw [hf.q_den]; positivity
  have huR : 0 < (f.u_den.val : ℝ) := by rw [hf.u_den]; positivity
  have hbR : 0 < (f.b_den.val : ℝ) := by rw [hf.b_den]; positivity
  have hc : 0 < f.c_den.val := by exact_mod_cast hcR
  have hq : 0 < f.q_den.val := by exact_mod_cast hqR
  have hu : 0 < f.u_den.val := by exact_mod_cast huR
  have hb : 0 < f.b_den.val := by exact_mod_cast hbR
  have hmodel (i j : Fin 4) :
      pencilEntry U D w.skew_den.val w.a_num.val w.b_num.val ω.num.val ω.den.val
        w.t.num.val w.t.den.val m i j = targetPencil w ω i j :=
    pencilEntry_eq (matrix_isSymm w.u) hDR.ne' hER.ne' hωR.ne' hTR.ne' hT0R.ne' hTHR.ne' i j
  have hmarginBounds := floor_scaled_real hm hmarginFloor
  rw [neg_val hnegMargin, Int.cast_neg, neg_div] at hmarginBounds
  change (marginFloor.val : ℝ) ≤ 268435456 * (-m) ∧
    268435456 * (-m) < (marginFloor.val : ℝ) + 1 at hmarginBounds
  have hbaseBounds := floor_scaled_real (by decide : (0 : ℤ) < (5#i128).val) hbaseFloor
  norm_num only [show (7#i128).val = 7 by rfl, show (5#i128).val = 5 by rfl, Int.cast_ofNat]
    at hbaseBounds
  have hp1v : (p1.val : ℝ) = -268435456 + (marginFloor.val : ℝ) - 24 := by
    simp [add_val hp1, sub_val hshift, neg_val hnegScale, SCALE]
    ring
  have hp2v : (p2.val : ℝ) = (baseFloor.val : ℝ) + (marginFloor.val : ℝ) - 24 := by
    simp [add_val hp2, sub_val hshift]
    ring
  have hoff1 (i : Fin 4) (hi : i.val < 2) : OffsetError m i i p1 := by
    simp only [OffsetError, baseEntry, ↓reduceIte, hi, Matrix.one_apply_eq, mul_one, hp1v, abs_le]
    constructor <;> linarith only [hmarginBounds.1, hmarginBounds.2]
  have hoff2 (i : Fin 4) (hi : ¬ i.val < 2) : OffsetError m i i p2 := by
    simp only [OffsetError, baseEntry, ↓reduceIte, hi, Matrix.one_apply_eq, mul_one, hp2v, abs_le]
    constructor <;> linarith only [hmarginBounds.1, hmarginBounds.2, hbaseBounds.1, hbaseBounds.2]
  have hoffOff (i j : Fin 4) (hij : i ≠ j) : OffsetError m i j 0#i128 := by
    simp [OffsetError, baseEntry, hij]
  have hentry (i j : Fin 4) {r s : PencilRow} {offset out : I128}
      (hr : PencilRowValues U S D i r) (hs : PencilRowValues U S D j s)
      (hoff : OffsetError m i j offset) (hrun : pencil_entry f r s offset = ok out) :
      |(out.val : ℝ) + 24 * (1 : Mat4 ℝ) i j - 268435456 * targetPencil w ω i j| ≤ 6 := by
    rw [← hmodel i j, ← pencilRational_eq hf hr hs]
    have ⟨hlo, hhi⟩ := pencil_entry_spec hc hq hu hb hrun
    rw [OffsetError, abs_le] at hoff
    rw [abs_le]
    exact ⟨by linarith only [hhi, hoff.1], by linarith only [hlo, hoff.2]⟩
  have he00 := hentry 0 0 hr0v hr0v (hoff1 0 (by decide)) hg00
  have he01 := hentry 0 1 hr0v hr1v (hoffOff 0 1 (by decide)) hg01
  have he02 := hentry 0 2 hr0v hr2v (hoffOff 0 2 (by decide)) hg02
  have he03 := hentry 0 3 hr0v hr3v (hoffOff 0 3 (by decide)) hg03
  have he11 := hentry 1 1 hr1v hr1v (hoff1 1 (by decide)) hg11
  have he12 := hentry 1 2 hr1v hr2v (hoffOff 1 2 (by decide)) hg12
  have he13 := hentry 1 3 hr1v hr3v (hoffOff 1 3 (by decide)) hg13
  have he22 := hentry 2 2 hr2v hr2v (hoff2 2 (by decide)) hg22
  have he23 := hentry 2 3 hr2v hr3v (hoffOff 2 3 (by decide)) hg23
  have he33 := hentry 3 3 hr3v hr3v (hoff2 3 (by decide)) hg33
  have hupper (i j : Fin 4) (hij : i ≤ j) :
      |(matrix grid + (24 : ℝ) • 1) i j - 268435456 * targetPencil w ω i j| ≤ 6 := by
    rw [← hgrid]
    simp only [add_apply, smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij
    exacts [he00, he01, he02, he03, he11, he12, he13, he22, he23, he33]
  intro i j
  rcases le_total i j with hij | hji
  · exact hupper i j hij
  · have hG : (matrix grid + (24 : ℝ) • 1).IsSymm :=
      (matrix_isSymm grid).add (isSymm_one.smul _)
    have hB : (targetPencil w ω).IsSymm :=
      (pencil_isSymm ((matrix_isSymm w.u).smul _) _ _ _ _).sub (isSymm_one.smul _)
    rw [hG.apply j i, hB.apply j i]
    exact hupper j i hji

end Mhd.RankOneKypWitnessPencilGrid
