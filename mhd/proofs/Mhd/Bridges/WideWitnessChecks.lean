import Mhd.Bridges.WideWitnessValues

/-! Interpret the extracted inputs, storage matrices, and Sylvester tests. -/

namespace Mhd.RankOneKypWideWitness

open Aeneas Aeneas.Std Result Matrix RankOneKypWitness RankOneKypWitnessArithmetic
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel

/-- Symmetric storage numerator represented by the ten input coordinates. -/
def numerator (u : Symmetric4) : Mat4 ℝ :=
  !![u.a00.val, u.a01.val, u.a02.val, u.a03.val;
     u.a01.val, u.a11.val, u.a12.val, u.a13.val;
     u.a02.val, u.a12.val, u.a22.val, u.a23.val;
     u.a03.val, u.a13.val, u.a23.val, u.a33.val]

theorem numerator_symm (u : Symmetric4) : (numerator u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The real storage matrix specified by the input. -/
noncomputable def storageValue (w : Witness) : Mat4 ℝ :=
  (w.u_den.val : ℝ)⁻¹ • numerator w.u

/-- The real value specified by a rational input pair. -/
noncomputable def ratioValue (r : Ratio) : ℝ := (r.num.val : ℝ) / r.den.val

def wideMatrix (A : Arithmetic) (m : WideSymmetric4) : Mat4 ℝ :=
  !![A.val m.a00, A.val m.a01, A.val m.a02, A.val m.a03;
     A.val m.a01, A.val m.a11, A.val m.a12, A.val m.a13;
     A.val m.a02, A.val m.a12, A.val m.a22, A.val m.a23;
     A.val m.a03, A.val m.a13, A.val m.a23, A.val m.a33]

theorem wideMatrix_symm (A : Arithmetic) (m : WideSymmetric4) : (wideMatrix A m).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem det2_val (A : Arithmetic) {a b c d out : limbs.Int}
    (h : det2 a b c d = ok (some out)) :
    A.val out = minor2 (A.val a) (A.val b) (A.val c) (A.val d) := by
  simp (disch := rfl) only [det2, bind_some] at h
  obtain ⟨_, h0, _, h1, h2⟩ := h
  rw [A.sub h2, A.mul h0, A.mul h1, minor2]

private theorem det3_val (A : Arithmetic) {m : WideSymmetric4} {out : limbs.Int}
    (h : det3 m = ok (some out)) : A.val out = leadingMinor3 (wideMatrix A m) := by
  simp (disch := rfl) only [det3, bind_some] at h
  obtain ⟨_, h0, _, h1, _, h2, _, h3, _, h4, _, h5, _, h6, h7⟩ := h
  rw [A.add h7, A.sub h6, A.mul h3, A.mul h4, A.mul h5,
    det2_val A h0, det2_val A h1, det2_val A h2]
  rfl

private theorem det4_val (A : Arithmetic) {m : WideSymmetric4} {out : limbs.Int}
    (h : det4 m = ok (some out)) : A.val out = leadingMinor4 (wideMatrix A m) := by
  simp (disch := rfl) only [det4, bind_some] at h
  rcases h with ⟨_, h00, _, h01, _, h02, _, h03, _, h04, _, h05, _, h06, _, h07,
    _, h08, _, h09, _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, h16, _, h17,
    _, h18, _, h19, _, h20, _, h21, h22⟩
  rw [A.add h22, A.sub h21, A.add h20, A.add h19, A.sub h18,
    A.mul h02, A.mul h05, A.mul h08, A.mul h11, A.mul h14, A.mul h17,
    det2_val A h00, det2_val A h01, det2_val A h03, det2_val A h04,
    det2_val A h06, det2_val A h07, det2_val A h09, det2_val A h10,
    det2_val A h12, det2_val A h13, det2_val A h15, det2_val A h16]
  rfl

theorem positive_minors_sound (A : Arithmetic) {m : WideSymmetric4}
    (h : positive_minors m = ok (some true)) : (wideMatrix A m).PosDef := by
  simp (disch := rfl) only [positive_minors, bind_run (α := Bool), bind_some, ok.injEq, Option.some.injEq,
    Bool.and_eq_true] at h
  obtain ⟨_, hm2, _, hm3, _, hm4, _, hp1, _, hp2, _, hp3, _, hp4, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst_vars
  refine posDef_of_positive_minors (wideMatrix_symm A m) (A.positive hp1) ?_ ?_ ?_
  · change 0 < minor2 (A.val m.a00) (A.val m.a01) (A.val m.a01) (A.val m.a11)
    rw [← det2_val A hm2]
    exact A.positive hp2
  · exact det3_val A hm3 ▸ A.positive hp3
  · exact det4_val A hm4 ▸ A.positive hp4

private theorem storage_matrix (A : Arithmetic) {u : Symmetric4} {scale diag : I128}
    {m : WideSymmetric4} (h : storage u scale diag = ok m) :
    wideMatrix A m = (scale.val : ℝ) • numerator u + (diag.val : ℝ) • 1 := by
  simp only [storage, bind_run, ok.injEq] at h
  rcases h with ⟨_, h00, _, h01, _, h02, _, h03, _, h04, _, h05, _, h06, _, h07,
    _, h08, _, h09, _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, h16, _, h17,
    _, h18, _, h19, _, h20, _, h21, _, h22, _, h23, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wideMatrix, numerator, smul_eq_mul, A.from_i128 h02, A.from_i128 h04,
      A.from_i128 h06, A.from_i128 h08, A.from_i128 h11, A.from_i128 h13,
      A.from_i128 h15, A.from_i128 h18, A.from_i128 h20, A.from_i128 h23,
      add_val h01, add_val h10, add_val h17, add_val h22,
      mul_val h00, mul_val h03, mul_val h05, mul_val h07, mul_val h09,
      mul_val h12, mul_val h14, mul_val h16, mul_val h19, mul_val h21]

theorem lower_storage_sound (A : Arithmetic) {w : Witness} (d : Domain w)
    {m : WideSymmetric4} (h : lower_storage w.u w.u_den = ok m)
    (hp : positive_minors m = ok (some true)) :
    (storageValue w - (1 / 2 : ℝ) • 1).PosDef := by
  obtain ⟨_, hn, h⟩ := bind_eq_ok (by simpa only [lower_storage] using h)
  apply posDef_of_cleared_upper (positive_minors_sound A hp)
    (((numerator_symm w.u).smul _).sub (isSymm_one.smul _)) (mul_pos (by norm_num : (0 : ℝ) < 2) d.storage_den)
  intro i j _
  rw [storage_matrix A h, ← lower_cleared (numerator w.u) d.storage_den.ne']
  simp [neg_val hn, smul_eq_mul, sub_eq_add_neg]

theorem upper_storage_sound (A : Arithmetic) {w : Witness} (d : Domain w)
    {m : WideSymmetric4} (h : upper_storage w.u w.u_den = ok m)
    (hp : positive_minors m = ok (some true)) :
    ((2 : ℝ) • 1 - storageValue w).PosDef := by
  obtain ⟨_, hn, h⟩ := bind_eq_ok (by simpa only [upper_storage] using h)
  apply posDef_of_cleared_upper (positive_minors_sound A hp)
    ((isSymm_one.smul _).sub ((numerator_symm w.u).smul _)) d.storage_den
  intro i j _
  rw [storage_matrix A h, ← upper_cleared (numerator w.u) d.storage_den.ne']
  simp [mul_val hn, smul_eq_mul, sub_eq_add_neg, add_comm]

end Mhd.RankOneKypWideWitness
