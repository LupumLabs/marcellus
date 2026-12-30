import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank

/-! # A genuine rank drop for reflected observation points

Normalize the marked sites to (−1,0) and (1,0), with observations (u,h) and (u,−h).
A linear combination of four horizontal source jets reproduces a uniform field.
Seven rows are independent, giving exactly three dimensions for the annihilator.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MirrorRank

open Jet Dipole Far Rank Module
set_option autoImplicit false
noncomputable section

/-- First normalized marked site. -/
def a : V := (-1, 0)

/-- Second normalized marked site. -/
def b : V := (1, 0)

/-- Horizontal unit coordinate vector. -/
def e : V := (1, 0)

/-- Vertical unit coordinate vector. -/
def f : V := (0, 1)

/-- Radius at a horizontal offset s and height h. -/
def R (s h : ℝ) : ℝ := radius (s, h)

/-- Monopole coefficient for the horizontal row relation. -/
def coeff (t s h : ℝ) : ℝ := t * R s h ^ 5 + 5 * s * R s h ^ 3

private theorem rneg (s h : ℝ) : R s (-h) = R s h := by simp [R, radius]

private theorem rpos (s : ℝ) {h : ℝ} (hn : h ≠ 0) : 0 < R s h :=
  radius_pos (fun h' => hn (congrArg Prod.snd h'))

private theorem rsq (s h : ℝ) : R s h ^ 2 = s ^ 2 + h ^ 2 := radius_sq _

private theorem horizontal (s t : ℝ) {h : ℝ} (hn : h ≠ 0) :
    coeff t s h • atom (s, h) + R s h ^ 5 • tangent (s, h) e =
      (R s h ^ 2 • e + (t * R s h ^ 2 + 2 * s) • (s, h),
       t • outer (s, h) + cross (s, h) e) := by
  have r := rpos s hn
  unfold coeff
  have eq : radius (s, h) = R s h := rfl
  ext <;> simp [atom, tangent, outer, cross, dot, e, eq] <;> field_simp <;> ring

private theorem constant (s t : ℝ) (eq : t = s + 2) {h : ℝ} (hn : h ≠ 0) :
    coeff 1 s h • atom (s, h) + R s h ^ 5 • tangent (s, h) e +
      (coeff (-1) t h • atom (t, h) + R t h ^ 5 • tangent (t, h) e) =
        (4 : ℝ) • (e, (0 : Sym)) := by
  rw [horizontal _ _ hn, horizontal _ _ hn, rsq, rsq, eq]
  ext <;> simp [outer, cross, e] <;> ring

/-- The row relation, in a form that does not divide by any difference of radii. -/
theorem horizontal_relation (u : ℝ) {h : ℝ} (hn : h ≠ 0) :
    coeff 1 (-1 - u) h • source (u, h) (u, -h) a +
      R (-1 - u) h ^ 5 • dipole (u, h) (u, -h) a e +
      (coeff (-1) (1 - u) h • source (u, h) (u, -h) b +
        R (1 - u) h ^ 5 • dipole (u, h) (u, -h) b e) = (4 : ℝ) • uniform e := by
  apply Prod.ext
  · have hh := constant (-1 - u) (1 - u) (by ring) (neg_ne_zero.mpr hn)
    simp only [coeff, rneg] at hh
    simpa only [source, dipole, uniform, Prod.smul_fst, Prod.fst_add, a, b, Prod.mk_sub_mk,
      zero_sub, coeff] using hh
  have hh := constant (-1 - u) (1 - u) (by ring) hn
  simpa only [source, dipole, uniform, Prod.smul_snd, Prod.snd_add, a, b, Prod.mk_sub_mk,
    zero_sub, neg_neg] using hh

/-- A reflected pair always needs more than two dual coordinates. -/
theorem drop (u : ℝ) {h : ℝ} (hn : h ≠ 0) :
    3 ≤ finrank ℝ (tests (u, h) (u, -h) a b) := by
  let c : Fin 8 → ℝ := ![coeff 1 (-1 - u) h, coeff (-1) (1 - u) h, -4, 0,
    R (-1 - u) h ^ 5, 0, R (1 - u) h ^ 5, 0]
  apply exceptional_iff.mpr
  refine ⟨c, ?_, 2, by change (-4 : ℝ) ≠ 0; norm_num⟩
  have hr := horizontal_relation u hn
  simp [c, rows, Fin.sum_univ_succ, neg_smul]
  unfold e at hr
  refine Eq.trans ?_ (sub_eq_zero.mpr hr)
  abel

/-! ## Seven independent rows -/

private def charge (s h : ℝ) : Two := (atom (s, -h), atom (s, h))

private def shift (s h : ℝ) (w : V) : Two := (tangent (s, -h) w, tangent (s, h) w)

private def diff : Two →ₗ[ℝ] V where
  toFun J := (tr J.1.2 - tr J.2.2, J.1.1.1 - J.2.1.1)
  map_add' J K := by ext <;> simp <;> ring
  map_smul' c J := by ext <;> simp <;> ring

private theorem diff_charge (s h : ℝ) : diff (charge s h) = 0 := by
  ext <;> simp [diff, charge, atom, tr_apply, outer, radius]

private theorem diff_uniform (z : V) : diff (uniform z) = 0 := by
  ext <;> simp [diff, uniform]

private theorem diff_e (s h : ℝ) : diff (shift s h e) = 0 := by
  ext <;> simp [diff, shift, tangent, tr_apply, dot, outer, cross, e, radius]

private theorem diff_f (s : ℝ) {h : ℝ} (hn : h ≠ 0) :
    diff (shift s h f) = (6 * h / R s h ^ 5) • ((1, s) : V) := by
  have r := rpos s hn
  have eq : radius (s, h) = R s h := rfl
  have en : radius (s, -h) = R s h := rneg s h
  ext <;> simp [diff, shift, tangent, tr_apply, dot, outer, cross, f, eq, en]
  · field_simp
    linear_combination -10 * rsq s h
  ring

private theorem two_vertical {s t h C D : ℝ} (st : s ≠ t) (hn : h ≠ 0)
    (eq : C • diff (shift s h f) + D • diff (shift t h f) = 0) :
    C = 0 ∧ D = 0 := by
  rw [diff_f s hn, diff_f t hn, smul_smul, smul_smul] at eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  have nz (u : ℝ) : 6 * h / R u h ^ 5 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ (rpos u hn).ne')
  have c : C * (6 * h / R s h ^ 5) = 0 := by
    apply (mul_eq_zero.mp (show C * (6 * h / R s h ^ 5) * (s - t) = 0 from
      by linear_combination h₂ - t * h₁)).resolve_right (sub_ne_zero.mpr st)
  rw [c, zero_add] at h₁
  exact ⟨(mul_eq_zero.mp c).resolve_right (nz s), (mul_eq_zero.mp h₁).resolve_right (nz t)⟩

private theorem three_symmetric {s t h A B D : ℝ} (st : s ≠ t) (hn : h ≠ 0)
    (eq : A • outer (s, h) + B • outer (t, h) + D • cross (s, h) e = 0) :
    A = 0 ∧ B = 0 ∧ D = 0 := by
  have hx := congrArg Prod.fst eq
  have hy := congrArg (fun S : Sym => S.2.2) eq
  have hm := congrArg (fun S : Sym => S.2.1) eq
  simp [outer, cross, e] at hx hy hm
  have bh : B = -A := by
    apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp (show (B + A) * h ^ 2 = 0 by linear_combination hy)).resolve_right
      (pow_ne_zero _ hn)
  rw [bh] at hx hm
  have dh : D = (t - s) * A := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (D - (t - s) * A) * h = 0 by
      linear_combination hm)).resolve_right hn
  rw [dh] at hx
  have ah : A = 0 := (mul_eq_zero.mp (show A * (s - t) ^ 2 = 0 by
    linear_combination -hx)).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr st))
  simp [bh, dh, ah]

private theorem remaining {s t h A B U V' D : ℝ} (st : s ≠ t) (hn : h ≠ 0)
    (eq : A • charge s h + B • charge t h + U • uniform e + V' • uniform f +
      D • shift s h e = 0) : A = 0 ∧ B = 0 ∧ U = 0 ∧ V' = 0 ∧ D = 0 := by
  have mat := congrArg (fun J : Two => J.2.2) eq
  have combine : (A / R s h ^ 5 - 5 * s * D / R s h ^ 7) • outer (s, h) +
      (B / R t h ^ 5) • outer (t, h) + (D / R s h ^ 5) • cross (s, h) e = 0 := by
    refine Eq.trans ?_ mat
    have re (u : ℝ) : radius (u, h) = R u h := rfl
    ext <;> simp [atom, charge, uniform, tangent, dot, shift, e, re] <;> ring
  obtain ⟨ac, bc, dc⟩ := three_symmetric st hn combine
  have nz (u : ℝ) : R u h ^ 5 ≠ 0 := pow_ne_zero _ (rpos u hn).ne'
  have db := (div_eq_zero_iff.mp dc).resolve_right (nz s)
  have bb := (div_eq_zero_iff.mp bc).resolve_right (nz t)
  rw [db, mul_zero, zero_div, sub_zero] at ac
  have ab := (div_eq_zero_iff.mp ac).resolve_right (nz s)
  simp only [db, bb, ab, zero_smul, zero_add, add_zero] at eq
  have grad := congrArg (fun J : Two => J.1.1) eq
  simp [uniform, e, f, Prod.ext_iff] at grad
  exact ⟨ab, bb, grad.1, grad.2, db⟩

private def seven (s t h : ℝ) : Fin 7 → Two :=
  ![charge s h, charge t h, uniform e, uniform f,
    shift s h e, shift s h f, shift t h f]

private theorem independent {s t h : ℝ} (st : s ≠ t) (hn : h ≠ 0) :
    LinearIndependent ℝ (seven s t h) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hs i
  have he : c 0 • charge s h + c 1 • charge t h + c 2 • uniform e + c 3 • uniform f +
      c 4 • shift s h e + c 5 • shift s h f + c 6 • shift t h f = 0 := by
    simpa [seven, Fin.sum_univ_succ, ← add_assoc] using hs
  have de := congrArg diff he
  simp only [map_add, map_smul, diff_charge, diff_uniform, diff_e, smul_zero, zero_add,
    map_zero] at de
  obtain ⟨h5, h6⟩ := two_vertical st hn de
  rw [h5, h6, zero_smul, zero_smul, add_zero, add_zero] at he
  obtain ⟨h0, h1, h2, h3, h4⟩ := remaining st hn he
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private theorem subset (u h : ℝ) :
    Set.range (seven (-1 - u) (1 - u) h) ⊆ Set.range (rows (u, h) (u, -h) a b) := by
  rintro _ ⟨i, rfl⟩
  have ap : a - (u, h) = (-1 - u, -h) := by simp [a, Prod.mk_sub_mk]
  have am : a - (u, -h) = (-1 - u, h) := by simp [a, Prod.mk_sub_mk]
  have bp : b - (u, h) = (1 - u, -h) := by simp [b, Prod.mk_sub_mk]
  have bm : b - (u, -h) = (1 - u, h) := by simp [b, Prod.mk_sub_mk]
  fin_cases i
  · exact ⟨0, by change source _ _ a = charge _ _; rw [source, ap, am]; rfl⟩
  · exact ⟨1, by change source _ _ b = charge _ _; rw [source, bp, bm]; rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, by change dipole _ _ a e = shift _ _ e; rw [dipole, ap, am]; rfl⟩
  · exact ⟨5, by change dipole _ _ a f = shift _ _ f; rw [dipole, ap, am]; rfl⟩
  exact ⟨7, by change dipole _ _ b f = shift _ _ f; rw [dipole, bp, bm]; rfl⟩

/-- Seven independent rows survive, so the rank drop is exactly one. -/
theorem mirror_rank (u : ℝ) {h : ℝ} (hn : h ≠ 0) :
    finrank ℝ (corner (u, h) (u, -h) a b) = 7 ∧
      finrank ℝ (tests (u, h) (u, -h) a b) = 3 := by
  have li := independent (show -1 - u ≠ 1 - u by linarith) hn
  have h₇ : 7 ≤ finrank ℝ (corner (u, h) (u, -h) a b) := by
    have he := finrank_span_eq_card li
    rw [Fintype.card_fin] at he
    exact he.ge.trans (Submodule.finrank_mono (Submodule.span_mono (subset u h)))
  have := drop u hn
  have := rank_sum (u, h) (u, -h) a b
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MirrorRank
