import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

/-! # A polynomial test for a minor with a time column

Detect the normalized determinant without dividing by the time
scale. The comparison uses the unsigned slope and the length of
the signed transfer field multiplied by the available time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceScore

open SignSpread EventModel JointMixedSliceMap JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {g r σ w H : ℝ} {u V : Space}

def score (k : Axis) (m : ℕ) (r w : ℝ) (u : Space) (A : Mat) :=
  (replace k A u).det^2 - (tol m / 64 * w^2)^2 * ((r*w)^2 + ‖u‖^2)

theorem sizes (gp : 0 < g) (sp : 0 < σ) (base : g ≤ r) (hi : r ≤ 2*g)
    (sw : σ ≤ 2*w) (ws : w ≤ 2*σ) (eq : H = max (g*σ) ‖V‖)
    (err : ‖u-V‖ ≤ H/2) :
    H ≤ 2 * Real.sqrt ((r*w)^2 + ‖u‖^2) ∧ Real.sqrt ((r*w)^2 + ‖u‖^2) ≤ 6*H := by
  let K := Real.sqrt ((r*w)^2 + ‖u‖^2)
  have kn : 0 ≤ K := Real.sqrt_nonneg _
  have ke : K^2 = (r*w)^2 + ‖u‖^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < H := (mul_pos gp sp).trans_le ((le_max_left ..).trans_eq eq.symm)
  have wp : 0 < w := by linarith
  have rp := gp.trans_le base
  have lw : r*w ≤ K := (sq_le_sq₀ (by positivity) kn).mp (by linarith [sq_nonneg ‖u‖])
  have lu : ‖u‖ ≤ K := (sq_le_sq₀ (by positivity) kn).mp (by linarith [sq_nonneg (r*w)])
  have gr : g*σ ≤ H := eq.symm ▸ le_max_left ..
  have vu : ‖V‖ ≤ H := eq.symm ▸ le_max_right ..
  have up : r*w ≤ 4*H := calc
    _ ≤ 2*g*(2*σ) := by gcongr
    _ ≤ _ := by linarith
  have uv : ‖u‖ ≤ 2*H := by linarith only [(norm_sub_norm_le ..).trans err,vu,hp]
  constructor
  · change H ≤ 2 * K
    rcases max_choice (g*σ) ‖V‖ with h|h
    · linarith only [eq.trans h,mul_le_mul base sw sp.le rp.le,lw]
    have e : ‖V‖ - ‖u‖ ≤ H/2 := (norm_sub_norm_le ..).trans ((norm_sub_rev ..).le.trans err)
    linarith only [eq.trans h,lu,e]
  change K ≤ 6 * H
  apply (sq_le_sq₀ kn (by positivity)).mp
  linarith only [ke,pow_le_pow_left₀ (by positivity) up 2,
    pow_le_pow_left₀ (norm_nonneg _) uv 2,sq_nonneg H]

theorem compare {m : ℕ} {k : Axis} {A : Mat} {b : ℝ} (sp : 0 < σ) (hp : 0 < H)
    (sw : σ ≤ 2*w) (ws : w ≤ 2*σ)
    (lo : H ≤ 2 * Real.sqrt ((r*w)^2 + ‖u‖^2))
    (hi : Real.sqrt ((r*w)^2 + ‖u‖^2) ≤ 6*H)
    (err : |(replace k A ((σ/H) • u)).det - b| ≤ tol m / 4096 * σ^3) :
    (tol m * σ^3 ≤ |b| → 0 < score k m r w u A) ∧
    (0 < score k m r w u A → tol m / 1024 * σ^3 ≤ |b|) := by
  let K := Real.sqrt ((r*w)^2 + ‖u‖^2)
  let a := (replace k A ((σ/H) • u)).det
  have kn : 0 ≤ K := Real.sqrt_nonneg _
  have tp := pos m
  have wp : 0 < w := by linarith
  have c : 0 < σ/H := div_pos sp hp
  have pass : 0 < score k m r w u A ↔ σ/H * (tol m/64*w^2*K) < |a| := by
    unfold a
    rw [scaled,abs_mul,abs_of_pos c,mul_lt_mul_iff_right₀ c,score,sub_pos,← sq_abs (replace k A u).det]
    have ke : K^2 = (r*w)^2 + ‖u‖^2 := Real.sq_sqrt (by positivity)
    rw [← ke,← mul_pow]
    exact sq_lt_sq₀ (by positivity) (abs_nonneg _)
  have low : tol m/512 * σ^3 ≤ σ/H * (tol m/64*w^2*K) := by
    rw [div_mul_eq_mul_div σ H,le_div_iff₀ hp]
    have le := mul_le_mul (pow_le_pow_left₀ sp.le sw 2) lo hp.le (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left le (mul_pos tp sp).le]
  have high : σ/H * (tol m/64*w^2*K) ≤ tol m/2 * σ^3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have le := mul_le_mul (pow_le_pow_left₀ wp.le ws 2) hi kn (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left le (mul_pos tp sp).le,
      show 0 < tol m*σ^3*H by positivity]
  rw [pass]
  change |a-b| ≤ _ at err
  constructor
  · intro clear
    linarith only [clear,high,(abs_sub_abs_le_abs_sub b a).trans ((abs_sub_comm b a).le.trans err),
      show 0 < tol m * σ^3 by positivity]
  intro clear
  linarith only [clear,low,(abs_sub_abs_le_abs_sub a b).trans err,
    show 0 < tol m * σ^3 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceScore
