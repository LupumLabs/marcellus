import Max.Arithmetic.FourLogProducer
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
. Compare the supplied two-log objective at a fixed scale, σ and r.
The argument uses real logarithms and integer cost bounds only.
-/

namespace Max.Arithmetic.FourLogObjective

open FourLogProjection FourLogDescent FourLogReduction FourLogProducer

set_option autoImplicit false
noncomputable section

def TwoLog (s : Terms) : Prop := s.x ≠ 0 ∧ s.y ≠ 0

def beta (s : Terms) (A B : ℝ) : ℝ := s.x.natAbs / B + s.y.natAbs / A

def objective (σ r : ℝ) (s : Terms) (A B : ℝ) : ℝ :=
  A * B * max (Real.log (σ * beta s A B) + 0.64) (r * σ) ^ 2

def cap (h : Fin 4 → ℕ) (F σ : ℝ) (u : Vector4) : ℝ := max σ (cost h u / F)

def weighted (h : Fin 4 → ℕ) (F σ r : ℝ) (s : Terms) : ℝ :=
  objective σ r s (cap h F σ s.u) (cap h F σ s.v)

variable {s t : Terms} {h : Fin 4 → ℕ} {F σ r A B U V : ℝ}

theorem beta_pos (hs : TwoLog s) (hA : 0 < A) (hB : 0 < B) : 0 < beta s A B :=
  add_pos (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hs.1) hB)
    (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hs.2) hA)

theorem beta_mul (s : Terms) (hA : 0 < A) (hB : 0 < B) :
    beta s A B * (A * B) = s.x.natAbs * A + s.y.natAbs * B := by
  unfold beta
  field_simp

/-- The logarithmic penalty for increasing the product by q² is at most
2(q-1). A floor of two absorbs this penalty before squaring. -/
theorem compare {f z : ℝ} (hσ : 0 < σ) (hK : 2 ≤ r * σ)
    (hs : TwoLog s) (ht : TwoLog t) (hU : 0 < U) (hV : 0 < V)
    (hA : 0 < A) (hB : 0 < B) (hf : 0 < f) (hz : 1 ≤ z)
    (hlog : Real.log f ≤ (z - 1) * (r * σ))
    (hprod : U * V ≤ A * B) (hmass : beta s U V * (U * V) ≤ f * (beta t A B * (A * B))) :
    objective σ r s U V ≤ z ^ 2 * objective σ r t A B := by
  let q := Real.sqrt (A * B / (U * V))
  have hp := mul_pos hU hV
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr ((one_le_div hp).mpr hprod)
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have he : q ^ 2 * (U * V) = A * B := by
    rw [show q ^ 2 = A * B / (U * V) from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  have hb : σ * beta s U V ≤ f * q ^ 2 * (σ * beta t A B) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = σ * (beta s U V * (U * V)) := by ring
      _ ≤ σ * (f * (beta t A B * (A * B))) := mul_le_mul_of_nonneg_left hmass hσ.le
      _ = _ := by rw [← he]; ring
  have hl := Real.log_le_log (mul_pos hσ (beta_pos hs hU hV)) hb
  rw [Real.log_mul (by positivity) (mul_pos hσ (beta_pos ht hA hB)).ne',
    Real.log_mul hf.ne' (by positivity), Real.log_pow, Nat.cast_two] at hl
  let L := max (Real.log (σ * beta t A B) + 0.64) (r * σ)
  have hL : r * σ ≤ L := le_max_right _ _
  have hL' : Real.log (σ * beta t A B) + 0.64 ≤ L := le_max_left _ _
  have hL₀ : 0 ≤ L := by linarith only [hL, hK]
  have hqL : 2 * Real.log q ≤ (q - 1) * L := by
    nlinarith only [Real.log_le_sub_one_of_pos hq', mul_nonneg (sub_nonneg.mpr hq)
      (sub_nonneg.mpr (hK.trans hL))]
  have hzL := hlog.trans (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hz))
  have hlift : max (Real.log (σ * beta s U V) + 0.64) (r * σ) ≤ z * q * L := by
    have hcross := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hq)) hL₀
    refine max_le (by linarith only [hl, hL', hqL, hzL, hcross]) (hL.trans ?_)
    exact le_mul_of_one_le_left hL₀ (one_le_mul_of_one_le_of_one_le hz hq)
  refine (mul_le_mul_of_nonneg_left ((sq_le_sq₀
    ((show 0 ≤ r * σ by linarith only [hK]).trans (le_max_right _ _))
    (by have := zero_lt_one.trans_le hz; positivity)).mpr hlift) hp.le).trans_eq ?_
  change _ = z ^ 2 * (A * B * L ^ 2)
  rw [← he]
  ring

/-- Enlarging either height parameter cannot improve the objective. -/
theorem monotone_caps (hσ : 0 < σ) (hK : 2 ≤ r * σ) (hs : TwoLog s)
    (hU : 0 < U) (hV : 0 < V) (ha : U ≤ A) (hb : V ≤ B) :
    objective σ r s U V ≤ objective σ r s A B := by
  have hA := hU.trans_le ha
  have hB := hV.trans_le hb
  have hm : beta s U V * (U * V) ≤ 1 * (beta s A B * (A * B)) := by
    rw [one_mul, beta_mul s hU hV, beta_mul s hA hB]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  simpa using compare hσ hK hs hs hU hV hA hB zero_lt_one (le_refl 1)
    (by simp) (mul_le_mul ha hb hV.le hA.le) hm

/-- All competing unimodular bases carrying the same relation, including sign flips. -/
def Change (s t : Terms) : Prop :=
  t.relation = s.relation ∧ ∃ a b c d : ℤ, (a * d - b * c).natAbs = 1 ∧
    t.u = combine s.u s.v a b ∧ t.v = combine s.u s.v c d

theorem change_of_rebased (hr : Rebased s t) : Change s t := ⟨hr.relation, hr.unimodular⟩

theorem cap_pos (hσ : 0 < σ) (h : Fin 4 → ℕ) (F : ℝ) (u : Vector4) :
    0 < cap h F σ u := hσ.trans_le (le_max_left _ _)

theorem product_min (red : Reduced h s.u s.v) (hc : Change s t)
    (hF : 0 < F) (hσ : 0 < σ) (ha : cap h F σ t.u ≤ A) (hb : cap h F σ t.v ≤ B) :
    cap h F σ s.u * cap h F σ s.v ≤ A * B := by
  obtain ⟨a, b, c, d, hd, hu, hv⟩ := hc.2
  have det : a * d ≠ b * c := by intro he; simp [he] at hd
  have mono {u v : Vector4} (hle : cost h u ≤ cost h v) :
      cap h F σ u ≤ cap h F σ v :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hle) hF.le)
  rw [hu] at ha
  rw [hv] at hb
  by_cases hd' : d = 0
  · subst d
    have h₁ : b ≠ 0 := by rintro rfl; simp at det
    have h₂ : c ≠ 0 := by rintro rfl; simp at det
    rw [mul_comm A B]
    exact mul_le_mul ((mono (red.first_minimum c 0 (.inl h₂))).trans hb)
      ((mono (red.second_minimum a b h₁)).trans ha) (cap_pos hσ _ _ _).le
      ((cap_pos hσ _ _ _).le.trans hb)
  have h₁ : a ≠ 0 ∨ b ≠ 0 := by by_contra! he; simp [he.1, he.2] at det
  exact mul_le_mul ((mono (red.first_minimum a b h₁)).trans ha)
    ((mono (red.second_minimum c d hd')).trans hb) (cap_pos hσ _ _ _).le
    ((cap_pos hσ _ _ _).le.trans ha)

private lemma triangle (h : Fin 4 → ℕ) (s : Terms) :
    cost h s.relation ≤ s.x.natAbs * cost h s.u + s.y.natAbs * cost h s.v := by
  have each (i) : (s.relation i).natAbs * h i ≤
      s.x.natAbs * ((s.u i).natAbs * h i) + s.y.natAbs * ((s.v i).natAbs * h i) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← Int.natAbs_mul, ← Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)
  simp only [cost, Nat.mul_add]
  exact (Nat.add_le_add (Nat.add_le_add (each 0) (each 1))
    (Nat.add_le_add (each 2) (each 3))).trans_eq (by ac_rfl)

/-- Allow active floors, provided they inflate the first minimum by at most η.
The choice z = 1 + log(3η)/(rσ) suffices. -/
theorem weighted_le_of_inflation {η z : ℝ} (red : Reduced h s.u s.v)
    (hc : Change s t) (hs : TwoLog s) (ht : TwoLog t)
    (hF : 0 < F) (hσ : 0 < σ) (hK : 2 ≤ r * σ)
    (hη : 1 ≤ η) (hinfl : σ ≤ η * (cost h s.u / F))
    (hz : 1 ≤ z) (hlog : Real.log (3 * η) ≤ (z - 1) * (r * σ))
    (ha : cap h F σ t.u ≤ A) (hb : cap h F σ t.v ≤ B) :
    weighted h F σ r s ≤ z ^ 2 * objective σ r t A B := by
  have hη₀ : 0 < η := zero_lt_one.trans_le hη
  have hu := cap_pos hσ h F s.u
  have hv := cap_pos hσ h F s.v
  have hA := (cap_pos hσ h F t.u).trans_le ha
  have hB := (cap_pos hσ h F t.v).trans_le hb
  refine compare hσ hK hs ht hu hv hA hB (by positivity) hz hlog
    (product_min red hc hF hσ ha hb) ?_
  rw [beta_mul s hu hv, beta_mul t hA hB]
  have bound (v : Vector4) (hle : cost h s.u ≤ cost h v) :
      cap h F σ v ≤ η * (cost h v / F) := by
    refine max_le (hinfl.trans (mul_le_mul_of_nonneg_left ?_ hη₀.le))
      (le_mul_of_one_le_left (by positivity) hη)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hF.le
  have hred := (red.projection_bounds s.x s.y).2.2
  change _ ≤ 3 * cost h s.relation at hred
  rw [← hc.1] at hred
  have hm : (s.x.natAbs : ℝ) * cost h s.u + s.y.natAbs * cost h s.v ≤
      3 * (t.x.natAbs * (cost h t.u : ℝ) + t.y.natAbs * (cost h t.v : ℝ)) := by
    exact_mod_cast hred.trans (Nat.mul_le_mul_left _ (triangle h t))
  have lowA : (cost h t.u : ℝ) / F ≤ A := (le_max_right _ _).trans ha
  have lowB : (cost h t.v : ℝ) / F ≤ B := (le_max_right _ _).trans hb
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound _ le_rfl) (Nat.cast_nonneg s.x.natAbs))
    (mul_le_mul_of_nonneg_left (bound _ red.ordered) (Nat.cast_nonneg s.y.natAbs))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left lowA (Nat.cast_nonneg t.x.natAbs))
      (mul_le_mul_of_nonneg_left lowB (Nat.cast_nonneg t.y.natAbs))) (by positivity : 0 ≤ 3 * η))
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ η * F⁻¹)]

/-- The full supplied objective, including the crossed parameter and logarithmic floor.
Only the shortest column needs to clear the height floor. Competitors can enlarge
either cap independently. -/
theorem weighted_le (red : Reduced h s.u s.v) (hc : Change s t) (hs : TwoLog s) (ht : TwoLog t)
    (hF : 0 < F) (hσ : Real.log 3 ≤ σ) (hr : 4 ≤ r)
    (hfloor : σ ≤ cost h s.u / F) (ha : cap h F σ t.u ≤ A) (hb : cap h F σ t.v ≤ B) :
    weighted h F σ r s ≤ 25 / 16 * objective σ r t A B := by
  have hσ₀ : 0 < σ := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).trans_le hσ
  have hK := mul_le_mul hr hσ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le (by linarith)
  rw [show (25 : ℝ) / 16 = (5 / 4) ^ 2 by norm_num]
  refine weighted_le_of_inflation red hc hs ht hF hσ₀
    (by linarith only [hK, Real.log_three_gt_d9]) (le_refl 1) (by simpa) (by norm_num) ?_ ha hb
  rw [mul_one]
  linarith only [hK]

end

end Max.Arithmetic.FourLogObjective
