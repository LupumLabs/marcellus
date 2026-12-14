import Mhd.Kyp.Hall.Locality.DefectResonance

/-!
# A signed obstruction to reusing Hall storage

The original rotating pair gives an affine functional of the contrast.
Its slope depends only on the storage and the pair. For a fixed storage
the rate times the signed contrast gap must therefore have a fixed sign,
even if the rate may be retuned without a budget.
-/

namespace Mhd.Kyp.Hall.Locality.DefectResonance
noncomputable section

open Matrix Mhd.HallCycle Mhd.Kyp.Hall.Model

/-- Weighted response to a unit change at the defect. -/
def response (z : ℝ) (x y : State 9) (B : Storage 9) : ℝ :=
  4 * (z * ((B *ᵥ x) ⬝ᵥ (G 1 x - G 0 x)) + (B *ᵥ y) ⬝ᵥ (G 1 y - G 0 y))

private theorem action_affine (c a : ℝ) (x : State 9) :
    G c x = G a x + (c-a) • (G 1 x - G 0 x) := by
  funext ⟨k,i⟩
  fin_cases k <;> simp [G, Cycle.G, Matrix.cons_val, Cycle.H, Cycle.C, Cycle.coefficient]
  all_goals split_ifs <;> ring

private theorem response_identity {a z : ℝ} {x y : State 9} {B : Storage 9}
    (hx : Live x) (hy : Live y) (gx : (4 : ℝ) • G a x = y)
    (gy : (4 : ℝ) • G a y = (-z) • x) (hs : LiveSymm B) (c : ℝ) :
    4 * (z * ((B *ᵥ x) ⬝ᵥ G c x) + (B *ᵥ y) ⬝ᵥ G c y) =
      (c-a) * response z x y B := by
  have h := congrArg (fun v => (B *ᵥ x) ⬝ᵥ v) gx
  have k := congrArg (fun v => (B *ᵥ y) ⬝ᵥ v) gy
  rw [action_affine c a x, action_affine c a y]
  simp only [response, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (B *ᵥ y) x, hs x y hx hy] at h k ⊢
  linarith only [k,congrArg (z * ·) h]

/-- A single pair detects every feasible storage, at every contrast and rate. -/
theorem signed_response {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0) :
    ∃ x y : State 9, Live x ∧ Live y ∧ ∀ (c l : ℝ) (B : Storage 9),
      LiveSymm B → Weak c l B → 18767 < l * (c - contrast z) * response z x y B := by
  obtain ⟨x,y,_,_,_,_,_,_,_,_,hx,hy,gx,gy,hn,_⟩ := amplitude_separator hz hp
  refine ⟨x,y,hx,hy,?_⟩
  intro c l B hs hw
  have hz' : 0 ≤ z := by linarith only [hz.1]
  have h := (Cycle.Weak.affine hw) x hx
  have k := (Cycle.Weak.affine hw) y hy
  simp only [smul_mulVec, smul_dotProduct, smul_eq_mul] at h k
  have hr := response_identity hx hy gx gy hs c
  linarith only [hn,mul_nonneg hz' h,k,congrArg (l * ·) hr]

/-- Reusing a storage preserves the sign of the rate times the contrast gap. -/
theorem common_storage_sign {z c d l r : ℝ} (hz : z ∈ window) (hp : polynomial z = 0)
    {B : Storage 9} (hs : LiveSymm B) (hc : Weak c l B) (hd : Weak d r B) :
    0 < (l * (c - contrast z)) * (r * (d - contrast z)) := by
  obtain ⟨x,y,_,_,h⟩ := signed_response hz hp
  have h₁ := lt_trans (by norm_num : (0 : ℝ) < 18767) (h c l B hs hc)
  have h₂ := lt_trans (by norm_num : (0 : ℝ) < 18767) (h d r B hs hd)
  by_contra! hn
  have hk := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (response z x y B))
  linarith only [mul_pos h₁ h₂,hk]

/-- No common storage across the resonance, even when the two nonnegative
rates are chosen independently and can be arbitrarily large. -/
theorem no_common_storage {z c d l r : ℝ} (hz : z ∈ window) (hp : polynomial z = 0)
    (hc : c ≤ contrast z) (hd : contrast z ≤ d) (hl : 0 ≤ l) (hr : 0 ≤ r)
    {B : Storage 9} (hs : LiveSymm B) (hw : Weak c l B) : ¬ Weak d r B := by
  intro hw'
  exact (common_storage_sign hz hp hs hw hw').not_ge
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hc))
      (mul_nonneg hr (sub_nonneg.mpr hd)))

end
end Mhd.Kyp.Hall.Locality.DefectResonance
