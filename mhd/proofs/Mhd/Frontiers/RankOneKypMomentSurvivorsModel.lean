import Mhd.Frontiers.RankOneKypMomentPencils

/-!
The complete tensor list at ratio one. The two endpoint pairs coincide.
Scalar factors are represented by Gram vectors, including the constant one.
-/

namespace Mhd.RankOneKypMomentRigidity

open Matrix RankOneKypCollisionBase
open scoped RealInnerProductSpace MatrixOrder Kronecker

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Moments

variable (s : Moments E) (W t : ℝ)

/-- The constant and the fifteen affine generators at ρ = 1, q = W² and W > 0. -/
def scalars : List E :=
  let u := (3*W/4) • s.one
  [s.one, s.X, s.Y, s.X+s.K+t • (s.Y+s.H), s.Y+s.H+t • (s.X+s.K),
   s.Z-(1/2 : ℝ) • s.one, (7/10 : ℝ) • s.one-s.Z,
   s.P-(1/4 : ℝ) • s.one, (9/20 : ℝ) • s.one-s.P,
   s.B-(3/20 : ℝ) • s.one, (7/20 : ℝ) • s.one-s.B,
   u-s.X, u-s.Y, u-s.Z, u-|t| • s.Z, (1/5 : ℝ) • s.one-s.H-s.K]

def weighted (a : E) (L : Pencil E) : Pencil ℝ := Matrix.of fun i j => ⟪a,L i j⟫

/-- Expected Schur block after multiplying by the positive pivot. -/
def schur (L : Pencil E) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ⟪L i.castSucc j.castSucc,L 2 2⟫ - ⟪L i.castSucc 2,L j.castSucc 2⟫

/-- Unordered pairs in R. Repeated pencils at ratio one are listed once. -/
structure Full : Prop where
  positive : 0 < W
  frequency : 15/8 ≤ W^2 ∧ W^2 < 11000^2
  transverse : t^2 < 4/7 ∧ 147*(1+t^2) < 64*W^2
  cost : 300*((1+t^2)*⟪s.Z,s.Z⟫ + 2*⟪s.Y,s.Y⟫) ≤ 64*W^2
  schur14 : (schur (s.L14 (4*W^2/15) 1)).PosSemidef
  schur23 : (schur (s.L23 (4*W^2/15) 1 t)).PosSemidef
  first : s.g₁ t = 0
  second : s.g₂ t = 0
  pencils : s.Tests (4*W^2/15) 1 t
  scalar : ∀ a ∈ s.scalars W t, ∀ b ∈ s.scalars W t, 0 ≤ ⟪a,b⟫
  left : ∀ a ∈ s.scalars W t, (weighted a (s.L14 (4*W^2/15) 1)).PosSemidef
  right : ∀ a ∈ s.scalars W t, (weighted a (s.L23 (4*W^2/15) 1 t)).PosSemidef

theorem Full.withY {s : Moments E} {W t : ℝ} (h : s.Full W t) :
    (RankOneKypMomentRigidity.withY s (s.L14 (4*W^2/15) 1)).PosSemidef ∧
    (RankOneKypMomentRigidity.withY s (s.L23 (4*W^2/15) 1 t)).PosSemidef := by
  have hy : s.Y ∈ s.scalars W t := by simp [scalars]
  exact ⟨h.left _ hy,h.right _ hy⟩

end Moments

def pointMass (p : Point ℝ) : Moments ℝ := ⟨p,1,by simp⟩

namespace Survivors

theorem tensor_psd {L N : Pencil ℝ} (hl : L.PosSemidef) (hn : N.PosSemidef) :
    (tensor L N).PosSemidef := by
  have he : tensor L N = L ⊗ₖ N := by
    ext i j
    simp [tensor,kroneckerMap_apply,mul_comm]
  rw [he]
  exact hl.kronecker hn

theorem weighted_psd {L : Pencil ℝ} {a : ℝ} (hl : L.PosSemidef) (ha : 0 ≤ a) :
    (Moments.weighted a L).PosSemidef := by
  have he : Moments.weighted a L = a • L := by
    ext i j
    simp [Moments.weighted,mul_comm]
  rw [he]
  exact hl.smul ha

private theorem scalar_attainment (c : Root) :
    ∀ a ∈ (pointMass (collision c)).scalars c.W (c.w/c.z), 0 ≤ a := by
  let p := collision c
  let t := c.w/c.z
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t ≤ 1 := (div_le_one c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
  have hX : 0 < p.X := mul_pos c.W_pos c.x_pos
  have hY : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hZ : 0 < p.Z := mul_pos c.W_pos c.z_pos
  have hP : 0 < p.P := mul_pos c.A_pos c.x_pos
  have hB : 0 < p.B := neg_pos.mpr (mul_neg_of_pos_of_neg c.B_pos c.y_neg)
  have hd := sub_nonneg.mpr (pow_le_one₀ ht.le ht' (n := 2))
  have h₁ : 0 ≤ p.X+p.K+t*(p.Y+p.H) := by
    apply nonneg_of_mul_nonneg_right _ hX
    rw [sub_eq_zero.mp (show p.X*(p.X+p.K+t*(p.Y+p.H))-(1-t^2)*p.Z*p.P = 0 from
      (collision_products c).1)]
    exact mul_nonneg (mul_nonneg hd hZ.le) hP.le
  have h₂ : 0 ≤ p.Y+p.H+t*(p.X+p.K) := by
    apply nonneg_of_mul_nonneg_right _ hY
    rw [sub_eq_zero.mp (show p.Y*(p.Y+p.H+t*(p.X+p.K))-(1-t^2)*p.Z*p.B = 0 from
      (collision_products c).2)]
    exact mul_nonneg (mul_nonneg hd hZ.le) hB.le
  have hβ : 0 < 4*c.W^2/15 := by have := c.W_pos; positivity
  have hH : p.H ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hβ
    have h : 4*c.W^2/15*(2*1*p.H) = p.Z*(-p.Y) := (collision_zero c).off14
    linarith only [h,mul_pos hZ hY]
  have hK : p.K ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hβ
    have h : 4*c.W^2/15*(2*1*p.K) = t*p.Z*(-p.Y) := (collision_zero c).off23
    linarith only [h,mul_pos (mul_pos ht hZ) hY]
  have z : 1/2 ≤ p.Z ∧ p.Z ≤ 7/10 := by
    change 1/2 ≤ c.W*c.z ∧ c.W*c.z ≤ 7/10
    constructor <;> nlinarith only [c.W_bounds.1,c.W_bounds.2,c.z_bounds.1,c.z_bounds.2]
  have a : 1/4 ≤ p.P ∧ p.P ≤ 9/20 := by
    change 1/4 ≤ c.A*c.x ∧ c.A*c.x ≤ 9/20
    constructor <;> nlinarith only [c.A_bounds.1,c.A_bounds.2,c.x_bounds.1,c.x_bounds.2]
  have b : 3/20 ≤ p.B ∧ p.B ≤ 7/20 := by
    change 3/20 ≤ -(c.B*c.y) ∧ -(c.B*c.y) ≤ 7/20
    constructor <;> nlinarith only [c.B_bounds.1,c.B_bounds.2,c.y_bounds.1,c.y_bounds.2]
  have x : p.X ≤ 3*c.W/4 := by
    change c.W*c.x ≤ _
    linarith only [mul_le_mul_of_nonneg_left c.x_bounds.2.le c.W_pos.le,c.W_pos]
  have y : p.Y ≤ 3*c.W/4 := by
    change -(c.W*c.y) ≤ _
    linarith only [mul_le_mul_of_nonneg_left c.y_bounds.1.le c.W_pos.le,c.W_pos]
  have z' : p.Z ≤ 3*c.W/4 := by linarith only [z.2,c.W_bounds.1]
  have w : t*p.Z ≤ 3*c.W/4 := by linarith only [mul_le_mul_of_nonneg_right ht' hZ.le,z']
  change ∀ a ∈ (pointMass p).scalars c.W t, 0 ≤ a
  simp only [Moments.scalars, pointMass, smul_eq_mul, mul_one, abs_of_pos ht, List.forall_mem_cons,
    sub_nonneg]
  exact ⟨zero_le_one,hX.le,hY.le,h₁,h₂,z.1,z.2,a.1,a.2,b.1,b.2,x,y,z',w,
    by linarith only [hH,hK],by simp⟩

private theorem schur_zero {a b e x y β : ℝ}
    (ha : β*a = x^2) (hd : β*b = y^2) (he : β*e = x*y) :
    (Moments.schur (block a e b x y β)).PosSemidef := by
  have h : Moments.schur (block a e b x y β) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Moments.schur,block,cons_val_two] <;> linarith only [ha,hd,he]
  rw [h]
  exact PosSemidef.zero

end Survivors

open Survivors

/-- The benchmark attains the full relaxation, including every scalar pair. -/
theorem full_attainment (c : Root) : (pointMass (collision c)).Full c.W (c.w/c.z) := by
  let s := pointMass (collision c)
  have hp := collision_zero c
  have hb : 0 < 4*c.W^2/15 := by have := c.W_pos; positivity
  have hl : (s.L14 (4*c.W^2/15) 1).PosSemidef := by
    simp only [s,pointMass,Moments.L14,smul_eq_mul,mul_one]
    simpa only [Point.M14, mul_one] using (hp.psd hb).1
  have hr : (s.L23 (4*c.W^2/15) 1 (c.w/c.z)).PosSemidef := by
    simp only [s,pointMass,Moments.L23,smul_eq_mul,mul_one]
    simpa only [Point.M23, mul_one] using (hp.psd hb).2
  have ha := scalar_attainment c
  refine ⟨c.W_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨tensor_psd hl hl, tensor_psd hl hr, tensor_psd hr hr⟩,
    ?_, fun a he => weighted_psd hl (ha a he), fun a he => weighted_psd hr (ha a he)⟩
  · constructor <;> nlinarith only [c.W_bounds.1,c.W_bounds.2]
  · have ht : c.w/c.z ≤ 1/2 := (div_le_iff₀ c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
    have ht' := mul_self_le_mul_self (div_pos c.w_pos c.z_pos).le ht
    constructor <;> nlinarith only [ht',c.W_bounds.1]
  · simp [pointMass]
    linarith only [hp.budgets.1,hp.budgets.2]
  · simpa only [pointMass,Moments.L14,smul_eq_mul,mul_one] using
      schur_zero hp.top14 hp.bot14 hp.off14
  · simpa only [pointMass,Moments.L23,smul_eq_mul,mul_one] using
      schur_zero hp.top23 hp.bot23 hp.off23
  · simpa [Moments.g₁,Point.g₁,pointMass,mul_comm,mul_left_comm,mul_assoc] using (collision_products c).1
  · simpa [Moments.g₂,Point.g₂,pointMass,mul_comm,mul_left_comm,mul_assoc] using (collision_products c).2
  · intro a h b k
    simpa [mul_comm] using mul_nonneg (ha a h) (ha b k)

end
end Mhd.RankOneKypMomentRigidity
