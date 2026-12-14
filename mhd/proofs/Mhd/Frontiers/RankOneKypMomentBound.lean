import Mhd.Frontiers.RankOneKypMomentSplit
import Mhd.Frontiers.RankOneKypMomentIndependence

/-! Uniform second-moment bounds from the lower endpoint alone. -/

namespace Mhd.RankOneKypMomentRigidity

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

namespace Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {β ρ t : ℝ}

/-- Split the constant diagonal sum into two groups with nonnegative product. -/
private theorem complement_bound {a b x : E} {c : ℝ} (hc : 2/5 ≤ c)
    (hp : 0 ≤ ⟪a,b⟫) (hs : a + b = (4/5 : ℝ) • s.one)
    (hx : c • s.one - a = (4 : ℝ) • x) : ⟪x,x⟫ ≤ c^2/16 := by
  have ha := congrArg (fun y => ⟪a,y⟫) hs
  simp only [inner_add_right, real_inner_smul_right] at ha
  have hn : 0 ≤ ⟪a,s.one⟫ := by linarith only [ha,hp,real_inner_self_nonneg (x := a)]
  have he := congrArg (fun y => ⟪y,y⟫) hx
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    s.unit, real_inner_comm a s.one] at he
  linarith only [he,ha,hp,mul_le_mul_of_nonneg_right hc hn]

private theorem plane_bound {a b c d : E} (hs : a + b + (c + d) = (4/5 : ℝ) • s.one)
    (hp : 0 ≤ ⟪a + b,c + d⟫) : ⟪a,b⟫ + ⟪c,d⟫ ≤ 4/25 := by
  have h (u v : E) : 4 * ⟪u,v⟫ ≤ ⟪u+v,u+v⟫ := by
    have hn := real_inner_self_nonneg (x := u - v)
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_comm u v] at hn ⊢
    linarith only [hn]
  have he := congrArg (fun y => ⟪y,y⟫) hs
  rw [inner_add_left, inner_add_right (a+b), inner_add_right (c+d),
    real_inner_comm (a+b) (c+d), real_inner_smul_left, real_inner_smul_right, s.unit] at he
  linarith only [he,hp,h a b,h c d]

/-- Six pair products of leading diagonals and the two antisymmetric plane tests. -/
theorem Tests.diagonal_bounds (h : s.Tests β 1 t) :
    ⟪s.Z,s.Z⟫ ≤ 49/100 ∧ ⟪s.P,s.P⟫ ≤ 81/400 ∧ ⟪s.B,s.B⟫ ≤ 49/400 ∧
    ⟪s.H,s.H⟫ + ⟪s.K,s.K⟫ ≤ 1/25 := by
  let a := (4 * 1 : ℝ) • (s.Z - s.P) - s.one
  let b := (7/5 : ℝ) • s.one - (4 * 1 : ℝ) • s.B
  let c := (4 * 1 : ℝ) • s.P - s.one
  let d := (7/5 : ℝ) • s.one - (4 * 1 : ℝ) • (s.Z - s.B)
  have ac : 0 ≤ ⟪a,c⟫ := h.mixed.diag_nonneg (i := (0,0))
  have ad : 0 ≤ ⟪a,d⟫ := h.mixed.diag_nonneg (i := (0,1))
  have bc : 0 ≤ ⟪b,c⟫ := h.mixed.diag_nonneg (i := (1,0))
  have bd : 0 ≤ ⟪b,d⟫ := h.mixed.diag_nonneg (i := (1,1))
  have hl : ⟪(2 * 1 : ℝ) • s.H,(2 * 1 : ℝ) • s.H⟫ ≤ ⟪a,b⟫ := (minors_of_psd h.left 0).plane
  have hr : ⟪(2 * 1 : ℝ) • s.K,(2 * 1 : ℝ) • s.K⟫ ≤ ⟪c,d⟫ := (minors_of_psd h.right 0).plane
  have ab := real_inner_self_nonneg.trans hl
  have cd := real_inner_self_nonneg.trans hr
  refine ⟨?_,?_,?_,?_⟩
  · have hp : 0 ≤ ⟪b+d,a+c⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm a b,
        real_inner_comm a d, real_inner_comm c d]
      exact add_nonneg (add_nonneg ab bc) (add_nonneg ad cd)
    have hz := complement_bound (s := s) (x := s.Z) (c := 14/5) (by norm_num) hp
      (by unfold a b c d; module) (by unfold b d; module)
    linarith only [hz]
  · have hp : 0 ≤ ⟪a+b+d,c⟫ := by
      rw [inner_add_left, inner_add_left, real_inner_comm c d]
      exact add_nonneg (add_nonneg ac bc) cd
    have hu := complement_bound (s := s) (x := s.P) (c := 9/5) (by norm_num) hp
      (by unfold a b c d; module) (by unfold a b d; module)
    linarith only [hu]
  · have hp : 0 ≤ ⟪b,a+c+d⟫ := by
      rw [inner_add_right, inner_add_right, real_inner_comm a b]
      exact add_nonneg (add_nonneg ab bc) bd
    have hu := complement_bound (s := s) (x := s.B) (c := 7/5) (by norm_num) hp
      (by unfold a b c d; module) (by unfold b; module)
    linarith only [hu]
  · have hp : 0 ≤ ⟪a+b,c+d⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right]
      exact add_nonneg (add_nonneg ac ad) (add_nonneg bc bd)
    have hu := plane_bound (s := s) (a := a) (b := b) (c := c) (d := d)
      (by unfold a b c d; module) hp
    simp only [real_inner_smul_left, real_inner_smul_right] at hl hr
    linarith only [hu,hl,hr]

private theorem Tests.y_bound (h : s.Tests β 1 t) (hb : β ≤ 6/5) : ⟪s.Y,s.Y⟫ ≤ 12/25 := by
  obtain ⟨hl,hr⟩ := budgets_of_minors (minors_of_psd h.left 0) (minors_of_psd h.right 0)
  have hz := mul_nonneg (show 0 ≤ 1 + t^2 by positivity) (real_inner_self_nonneg (x := s.Z))
  linarith only [hl,hr,hz,hb]

private theorem pair_square (x y : E) (a b : ℝ) :
    0 ≤ a^2 * ⟪x,x⟫ + 2*a*b * ⟪x,y⟫ + b^2 * ⟪y,y⟫ := by
  have h := real_inner_self_nonneg (x := a • x + b • y)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x y] at h
  linarith only [h]

private theorem linear_bound (ht : t^2 ≤ 49/225) (hy : ⟪s.Y,s.Y⟫ ≤ 12/25)
    (hk : ⟪s.H,s.H⟫ + ⟪s.K,s.K⟫ ≤ 1/25) :
    let l := s.K + t • (s.Y + s.H)
    ⟪l,l⟫ ≤ 121/400 := by
  let u := s.K + t • s.H
  let v := t • s.Y
  have hu : ⟪u,u⟫ ≤ 81/1600 := by
    simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm s.K s.H]
    linarith only [pair_square s.K s.H (-t) 1,ht,
      mul_le_mul_of_nonneg_left hk (show 0 ≤ 1 + t^2 by positivity)]
  have hv : ⟪v,v⟫ ≤ 169/1600 := by
    simp only [v, real_inner_smul_left, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t),ht]
  intro l
  rw [show l = u + v by unfold l u v; module, inner_add_left,
    inner_add_right u u v, inner_add_right v u v, real_inner_comm u v]
  linarith only [pair_square u v 13 (-9),hu,hv]

private theorem x_bound (hg : s.g₁ t ≤ 0) (ht : |t| ≤ 7/15)
    (hy : ⟪s.Y,s.Y⟫ ≤ 12/25) (hz : ⟪s.Z,s.Z⟫ ≤ 49/100) (hp : ⟪s.P,s.P⟫ ≤ 81/400)
    (hk : ⟪s.H,s.H⟫ + ⟪s.K,s.K⟫ ≤ 1/25) : ⟪s.X,s.X⟫ ≤ 118/145 := by
  have ht' : t^2 ≤ 49/225 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h
    linarith only [h]
  have hzp : ⟪s.Z,s.P⟫ ≤ 63/200 := by
    linarith only [pair_square s.Z s.P 9 (-14),hz,hp]
  have hd := mul_le_mul_of_nonneg_left hzp (show 0 ≤ 1-t^2 by linarith only [ht'])
  let l := s.K + t • (s.Y + s.H)
  have hl : ⟪l,l⟫ ≤ 121/400 := linear_bound ht' hy hk
  rw [g₁,add_assoc,inner_add_right] at hg
  change ⟪s.X,s.X⟫ + ⟪s.X,l⟫ - (1-t^2)*⟪s.Z,s.P⟫ ≤ 0 at hg
  linarith only [hg,hl,hd,pair_square s.X l 11 20,sq_nonneg t]

/-- Only the three tensors at speed one and the first compatibility sign enter. -/
theorem Tests.trace_bound (h : s.Tests β 1 t) (hg : s.g₁ t ≤ 0) (hb : β ≤ 6/5)
    (ht : |t| ≤ 7/15) : s.S.trace ≤ 18263/5800 := by
  obtain ⟨hz,hp,hB,hk⟩ := h.diagonal_bounds
  have hy := h.y_bound hb
  have hx := x_bound hg ht hy hz hp hk
  rw [trace,Fin.sum_univ_eight]
  change ⟪s.one,s.one⟫ + ⟪s.X,s.X⟫ + ⟪s.Y,s.Y⟫ + ⟪s.Z,s.Z⟫ + ⟪s.P,s.P⟫ +
    ⟪s.B,s.B⟫ + ⟪s.H,s.H⟫ + ⟪s.K,s.K⟫ ≤ _
  linarith only [s.unit,hx,hy,hz,hp,hB,hk]

theorem Nine.trace_bound (h : s.Nine β ρ t) (hb : β ≤ 6/5) (ht : |t| ≤ 7/15) :
    s.S.trace ≤ 18263/5800 := h.lower.trace_bound h.first hb ht

/-- Each unordered monomial has a single coefficient, stored above or on the diagonal. -/
def evalUpper (s : Moments E) (A : Matrix (Fin 8) (Fin 8) ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≤ j then A i j * s.S i j else 0

private theorem entry_bound (s : Moments E) (i j : Fin 8) :
    |s.S i j| ≤ (s.S i i + s.S j j)/2 := by
  let v := ![s.one,s.X,s.Y,s.Z,s.P,s.B,s.H,s.K]
  change |⟪v i,v j⟫| ≤ (⟪v i,v i⟫ + ⟪v j,v j⟫)/2
  rw [abs_le]
  constructor <;> linarith only [pair_square (v i) (v j) 1 1,pair_square (v i) (v j) 1 (-1)]

private theorem upper_sum (D : Fin 8 → ℝ) :
    (∑ i, ∑ j, if i ≤ j then D i + D j else 0) = 9 * ∑ i, D i := by
  simp [Fin.sum_univ_eight]
  ring

/-- Each diagonal is charged twice by its square and once by seven cross terms. -/
theorem evalUpper_bound (s : Moments E) {A : Matrix (Fin 8) (Fin 8) ℝ} {η : ℝ}
    (ha : ∀ i j, i ≤ j → |A i j| ≤ η) : |s.evalUpper A| ≤ 9/2 * η * s.S.trace := by
  have he : 0 ≤ η := (abs_nonneg _).trans (ha 0 0 le_rfl)
  calc
    _ ≤ ∑ i, ∑ j, |if i ≤ j then A i j * s.S i j else 0| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ η/2 * ∑ i, ∑ j, if i ≤ j then s.S i i + s.S j j else 0 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · rw [abs_mul]
        linarith only [mul_le_mul (ha i j hij) (s.entry_bound i j) (abs_nonneg _) he]
      · simp
    _ = _ := by
      rw [upper_sum (fun i => s.S i i),trace]
      simp only [diag_apply]
      ring

/-- Uniform error allowance for the 36 ordinary monomial coefficients. -/
theorem Nine.coefficient_bound (h : s.Nine β ρ t) (hb : β ≤ 6/5) (ht : |t| ≤ 7/15)
    {A : Matrix (Fin 8) (Fin 8) ℝ} {η : ℝ} (ha : ∀ i j, i ≤ j → |A i j| ≤ η) :
    |s.evalUpper A| ≤ 72/5 * η := by
  have he : 0 ≤ η := (abs_nonneg _).trans (ha 0 0 le_rfl)
  linarith only [s.evalUpper_bound ha,mul_le_mul_of_nonneg_left (h.trace_bound hb ht) he,he]

end Moments

namespace Noise

open RankOneKypCollisionBase Mixture

private theorem large_trace (s : Moments Plane) (j : Fin 8) {M a d : ℝ} (hd : M < d^2)
    (hj : s.S j j = a*a + d*d) : M < s.S.trace := by
  have h : M < s.S j j := by linarith only [hj,hd,sq_nonneg a]
  exact h.trans_le (Finset.single_le_sum (f := fun i => s.S i i)
    (fun _ _ => s.psd.diag_nonneg) (Finset.mem_univ j))

/-- At equal speeds, deleting either the first sign or the mixed tensor permits
unbounded trace at rank two, with all means fixed at the collision. -/
theorem unbounded_trace (c : Root) (M : ℝ) :
    let p := collision c
    let β := 4*c.W^2/15
    let t := c.w/c.z
    0 < β ∧ β ≤ 6/5 ∧ |t| ≤ 7/15 ∧
    (∃ s : Moments Plane, Separate s p β t ∧ s.Tests β 1 t ∧ 0 < s.g₁ t ∧ s.g₂ t = 0 ∧
      s.S.rank = 2 ∧ M < s.S.trace) ∧
    (∃ s : Moments Plane, Separate s p β t ∧ s.g₁ t = 0 ∧ s.g₂ t = 0 ∧
      ¬(tensor (s.L14 β 1) (s.L23 β 1 t)).PosSemidef ∧ s.S.rank = 2 ∧ M < s.S.trace) := by
  intro p β t
  let d := |M| + 1
  have hd : 0 < d := by unfold d; positivity
  have hM : M < d^2 := by
    unfold d
    linarith only [le_abs_self M,abs_nonneg M,sq_nonneg |M|]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold β
    have := c.W_pos
    positivity
  · unfold β
    linarith only [pow_le_pow_left₀ c.W_pos.le c.W_bounds.2.le 2]
  · unfold t
    rw [abs_of_pos (div_pos c.w_pos c.z_pos), div_le_iff₀ c.z_pos]
    linarith only [c.w_bounds.2,c.z_bounds.1]
  · obtain ⟨hs,ht,hg,hg',hr⟩ := without_first c hd
    refine ⟨perturb p d 0 0,hs,ht,(sq_pos_of_pos hd).trans_eq hg.symm,hg',hr,
      large_trace _ 1 (a := p.X) hM ?_⟩
    exact dot p.X d p.X d
  · obtain ⟨hs,hg,hg',hr,hm⟩ := without_mixed c hd
    refine ⟨perturb p 0 d 0,hs,hg,hg',hm,hr,large_trace _ 4 (a := p.P) hM ?_⟩
    exact dot p.P d p.P d

end Noise

end
end Mhd.RankOneKypMomentRigidity
