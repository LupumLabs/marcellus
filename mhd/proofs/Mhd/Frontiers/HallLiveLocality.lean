import Mhd.Frontiers.HallLocality
import Mhd.Frontiers.HallRateInterpolation

/-! Live-space symmetry allows independent mixed coefficients. The
same-polarity entries still agree. This gives a second contrast boundary. -/

namespace Mhd.HallSixLayer

open Matrix RankOneKypRecoveryBounds
open HallContrast (Design Common ratio left right)

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

namespace Locality

variable {s : Bool} {c l : ℝ} {A : State → State}

private theorem passWeak {p : Design} {r ε : ℝ} (h : Pass s p r ε) :
    (left p r ε).Weak ∧ (right p r ε).Weak := by
  cases s
  · exact h
  · exact ⟨h.1.weak,h.2.weak⟩

private theorem affine {p : Design} {r ε : ℝ} (h : Pass s p r ε) (he : 0 ≤ ε) :
    (left p r 0).Weak ∧ (right p r 0).Weak := by
  have hw := passWeak h
  exact ⟨HallContrast.Block.Weak.relax hw.1 he, HallContrast.Block.Weak.relax hw.2 he⟩

/-- Seven rational directions separate the shared-Z,L problem. The
coefficient of the contrast increment has the right sign even after
bounding X,Y,Z by just the diagonal residual tests. -/
private theorem upper {p q : Design} {r : ℝ}
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak)
    (hz : p.Z = q.Z) (hl : p.L = q.L) : r < ratio (530931739276945/10^15) := by
  by_contra! h
  norm_num [ratio] at h
  obtain ⟨ha,hb⟩ := hq.1.diagonal
  obtain ⟨_,hd⟩ := hq.2.diagonal
  have ha₁ := hp.1.diagonal.1
  have hc₁ := hp.2.diagonal.1
  norm_num [left, right, HallContrast.Block.penalize, hz] at ha hb hd ha₁ hc₁
  have hZ : 1/2 ≤ q.Z := by linarith only [ha₁,hc₁]
  have hX : q.X ≤ 9/20 := by linarith only [ha,hb,hd]
  have hY : q.Y ≤ -(3/20) := by nlinarith only [hd,hZ,h]
  have dx := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hX)
  have dy := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hY)
  have dz := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hZ)
  have a := hp.1 1 (617226476/10^10)
  have b := hp.1 1 (617226478/10^10)
  have d := hp.2 1 (-3355055277/10^10)
  have e := hq.1 1 (63789173275/10^10)
  have f := hq.2 1 (-10)
  have g := hq.2 1 10
  have i := hq.2 0 1
  norm_num [left, right, HallContrast.Block.eval, HallContrast.Block.penalize, hz, hl]
    at a b d e f g i
  linarith only [h,dx,dy,dz,a,b,d,e,f,g,i]

theorem live_contrast_bound (ha : Feasible s c l A) (hl : 0 < l)
    (hn : LiveNearest A) : c < 530931739276945/10^15 := by
  obtain ⟨p,q,hp,hq,hz,hw,_⟩ := necessary ha hl hn
  have he := inv_nonneg.mpr (sq_nonneg l)
  have h := upper (affine hp he) (affine hq he) hz hw
  unfold ratio at h
  linarith

/-- At contrast one the explicit range-two solution is necessary in the
sense of stencil radius. Only live locality is required for exclusion. -/
theorem radius_two_at_one :
    (∃ A, RangeTwo A ∧ Feasible true 1 16 A) ∧
    ∀ l > 0, ¬ ∃ A, LiveNearest A ∧ Feasible false 1 l A := by
  refine ⟨⟨_, stencil_range_two _ _ _ _ _, repair_at_one⟩, ?_⟩
  rintro l hl ⟨A, hn, ha⟩
  have := live_contrast_bound ha hl hn
  norm_num at this

/-- The fast weighted trace together with the upper bound on X²-Y²
recovers strict storage bounds even with independent X and Y. -/
private theorem norm_bound {p : Design} {r ε : ℝ} (h : Pass s p r ε)
    (he : 0 ≤ ε) (he' : ε ≤ 1/4) :
    HallContrast.normSq p ε < (7/10 : ℝ)^2 := by
  have hh := affine h he
  obtain ⟨a,b⟩ := hh.1.diagonal
  obtain ⟨d,e⟩ := hh.2.diagonal
  norm_num [left,right,HallContrast.Block.penalize] at a b d e
  have hx : p.X^2-p.Y^2 ≤ 2/25 := by
    have h₁ : p.X+p.Y ≤ 1/10 := by linarith only [a,e]
    have h₂ : p.X-p.Y ≤ 4/5 := by linarith only [a,b,e]
    have h₃ : 0 ≤ p.X-p.Y := by linarith only [a,d,e]
    linarith only [mul_le_mul_of_nonneg_right h₁ h₃,h₂]
  obtain ⟨ha,hb⟩ := (passWeak h).1.diagonal
  obtain ⟨hd,hi⟩ := (passWeak h).2.diagonal
  norm_num [left,right,HallContrast.Block.penalize] at ha hb hd hi
  unfold HallContrast.normSq
  linarith only [ha,hb,hd,hi,mul_le_mul_of_nonneg_left hx he,he']

private theorem sparse_pass {p : Design} {r : ℝ} (hl : 0 < l) (h : Pass s p r (l^2)⁻¹)
    (he : (l^2)⁻¹ ≤ 1/4) : Feasible4 s r l (HallContrast.sparse p l).mulVec := by
  obtain ⟨hlo,hhi⟩ := HallContrast.sparse_bounds hl.ne'
    (norm_bound h (inv_nonneg.mpr (sq_nonneg l)) he)
  refine (feasible4_iff (HallContrast.sparse_symm p l) _ _ _).mpr ⟨hlo,hhi,?_⟩
  cases s
  · exact HallContrast.sparse_posSemidef hl.ne' h.1 h.2
  · exact HallContrast.sparse_posDef hl.ne' h.1 h.2

/-- Different mixed coefficients in the two modes. The opposite layer
of a live input is determined by the two neighboring layers. -/
def splitStencil (x y X Y d e : ℝ) (q : State) : State :=
  ![(6/5 : ℝ) • q 0 + mag x X (T (q 1)) + d • q 2,
    (6/5 : ℝ) • q 1 - T (mag x X (q 0)) + e • q 3,
    (6/5 : ℝ) • q 2 + mag y Y (T (q 3)) + d • q 0,
    (6/5 : ℝ) • q 3 - T (mag y Y (q 2)) + e • q 1]

private theorem split_live (x y X Y d e : ℝ) {q : State} (hq : OnLive q) :
    OnLive (splitStencil x y X Y d e q) := by
  have hm (i : Fin 4) (a b : ℝ) : Live (mag a b (T (q i))) :=
    ((live_T _).smul _).add ((live_high _).smul _)
  intro i
  fin_cases i <;> simp only [splitStencil, sub_eq_add_neg]
  · exact (((hq 0).smul _).add (hm 1 x X)).add ((hq 2).smul _)
  · exact (((hq 1).smul _).add (live_T _).neg).add ((hq 3).smul _)
  · exact (((hq 2).smul _).add (hm 3 y Y)).add ((hq 0).smul _)
  · exact (((hq 3).smul _).add (live_T _).neg).add ((hq 1).smul _)

private theorem split_pullback (x y X Y d e : ℝ) {q : State} (hq : OnLive q) :
    splitStencil x y X Y d e q = pullback (fun k =>
      (!![6/5,choose x X k,d,0; choose x X k,6/5,0,e;
          d,0,6/5,choose y Y k; 0,e,choose y Y k,6/5] : Mat4).mulVec) q := by
  rw [← from_to (split_live x y X Y d e hq), pullback]
  apply congrArg fromModes
  funext k i
  fin_cases i <;> simp [toModes, splitStencil, sub_eq_add_neg, T_add, T_neg, T_smul,
    T_sq, analyze_add, analyze_smul, analyze_P, analyze_mag, mulVec, dotProduct,
    Fin.sum_univ_four] <;> ring

private theorem local_field (x X : ℝ) (f : LayerVec) (hf : Live f) (i : Fin 6)
    (h : f (i-1) = 0 ∧ f i = 0 ∧ f (i+1) = 0) :
    mag x X (T f) i = 0 ∧ T (mag x X f) i = 0 := by
  fin_cases i
  · change f 5 = 0 ∧ f 0 = 0 ∧ f 1 = 0 at h
    have h₃ : f 3 = 0 := by linarith only [hf.2,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₃]
  · change f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 at h
    have h₄ : f 4 = 0 := by linarith only [hf.1,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₄]
  · change f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 at h
    have h₅ : f 5 = 0 := by linarith only [hf.2,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₅]
  · change f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 at h
    have h₀ : f 0 = 0 := by linarith only [hf.1,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₀]
  · change f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 at h
    have h₁ : f 1 = 0 := by linarith only [hf.2,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₁]
  · change f 4 = 0 ∧ f 5 = 0 ∧ f 0 = 0 at h
    have h₂ : f 2 = 0 := by linarith only [hf.1,h.1,h.2.2]
    simp [mag, T, high, C, M, h.1, h.2.2, h₂]

theorem split_nearest (x y X Y d e : ℝ) : LiveNearest (splitStencil x y X Y d e) := by
  intro q hq i h m
  have hh (a b : ℝ) (n : Fin 4) := local_field a b (q n) (hq n) i (h n)
  fin_cases m <;> simp [splitStencil, (h _).2.1, (hh _ _ _).1, (hh _ _ _).2]

/-- Exact live-space test at the specified rate. Only Z and L must agree. -/
theorem live_iff (s : Bool) (c : ℝ) {l : ℝ} (hl : 0 < l) :
    (∃ A, LiveNearest A ∧ Feasible s c l A) ↔
    ∃ p q : Design, Pass s p 1 (l^2)⁻¹ ∧ Pass s q (ratio c) (l^2)⁻¹ ∧
      p.Z = q.Z ∧ p.L = q.L := by
  constructor
  · rintro ⟨A,hn,ha⟩
    obtain ⟨p,q,hp,hq,hz,hw,_⟩ := necessary ha hl hn
    exact ⟨p,q,hp,hq,hz,hw⟩
  rintro ⟨p,q,hp,hq,hz,hw⟩
  have he := (HallContrast.SplitDesign.slow_penalty_lt (passWeak hp)
    (inv_nonneg.mpr (sq_nonneg l))).le
  let U := HallContrast.sparse p l
  let V := HallContrast.sparse q l
  let B : Fin 4 → Vec → Vec := ![U.mulVec, U.mulVec, V.mulVec, V.mulVec]
  have hb : ∀ k, Feasible4 s (multiplier c k) l (B k) := by
    intro k
    fin_cases k
    · exact sparse_pass hl hp he
    · exact sparse_pass hl hp he
    · exact sparse_pass hl hq he
    · exact sparse_pass hl hq he
  let t (a : ℝ) := 2*a/(Real.sqrt 3*l)
  refine ⟨splitStencil (t p.X) (t p.Y) (t q.X) (t q.Y) (4*p.Z/(3*l))
    ((4*p.Z/3-p.L)/l), split_nearest _ _ _ _ _ _, (assemble hb).congr ?_⟩
  intro x hx
  rw [split_pullback _ _ _ _ _ _ hx]
  apply congrArg (fun W => pullback W x)
  funext k
  fin_cases k <;> simp [B, U, V, HallContrast.sparse, choose, t, hz, hw] <;> rfl

/-- On the final segment only the fast X entry needs to vary. The right
determinant has a positive quadratic term in t, which controls the quartic. -/
theorem live_segment {c : ℝ} (hc : 13/25 ≤ c) (hu : c ≤ 530931739276944/10^15) :
    ∃ A, LiveNearest A ∧ Feasible true c (10^9) A := by
  let R := ratio (530931739276944/10^15)
  let t := R - ratio c
  have ht : 0 ≤ t := by unfold t R ratio; linarith
  have hm : t ≤ 1/100 := by unfold t R ratio; linarith
  have h₂ := mul_le_mul_of_nonneg_right hm ht
  have h₃ := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_right hm (pow_nonneg ht 3)
  apply (live_iff _ _ (by norm_num)).mpr
  refine ⟨⟨25684774175405643515/10^20,-33936393777491373818/10^20,
      50686124843714072352/10^20,33848862321282404241/10^20⟩,
    ⟨25000000000000003132/10^20 + t/5,-33626706457368370956/10^20,
      50686124843714072352/10^20,33848862321282404241/10^20⟩, ?_⟩
  rw [show ratio c = R-t by unfold t; ring]
  norm_num [Pass, HallContrast.Block.Strict, left, right, HallContrast.Block.penalize, R, ratio]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ht,hm,h₂,h₃,h₄,sq_nonneg t,pow_nonneg ht 3]

theorem live_witness :
    ∃ A, LiveNearest A ∧ Feasible true (530931739276944/10^15) (10^9) A :=
  live_segment (by norm_num) le_rfl

/-! A local map on live data has an actual linear, range-one extension.
Complete the three known sites to a live input separately at each row. -/

private def fill (i : Fin 6) (f : LayerVec) : LayerVec :=
  ![![f 0,f 1,-f 0,-f 1-f 5,0,f 5],
    ![f 0,f 1,f 2,-f 1,-f 0-f 2,0],
    ![0,f 1,f 2,f 3,-f 2,-f 1-f 3],
    ![-f 2-f 4,0,f 2,f 3,f 4,-f 3],
    ![-f 4,-f 3-f 5,0,f 3,f 4,f 5],
    ![f 0,-f 5,-f 0-f 4,0,f 4,f 5]] i

private theorem fill_live (i : Fin 6) (q : State) :
    OnLive (fun n => fill i (q n)) := by
  intro n
  fin_cases i <;> simp [fill, Live] <;> ring

private theorem fill_eq (i : Fin 6) (f : LayerVec) :
    fill i f (i-1) = f (i-1) ∧ fill i f i = f i ∧ fill i f (i+1) = f (i+1) := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

private theorem fill_linear (i : Fin 6) (q p : State) (a b : ℝ) :
    (fun n => fill i ((a • q + b • p) n)) =
       a • (fun n => fill i (q n)) + b • (fun n => fill i (p n)) := by
  funext n j
  fin_cases i <;> fin_cases j <;> simp [fill] <;> ring

private def extension (ha : Feasible s c l A) : State →ₗ[ℝ] State where
  toFun q m i := A (fun n => fill i (q n)) m i
  map_add' q p := by
    funext m i
    have h := ha.linear 1 1 (fill_live i q) (fill_live i p)
    rw [← fill_linear] at h
    simpa using congrFun (congrFun h m) i
  map_smul' t q := by
    funext m i
    have h := ha.linear t 0 (fill_live i q) (fill_live i q)
    rw [← fill_linear] at h
    simpa using congrFun (congrFun h m) i

private theorem extension_range (ha : Feasible s c l A) (hn : LiveNearest A) :
    RangeOne (extension ha) := by
  intro i j hij x m
  apply hn _ (fill_live i (fun n => impulse j (x n))) i _ m
  intro n
  have hne : ∀ i j : Fin 6, 1 < distance i j → i-1 ≠ j ∧ i ≠ j ∧ i+1 ≠ j := by decide
  obtain ⟨a,b,d⟩ := hne i j hij
  obtain ⟨u₁,u₂,u₃⟩ := fill_eq i (impulse j (x n))
  rw [u₁, u₂, u₃]
  simp [impulse,a,b,d]

private theorem extension_eq (ha : Feasible s c l A) (hn : LiveNearest A)
    (q : State) (hq : OnLive q) : extension ha q = A q := by
  funext m i
  let p : State := fun n => fill i (q n)
  have hp := fill_live i q
  have hs : OnLive ((1 : ℝ) • p + (-1 : ℝ) • q) :=
    fun n => ((hp n).smul _).add ((hq n).smul _)
  have he := hn _ hs i (by
    intro n
    obtain ⟨a,b,d⟩ := fill_eq i (q n)
    simp [p,a,b,d]) m
  rw [ha.linear 1 (-1) hp hq] at he
  simpa [extension, sub_eq_add_neg, ← sub_eq_zero] using he

theorem liveNearest_of_range {B : State →ₗ[ℝ] State} (hr : RangeOne B) : LiveNearest B := by
  intro q _ i h m
  have he : q = ∑ j, fun n => impulse j (q n j) := by
    funext n j
    simp [Finset.sum_apply, impulse]
  rw [he, map_sum, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hd : 1 < distance i j
  · exact hr i j hd (fun n => q n j) m
  have hcase : ∀ i j : Fin 6, ¬1 < distance i j → j = i-1 ∨ j = i ∨ j = i+1 := by decide
  have hz (n : Fin 4) : q n j = 0 := by
    rcases hcase i j hd with rfl|rfl|rfl
    · exact (h n).1
    · exact (h n).2.1
    · exact (h n).2.2
  have hu : (fun n => impulse j (q n j)) = (0 : State) := by
    funext n k
    simp [impulse, hz]
  rw [hu, map_zero]
  rfl

/-- Restriction and extension preserve the exact feasibility test. -/
theorem linear_iff (s : Bool) (c l : ℝ) :
    (∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible s c l B) ↔
      ∃ A, LiveNearest A ∧ Feasible s c l A := by
  constructor
  · rintro ⟨B,hr,ha⟩
    exact ⟨B,liveNearest_of_range hr,ha⟩
  · rintro ⟨A,hn,ha⟩
    exact ⟨extension ha,extension_range ha hn,ha.congr (extension_eq ha hn)⟩

/-- Symmetry only on the live space permits a larger contrast. The
separating witness and the exclusion bound differ by 10⁻¹⁵. -/
theorem symmetry_gap :
    (∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible true (530931739276944/10^15) (10^9) B) ∧
    ¬ ∃ l, 0 < l ∧ ∃ A, AmbientSymm A ∧ RangeOne A ∧
      Feasible false (530931739276944/10^15) l A := by
  refine ⟨(linear_iff _ _ _).mpr live_witness, ?_⟩
  rw [finite_ambient_iff (by norm_num)]
  exact not_lt.mpr (HallContrast.critical_bracket.2.le.trans (by norm_num [HallContrast.hi]))

/-- Uniform lower certificate at one fixed finite rate, and an upper
certificate valid for every positive rate and both residual conventions. -/
theorem linear_bracket :
    (∀ c : ℝ, 0 ≤ c → c ≤ 530931739276944/10^15 →
      ∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible true c (10^9) B) ∧
    (∀ c : ℝ, 530931739276945/10^15 ≤ c → ∀ l > 0, ∀ s,
      ¬ ∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible s c l B) := by
  constructor
  · intro c hc hu
    apply (linear_iff _ _ _).mpr
    rcases le_total (13/25 : ℝ) c with ht | ht
    · exact live_segment ht hu
    have hg := HallContrast.critical_bracket.1
    unfold HallContrast.lo at hg
    have hm : Common true c (10^9) :=
      HallContrast.common_at_rate hc (by norm_num) (by linarith only [ht,hg])
    obtain ⟨_,A,hs,hr,ha⟩ := (ambient_iff _ _ _).mpr hm
    exact ⟨A,liveNearest_of_ambient hs hr,ha⟩
  · rintro c hc l hl s ⟨B,hr,ha⟩
    exact (live_contrast_bound ha hl (liveNearest_of_range hr)).not_ge hc

private theorem high_adjoint (f g : LayerVec) :
    dotProduct (high f) g = dotProduct f (high g) := by
  have hm (u v : LayerVec) : dotProduct (M u) v = dotProduct u (M v) := by
    simp [M, dotProduct, Fin.sum_univ_succ]
  rw [high, high, smul_dotProduct, dotProduct_smul, C_skew, hm, C_skew f, neg_neg]

theorem stencil_symmetric (t z w Z W : ℝ) : AmbientSymm (stencil t z w Z W) := by
  have hv (f g : LayerVec) : dotProduct (highV f) g = dotProduct f (highV g) := by
    rw [← highV_pullback, ← highV_pullback, neg_dotProduct, dotProduct_neg,
      T_skew, high_adjoint, T_skew f, neg_neg]
  intro q p
  simp [stencil, mag, vel, pair, Fin.sum_univ_four, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, C_skew, high_adjoint, hv]
  ring

/-- The larger-radius witness can even be symmetric on the full space. -/
theorem sharp_radius :
    (∃ A, AmbientSymm A ∧ RangeTwo A ∧ Feasible true 1 16 A) ∧
    (∀ l > 0, ∀ s, ¬ ∃ B : State →ₗ[ℝ] State, RangeOne B ∧ Feasible s 1 l B) := by
  exact ⟨⟨_, stencil_symmetric _ _ _ _ _, stencil_range_two _ _ _ _ _, repair_at_one⟩,
    linear_bracket.2 1 (by norm_num)⟩

end Locality
end
end Mhd.HallSixLayer
