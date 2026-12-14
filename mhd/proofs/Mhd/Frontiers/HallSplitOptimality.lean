import Mhd.Frontiers.HallSplitSupport

/-!
# Global optimality from a moving support for split Hall storage

At each candidate we freeze four matrix weights. Six scalar equations cancel
the linear part in the design, leaving a global quadratic identity. The fast
right weight makes the penalty cost positive on every feasible design.
At positive penalty the quadratic kernel and the left contacts together
determine all six coordinates.
-/

namespace Mhd.HallContrast
noncomputable section

/-- Symmetric trace pairing, counting both off-diagonal entries. -/
def Block.pair (U M : Block) := U.a*M.a + 2*U.d*M.d + U.b*M.b

theorem Block.Weak.pair_nonneg {U M : Block} (hu : U.Weak) (hm : M.Weak) :
    0 ≤ U.pair M := by
  rcases hu.diagonal.1.eq_or_lt with h|h
  · have hd := hu.det_nonneg
    unfold Block.det at hd
    rw [← h,zero_mul,zero_sub,neg_nonneg] at hd
    have he := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
    simpa [Block.pair,← h,he] using mul_nonneg hu.diagonal.2 hm.diagonal.2
  · apply nonneg_of_mul_nonneg_right _ h
    have h₁ := hm U.a U.d
    have h₂ := mul_nonneg hu.det_nonneg hm.diagonal.2
    unfold Block.pair
    unfold Block.eval at h₁
    unfold Block.det at h₂
    linarith only [h₁,h₂]

/-- Weights for slow left, slow right, fast left and fast right respectively. -/
structure SplitSupport where
  A : Block
  B : Block
  C : Block
  J : Block
  hA : A.Weak
  hB : B.Weak
  hC : C.Weak
  hJ : J.Strict

namespace SplitSupport

variable (W : SplitSupport) {P Q : SplitDesign} {c ε η : ℝ}

def score (P : SplitDesign) (c ε : ℝ) :=
  W.A.pair (left P.slow 1 ε) + W.B.pair (right P.slow 1 ε) +
  W.C.pair (left P.fast (ratio c) ε) + W.J.pair (right P.fast (ratio c) ε)

/-- Quadratic penalty cost, independent of both X coordinates. -/
def cost (y₀ y₁ z l : ℝ) :=
  15/4 * (W.A.eval (4*z/3) (2*y₀/3) + W.B.eval (4*z/3-l) (2*y₀/3) +
    W.C.eval (4*z/3) (2*y₁/3) + W.J.eval (4*z/3-l) (2*y₁/3))

/-- One mode contributes four partial derivatives. The two modes share Z and L. -/
def gradX (U V : Block) (r : ℝ) := -4*U.a + 4*V.a - 2*r*V.d

def gradY (U V : Block) (p : Design) (r ε : ℝ) :=
  2*r*U.d + 4/3*(U.b-V.b) - 5*ε*
    (U.d*(4*p.Z/3) + U.b*(2*p.Y/3) + V.d*(4*p.Z/3-p.L) + V.b*(2*p.Y/3))

def gradZ (U V : Block) (p : Design) (r ε : ℝ) :=
  4*r*U.a - 4*r/3*V.b - 10*ε*
    (U.a*(4*p.Z/3) + U.d*(2*p.Y/3) + V.a*(4*p.Z/3-p.L) + V.d*(2*p.Y/3))

def gradL (U V : Block) (p : Design) (ε : ℝ) :=
  2*(U.d+V.d) + 15/2*ε*(V.a*(4*p.Z/3-p.L) + V.d*(2*p.Y/3))

/-- A local certificate, involving only the proposed design and weights. -/
structure Contact (P : SplitDesign) (c ε : ℝ) : Prop where
  feasible : P.Weak c ε
  complementary : W.score P c ε = 0
  slowX : gradX W.A W.B 1 = 0
  slowY : gradY W.A W.B P.slow 1 ε = 0
  fastX : gradX W.C W.J (ratio c) = 0
  fastY : gradY W.C W.J P.fast (ratio c) ε = 0
  sharedZ : gradZ W.A W.B P.slow 1 ε + gradZ W.C W.J P.fast (ratio c) ε = 0
  sharedL : gradL W.A W.B P.slow ε + gradL W.C W.J P.fast ε = 0

theorem cost_nonneg (y₀ y₁ z l : ℝ) : 0 ≤ W.cost y₀ y₁ z l :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (W.hA _ _) (W.hB _ _))
    (W.hC _ _)) (W.hJ.weak _ _))

private theorem fast_bounds (hq : Q.Weak c η) (he : 0 ≤ η) :
    Q.fastX ≤ 9/20 ∧ Q.fastY ≤ -(3/20) := by
  obtain ⟨h₁,h₂⟩ := (hq.relax he).2.2
  obtain ⟨ha,hb⟩ := h₂.diagonal
  have hd := h₁.diagonal.1
  norm_num [left,right,Block.penalize,SplitDesign.fast] at ha hb hd
  have hf := h₁.diagonal.2
  norm_num [left,Block.penalize,SplitDesign.fast] at hf
  constructor <;> linarith only [ha,hb,hd,hf]

theorem cost_pos (hq : Q.Weak c η) (he : 0 ≤ η) :
    0 < W.cost Q.slow.Y Q.fastY Q.slow.Z Q.slow.L := by
  have hy := (fast_bounds hq he).2
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (W.hA _ _) (W.hB _ _)) (W.hC _ _))
    (W.hJ.positive _ _ (.inr (by linarith only [hy]))))

theorem score_nonneg (hq : Q.Weak c η) : 0 ≤ W.score Q c η :=
  add_nonneg (add_nonneg (add_nonneg (W.hA.pair_nonneg hq.1) (W.hB.pair_nonneg hq.2.1))
    (W.hC.pair_nonneg hq.2.2.1)) (W.hJ.weak.pair_nonneg hq.2.2.2)

private theorem mode_expansion (U V : Block) (p q : Design) (r ε η : ℝ) :
    U.pair (left q r η) + V.pair (right q r η) =
    U.pair (left p r ε) + V.pair (right p r ε) +
    gradX U V r * (q.X-p.X) + gradY U V p r ε * (q.Y-p.Y) +
    gradZ U V p r ε * (q.Z-p.Z) + gradL U V p ε * (q.L-p.L) -
    ε*(15/4*(U.eval (4*(q.Z-p.Z)/3) (2*(q.Y-p.Y)/3) +
      V.eval (4*(q.Z-p.Z)/3-(q.L-p.L)) (2*(q.Y-p.Y)/3))) -
    (η-ε)*(15/4*(U.eval (4*q.Z/3) (2*q.Y/3) + V.eval (4*q.Z/3-q.L) (2*q.Y/3))) := by
  unfold Block.pair left right Block.penalize Block.eval gradX gradY gradZ gradL
  ring

variable {W}

/-- The exact support identity holds for every trial design and penalty. -/
theorem Contact.score_eq (h : W.Contact P c ε) (Q : SplitDesign) (η : ℝ) :
    W.score Q c η =
      -ε * W.cost (Q.slow.Y-P.slow.Y) (Q.fastY-P.fastY) (Q.slow.Z-P.slow.Z)
        (Q.slow.L-P.slow.L) - (η-ε) * W.cost Q.slow.Y Q.fastY Q.slow.Z Q.slow.L := by
  have h₀ := mode_expansion W.A W.B P.slow Q.slow 1 ε η
  have h₁ := mode_expansion W.C W.J P.fast Q.fast (ratio c) ε η
  rw [h.slowX,h.slowY] at h₀
  rw [h.fastX,h.fastY] at h₁
  have hz := h.sharedZ
  have hl := h.sharedL
  have hc := h.complementary
  unfold score at hc ⊢
  unfold cost
  simp only [SplitDesign.fast] at h₁ hz hl hc ⊢
  linear_combination h₀ + h₁ + hc + (Q.slow.Z-P.slow.Z)*hz + (Q.slow.L-P.slow.L)*hl

/-- A feasible candidate with these local checks attains the globally greatest
penalty at its contrast. This includes the zero-penalty endpoint. -/
theorem Contact.greatest (h : W.Contact P c ε) (he : 0 ≤ ε) :
    IsGreatest {η : ℝ | ∃ Q : SplitDesign, Q.Weak c η} ε := by
  refine ⟨⟨P,h.feasible⟩,?_⟩
  rintro η ⟨Q,hq⟩
  by_contra! ht
  have hs := W.score_nonneg hq
  rw [h.score_eq] at hs
  exact hs.not_gt (sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (W.cost_nonneg _ _ _ _))
    (mul_pos (sub_pos.mpr ht) (W.cost_pos hq (he.trans ht.le)))))

/-- Under the additional diagonal tests the only free directions of the cost
are the two X coordinates omitted from its arguments. -/
theorem cost_eq_zero_iff (ha : 0 < W.A.b) (hc : 0 < W.C.a) (y₀ y₁ z l : ℝ) :
    W.cost y₀ y₁ z l = 0 ↔ y₀ = 0 ∧ y₁ = 0 ∧ z = 0 ∧ l = 0 := by
  constructor
  · intro h
    unfold cost at h
    have a := W.hA (4*z/3) (2*y₀/3)
    have b := W.hB (4*z/3-l) (2*y₀/3)
    have d := W.hC (4*z/3) (2*y₁/3)
    have hj : 4*z/3-l = 0 ∧ 2*y₁/3 = 0 := by
      by_contra hn
      exact (W.hJ.positive _ _ (not_and_or.mp hn)).not_ge (by linarith only [h,a,b,d])
    have e := W.hJ.weak (4*z/3-l) (2*y₁/3)
    have hz : z = 0 := by
      have hd : W.C.eval (4*z/3) (2*y₁/3) ≤ 0 := by linarith only [h,a,b,e]
      norm_num [Block.eval,hj.2] at hd
      by_contra hn
      exact hd.not_gt (mul_pos hc (sq_pos_of_ne_zero (fun he => hn (by linarith only [he]))))
    refine ⟨?_,by linarith only [hj.2],hz,by linarith only [hj.1,hz]⟩
    have hd : W.A.eval (4*z/3) (2*y₀/3) ≤ 0 := by linarith only [h,b,d,e]
    norm_num [Block.eval,hz] at hd
    by_contra hn
    exact hd.not_gt (mul_pos ha (sq_pos_of_ne_zero (fun he => hn (by linarith only [he]))))
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [cost,Block.eval]

private theorem left_contacts (hq : Q.Weak c ε) (hs : W.score Q c ε = 0) :
    W.A.pair (left Q.slow 1 ε) = 0 ∧ W.C.pair (left Q.fast (ratio c) ε) = 0 := by
  have a := W.hA.pair_nonneg hq.1
  have b := W.hB.pair_nonneg hq.2.1
  have d := W.hC.pair_nonneg hq.2.2.1
  have e := W.hJ.weak.pair_nonneg hq.2.2.2
  unfold score at hs
  constructor <;> linarith only [a,b,d,e,hs]

private theorem left_injective {U : Block} {p q : Design} {r : ℝ}
    (hu : 0 < U.a) (hp : U.pair (left p r ε) = 0) (hq : U.pair (left q r ε) = 0)
    (hy : q.Y = p.Y) (hz : q.Z = p.Z) (hl : q.L = p.L) : q.X = p.X := by
  simp only [Block.pair,left,Block.penalize,hy,hz,hl] at hp hq
  apply mul_left_cancel₀ hu.ne'
  linarith only [hp,hq]

/-- The quadratic kernel fixes Y₀, Y₁, Z, L. The two complementary left
pairings then fix X₀ and X₁, giving uniqueness among all feasible designs. -/
theorem Contact.unique (h : W.Contact P c ε) (he : 0 < ε)
    (ha : 0 < W.A.a) (hb : 0 < W.A.b) (hc : 0 < W.C.a) (hq : Q.Weak c ε) :
    Q = P := by
  have hs := W.score_nonneg hq
  have heq := h.score_eq Q ε
  rw [sub_self,zero_mul,sub_zero] at heq
  have hzero := le_antisymm (heq.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (W.cost_nonneg _ _ _ _))) hs
  have hcost := (mul_eq_zero.mp (heq.symm.trans hzero)).resolve_left (neg_ne_zero.mpr he.ne')
  obtain ⟨hu,hv,hz,hl⟩ := (cost_eq_zero_iff hb hc _ _ _ _).mp hcost
  obtain ⟨a,b⟩ := left_contacts h.feasible h.complementary
  obtain ⟨d,e⟩ := left_contacts hq hzero
  have hx := left_injective ha a d (sub_eq_zero.mp hu) (sub_eq_zero.mp hz) (sub_eq_zero.mp hl)
  have hy : Q.fastX = P.fastX :=
    left_injective hc b e (sub_eq_zero.mp hv) (sub_eq_zero.mp hz) (sub_eq_zero.mp hl)
  change (⟨⟨Q.slow.X,Q.slow.Y,Q.slow.Z,Q.slow.L⟩,Q.fastX,Q.fastY⟩ : SplitDesign) = P
  rw [hx,hy,sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_eq_zero.mp hz,sub_eq_zero.mp hl]

/-- Three scalar checks give a positive contrast gain throughout the full
feasible box. They are independent of the location of any other branch. -/
theorem Contact.greatest_contrast (h : W.Contact P c ε) (he : 0 ≤ ε)
    (hc : 0 ≤ W.C.d) (hj : W.J.d ≤ 0)
    (hg : 0 < (4/3*W.J.b-4*W.C.a)/2 + 9/10*W.J.d) :
    IsGreatest {d : ℝ | ∃ Q : SplitDesign, Q.Weak d ε} c := by
  refine ⟨⟨P,h.feasible⟩,?_⟩
  rintro d ⟨Q,hq⟩
  by_contra! ht
  obtain ⟨hx,hy⟩ := fast_bounds hq he
  obtain ⟨_,_,_,_,hz,_⟩ := (hq.relax he).slow.bounds
  have hb : 0 ≤ 4/3*W.J.b-4*W.C.a := by linarith only [hg,hj]
  have hp : 0 < (4/3*W.J.b-4*W.C.a)*Q.slow.Z - 2*W.C.d*Q.fastY + 2*W.J.d*Q.fastX := by
    linarith only [hg,mul_le_mul_of_nonneg_left hz hb,mul_le_mul_of_nonpos_left hx hj,
      mul_nonpos_of_nonneg_of_nonpos hc (show Q.fastY ≤ 0 by linarith only [hy])]
  have hr : ratio c < ratio d := by unfold ratio; linarith only [ht]
  have hd : W.score Q d ε < W.score Q c ε := by
    have H := mul_pos (sub_pos.mpr hr) hp
    simp only [score,Block.pair,left,right,Block.penalize,SplitDesign.fast]
    linarith only [H]
  have hs := (W.score_nonneg hq).trans_lt hd
  rw [h.score_eq,sub_self,zero_mul,sub_zero] at hs
  exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (W.cost_nonneg _ _ _ _))

end SplitSupport

/-- A scaled null-line test in matrix coordinates. -/
def Block.lineWeight (a t : ℝ) : Block := ⟨a,a*t^2,a*t⟩

theorem Block.lineWeight_weak {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (Block.lineWeight a t).Weak := by
  intro x y
  rw [show (Block.lineWeight a t).eval x y = a*(x+t*y)^2 by
    unfold Block.lineWeight Block.eval
    ring]
  exact mul_nonneg ha (sq_nonneg _)

theorem Block.lineWeight_pair (a t : ℝ) (M : Block) :
    (Block.lineWeight a t).pair M = a*M.eval 1 t := by
  unfold Block.lineWeight Block.eval Block.pair
  ring

namespace SplitContact

variable (A : SplitContact)

/-- The existing exact affine endpoint supplies an instance of the moving
certificate with the same normalization as its three null-line tests. -/
def endpointSupport : SplitSupport where
  A := Block.lineWeight (1+A.v/2) A.u
  B := Block.lineWeight 1 (-A.v)
  C := Block.lineWeight A.C A.t
  J := ⟨A.D,A.E,-A.F⟩
  hA := Block.lineWeight_weak (by linarith only [A.hv.1]) _
  hB := Block.lineWeight_weak zero_le_one _
  hC := Block.lineWeight_weak (by linarith only [A.C_bounds.1]) _
  hJ := by
    obtain ⟨hd,he,_⟩ := A.two_directions
    refine ⟨hd,?_⟩
    have h := (div_lt_iff₀ hd).mp (sub_pos.mp he)
    dsimp only
    linarith only [h]

open SplitSupport in
theorem endpoint_contact : A.endpointSupport.Contact A.design A.contrast 0 := by
  have hd : A.r*(A.t^2/3+A.r*A.t/2-1) ≠ 0 := by
    intro hz
    have hc := A.C_bounds.1
    rw [C,hz,div_zero] at hc
    norm_num at hc
  have hc : A.C*(A.r*(A.t^2/3+A.r*A.t/2-1)) = 1+A.v/2-A.v^2/3 :=
    div_mul_cancel₀ _ hd
  refine ⟨A.weak,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [score,A.ratio_contrast,A.fast_eq]
    change (Block.lineWeight (1+A.v/2) A.u).pair (left A.p 1 0) +
      (Block.lineWeight 1 (-A.v)).pair (right A.p 1 0) +
      (Block.lineWeight A.C A.t).pair (left A.q A.r 0) +
      (⟨A.D,A.E,-A.F⟩ : Block).pair (right A.q A.r 0) = 0
    rw [Block.lineWeight_pair,Block.lineWeight_pair,Block.lineWeight_pair,
      A.slowLeft_zero,A.slowRight_zero,A.fastLeft_zero,A.fastRight]
    simp [Block.pair]
  all_goals simp only [endpointSupport,Block.lineWeight,gradX,gradY,gradZ,gradL,
    A.ratio_contrast,D,E,F,mul_zero,zero_mul,sub_zero,add_zero]
  · ring
  · linear_combination 4/3*A.dependent
  · ring
  · ring
  · linear_combination -4*hc
  · ring

end SplitContact
end
end Mhd.HallContrast
