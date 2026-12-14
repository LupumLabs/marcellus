import Mhd.Frontiers.HallSplitInterior

/-!
# A separating functional for split Hall storage

Each nonzero block contributes its null test. At the zero block we use
three fixed directions to expose the diagonal tests directly. Two
directions suffice if one may depend on the contact.
-/

namespace Mhd.HallContrast.SplitContact
noncomputable section

variable (A : SplitContact)

/-- Fast left null-test weight. The fast right dual matrix has rows (D,−F) and (−F,E). -/
def C := (1+A.v/2-A.v^2/3)/(A.r*(A.t^2/3+A.r*A.t/2-1))
def F := A.t*A.C+(1+A.v/2)*A.u-A.v
def E := A.C*(A.t^2+3*A.r*A.t/2)
def D := A.C-A.r*A.F/2

private theorem denom_bounds :
    227/10 ≤ A.r*(A.t^2/3+A.r*A.t/2-1) ∧
      A.r*(A.t^2/3+A.r*A.t/2-1) ≤ 23 := by
  have ht : 0 ≤ A.t := by linarith only [A.ht.1]
  have hr : 0 ≤ A.r := by linarith only [A.hr.1]
  have lo : 84/5 ≤ A.t^2/3+A.r*A.t/2-1 := by
    linarith only [mul_le_mul A.ht.1 A.ht.1 (by norm_num) ht,
      mul_le_mul A.hr.1 A.ht.1 (by norm_num) hr]
  have hi : A.t^2/3+A.r*A.t/2-1 ≤ 1697/100 := by
    linarith only [mul_le_mul A.ht.2 A.ht.2 ht (by norm_num),
      mul_le_mul A.hr.2 A.ht.2 ht (by norm_num)]
  constructor
  · linarith only [mul_le_mul A.hr.1 lo (by norm_num) hr]
  · linarith only [mul_le_mul A.hr.2 hi (by linarith only [lo]) (by norm_num)]

theorem C_bounds : 49/1000 ≤ A.C ∧ A.C ≤ 1/20 := by
  have hd : 0 < A.r*(A.t^2/3+A.r*A.t/2-1) := by linarith only [A.denom_bounds.1]
  have hv : 0 ≤ A.v := by linarith only [A.hv.1]
  unfold C
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [A.denom_bounds.2,A.hv.1,mul_le_mul A.hv.2 A.hv.2 hv (by norm_num)]
  · linarith only [A.denom_bounds.1,A.hv.2,mul_le_mul A.hv.1 A.hv.1 (by norm_num) hv]

theorem F_bounds : 0 < A.F ∧ A.F ≤ 3/50 := by
  have ht : 0 ≤ A.t := by linarith only [A.ht.1]
  have hv : 0 ≤ A.v := by linarith only [A.hv.1]
  have hu : 0 ≤ A.u := by linarith only [A.hu.1]
  have hc : 0 ≤ A.C := by linarith only [A.C_bounds.1]
  unfold F
  constructor
  · linarith only [A.hv.2,A.hu.1,mul_le_mul A.ht.1 A.C_bounds.1 (by norm_num) ht,
      mul_le_mul A.hv.1 A.hu.1 (by norm_num) hv]
  · linarith only [A.hv.1,A.hu.2,mul_le_mul A.ht.2 A.C_bounds.2 hc (by norm_num),
      mul_le_mul A.hv.2 A.hu.2 hu (by norm_num)]

theorem E_bound : 2 ≤ A.E := by
  have hc : 0 ≤ A.C := by linarith only [A.C_bounds.1]
  have ht : 0 ≤ A.t := by linarith only [A.ht.1]
  have hr : 0 ≤ A.r := by linarith only [A.hr.1]
  have he : 50 ≤ A.t^2+3*A.r*A.t/2 := by
    linarith only [mul_le_mul A.ht.1 A.ht.1 (by norm_num) ht,
      mul_le_mul A.hr.1 A.ht.1 (by norm_num) hr]
  unfold E
  linarith only [mul_le_mul A.C_bounds.1 he (by norm_num) hc]

theorem D_bound : 0 < A.D-A.F/10 := by
  unfold D
  linarith only [A.C_bounds.1,A.F_bounds.2,
    mul_le_mul A.hr.2 A.F_bounds.2 A.F_bounds.1.le (by norm_num)]

/-- The supporting functional on four arbitrary symmetric blocks. -/
def weight (B G I J : Block) :=
  (1+A.v/2)*B.eval 1 A.u + G.eval 1 (-A.v) + A.C*I.eval 1 A.t +
    (A.F/10)*J.eval 1 (-10) + (A.D-A.F/10)*J.eval 1 0 + (A.E-10*A.F)*J.eval 0 1

def fastRightWeight (J : Block) := A.weight ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ J

/-- Completing the square gives the same support with two positive weights. -/
theorem two_directions :
    0 < A.D ∧ 0 < A.E-A.F^2/A.D ∧ ∀ J : Block,
      A.fastRightWeight J =
      A.D*J.eval 1 (-A.F/A.D) + (A.E-A.F^2/A.D)*J.eval 0 1 := by
  have hd : 0 < A.D := by linarith only [A.D_bound,A.F_bounds.1]
  refine ⟨hd,sub_pos.mpr ((div_lt_iff₀ hd).mpr ?_),?_⟩
  · have he : 10*A.F < A.E := by linarith only [A.F_bounds.2,A.E_bound]
    linarith only [mul_lt_mul_of_pos_right he hd,mul_pos A.D_bound A.F_bounds.1]
  · intro J
    unfold fastRightWeight weight Block.eval
    field_simp
    ring

/-- A single direction misses the rank-one form on its orthogonal line. -/
theorem one_direction_misses (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ J : Block, J.RankOne ∧ J.eval u v = 0 ∧
      0 < A.fastRightWeight J := by
  let J : Block := ⟨v^2,u^2,-u*v⟩
  have eval (x y : ℝ) : J.eval x y = (v*x-u*y)^2 := by unfold J Block.eval; ring
  have hw : J.Weak := fun x y => by rw [eval]; exact sq_nonneg _
  refine ⟨J,⟨hw,by unfold J Block.det; ring,?_⟩,by rw [eval]; ring,?_⟩
  · exact hn.symm.imp sq_pos_of_ne_zero sq_pos_of_ne_zero
  · obtain ⟨hd,he,h⟩ := A.two_directions
    rw [h]
    by_cases hu : u = 0
    · have hv := hn.resolve_left (not_not.mpr hu)
      simp only [eval,hu,zero_mul,sub_zero,mul_one,mul_zero]
      positivity
    · have hp : 0 < J.eval 0 1 := by simpa [J,Block.eval] using sq_pos_of_ne_zero hu
      exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (hw _ _)) (mul_pos he hp)

private def score (p q : Design) (r : ℝ) :=
  A.weight (left p 1 0) (right p 1 0) (left q r 0) (right q r 0)

private theorem score_self : A.score A.p A.q A.r = 0 := by
  simp only [score,weight,A.slowLeft_zero,A.slowRight_zero,A.fastLeft_zero,A.fastRight]
  simp [Block.eval]

def gain (q : Design) :=
  (4*A.E/3-4*A.C)*q.Z - 2*A.C*A.t*q.Y - 2*A.F*q.X

variable {p q : Design} {r : ℝ}

set_option maxHeartbeats 800000 in
private theorem score_eq (hz : p.Z = q.Z) (hl : p.L = q.L) (r : ℝ) :
    A.score p q r = (A.r-r)*A.gain q := by
  have hd : 0 < A.r*(A.t^2/3+A.r*A.t/2-1) := by linarith only [A.denom_bounds.1]
  have hc : A.C*(A.r*(A.t^2/3+A.r*A.t/2-1)) = 1+A.v/2-A.v^2/3 :=
    div_mul_cancel₀ _ hd.ne'
  rw [← zero_add ((A.r-r)*_), ← A.score_self]
  simp only [score,weight,gain,Block.eval,left,right,Block.penalize,hz,hl,A.hz,A.hl,D,E,F]
  linear_combination 4/3*(p.Y-A.p.Y)*A.dependent - 4*(q.Z-A.q.Z)*hc

private theorem gain_pos_of
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak)
    (hz : p.Z = q.Z) (hr : A.r ≤ r) : 0 < A.gain q := by
  obtain ⟨a,b⟩ := hq.1.diagonal
  have d := hq.2.diagonal.2
  have g := hp.1.diagonal.1
  have h := hp.2.diagonal.1
  norm_num [left,right,Block.penalize,hz] at a b d g h
  have hZ : 1/2 ≤ q.Z := by linarith only [g,h]
  have hX : q.X ≤ 9/20 := by linarith only [a,b,d]
  have hY : q.Y ≤ 0 := by
    linarith only [d,mul_le_mul (A.hr.1.trans hr) hZ (by norm_num)
      (by linarith only [A.hr.1,hr])]
  have hc : 0 ≤ A.C := by linarith only [A.C_bounds.1]
  have ht : 0 ≤ A.t := by linarith only [A.ht.1]
  have he : 2 ≤ 4*A.E/3-4*A.C := by linarith only [A.E_bound,A.C_bounds.2]
  unfold gain
  linarith only [mul_le_mul he hZ (by norm_num) (by linarith only [he]),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc ht) hY,
    mul_le_mul_of_nonneg_left hX A.F_bounds.1.le,A.F_bounds.2]

private theorem weight_lower {B G I J : Block}
    (hB : B.Weak) (hG : G.Weak) (hI : I.Weak) (hJ : J.Weak) :
    B.eval 1 A.u ≤ A.weight B G I J ∧ (A.weight B G I J = 0 →
      B.eval 1 A.u = 0 ∧ I.eval 1 A.t = 0 ∧ J.eval 1 0 = 0 ∧ J.eval 0 1 = 0) := by
  have ha : 0 < 1+A.v/2 := by linarith only [A.hv.1]
  have hc : 0 < A.C := by linarith only [A.C_bounds.1]
  have hf : 0 < A.F/10 := by linarith only [A.F_bounds.1]
  have he : 0 < A.E-10*A.F := by linarith only [A.E_bound,A.F_bounds.2]
  have a := mul_nonneg ha.le (hB 1 A.u)
  have b := hG 1 (-A.v)
  have c := mul_nonneg hc.le (hI 1 A.t)
  have d := mul_nonneg hf.le (hJ 1 (-10))
  have e := mul_nonneg A.D_bound.le (hJ 1 0)
  have f := mul_nonneg he.le (hJ 0 1)
  unfold weight
  constructor
  · linarith only [b,c,d,e,f,mul_nonneg (show 0 ≤ A.v by linarith only [A.hv.1]) (hB 1 A.u)]
  intro hs
  refine ⟨(mul_eq_zero.mp (show (1+A.v/2)*B.eval 1 A.u = 0 from ?_)).resolve_left ha.ne',
    (mul_eq_zero.mp (show A.C*I.eval 1 A.t = 0 from ?_)).resolve_left hc.ne',
    (mul_eq_zero.mp (show (A.D-A.F/10)*J.eval 1 0 = 0 from ?_)).resolve_left A.D_bound.ne',
    (mul_eq_zero.mp (show (A.E-10*A.F)*J.eval 0 1 = 0 from ?_)).resolve_left he.ne'⟩
  all_goals linarith only [a,b,c,d,e,f,hs]

private theorem score_lower
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak) :
    (left p 1 0).eval 1 A.u ≤ A.score p q r ∧ (A.score p q r = 0 →
      (left p 1 0).eval 1 A.u = 0 ∧ (left q r 0).eval 1 A.t = 0 ∧
      (right q r 0).eval 1 0 = 0 ∧ (right q r 0).eval 0 1 = 0) :=
  A.weight_lower hp.1 hp.2 hq.1 hq.2

/-- A sharp affine upper bound for arbitrary independent mixed coefficients. -/
theorem upper
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak)
    (hz : p.Z = q.Z) (hl : p.L = q.L) : r ≤ A.r := by
  by_contra! h
  have H := (hp.1 1 A.u).trans (A.score_lower hp hq).1
  rw [A.score_eq hz hl r] at H
  exact H.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h) (A.gain_pos_of hp hq hz h.le))

theorem null_row {M : Block} {t : ℝ} (h : M.Weak) (he : M.eval 1 t = 0) :
    M.d+M.b*t = 0 := by
  have hv := h (M.b+1) (t-M.d)
  have hid : M.eval (M.b+1) (t-M.d) =
      (M.b+1)^2*M.eval 1 t-(M.b+2)*(M.d+M.b*t)^2 := by
    unfold Block.eval
    ring
  rw [hid,he,mul_zero,zero_sub,neg_nonneg] at hv
  have hb : 0 < M.b+2 := by linarith only [h.diagonal.2]
  by_contra hn
  exact hv.not_gt (mul_pos hb (sq_pos_of_ne_zero hn))

private theorem same_y {s t : ℝ}
    (hp : (left p s 0).Weak) (hq : (left q s 0).Weak) (hl : p.L = q.L)
    (a : (left p s 0).eval 1 t = 0) (b : (left q s 0).eval 1 t = 0)
    (h : 0 < s+4*t/3) : p.Y = q.Y := by
  have u := null_row hp a
  have v := null_row hq b
  norm_num [left,Block.penalize,hl] at u v
  apply mul_left_cancel₀ h.ne'
  linarith only [u,v]

/-- The zero fast block and the null tests determine all six coefficients. -/
theorem unique
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak)
    (hz : p.Z = q.Z) (hl : p.L = q.L) (he : r = A.r) :
    p = A.p ∧ q = A.q := by
  subst r
  have hs : A.score p q A.r = 0 := by rw [A.score_eq hz hl,sub_self,zero_mul]
  obtain ⟨a,b,d,e⟩ := (A.score_lower hp hq).2 hs
  have f := null_row hq.2 d
  norm_num [right,Block.penalize,Block.eval] at d e f
  have hX : q.X = A.q.X := by linarith only [A.hx,d]
  have hL : q.L = A.q.L := by
    rw [hX,A.hx] at f
    linarith only [f,A.hw]
  have hY := same_y hq.1 A.hq.1 hL b A.fastLeft_zero (by linarith only [A.hr.1,A.ht.1])
  have hZ : q.Z = A.q.Z := by
    apply mul_left_cancel₀ (show A.r ≠ 0 by linarith only [A.hr.1])
    linarith only [hY,A.hy,e]
  have hw := hl.trans (hL.trans A.hl.symm)
  have ht := hz.trans (hZ.trans A.hz.symm)
  have hy := same_y hp.1 A.hp.1 hw a A.slowLeft_zero (by linarith only [A.hu.1])
  have hx : p.X = A.p.X := by
    have a' := A.slowLeft_zero
    norm_num [left,Block.penalize,Block.eval,hw,ht,hy] at a a'
    linarith only [a,a']
  have ext {x y : Design} (e₁ : x.X = y.X) (e₂ : x.Y = y.Y) (e₃ : x.Z = y.Z)
      (e₄ : x.L = y.L) : x = y := by
    cases x
    cases y
    congr
  exact ⟨ext hx hy ht hw,ext hX hY hZ hL⟩

private theorem gain_bound
    (hp : (left p 1 0).Weak ∧ (right p 1 0).Weak)
    (hq : (left q r 0).Weak ∧ (right q r 0).Weak) (hz : p.Z = q.Z) :
    A.gain q ≤ 4 := by
  have h : Weak p 0 0 := ⟨hp.1,hp.2,by simpa [ratio] using hp⟩
  obtain ⟨_,_,_,_,hz₁,hz₂,_⟩ := h.bounds
  rw [hz] at hz₁ hz₂
  have hY := hq.1.diagonal.2
  have hX := hq.2.diagonal.1
  norm_num [left,right,Block.penalize] at hY hX
  have hc : 0 ≤ A.C := by linarith only [A.C_bounds.1]
  have ht : 0 ≤ A.t := by linarith only [A.ht.1]
  have hr : 0 ≤ A.r := by linarith only [A.hr.1]
  have he : A.t^2+3*A.r*A.t/2 ≤ 60 := by
    linarith only [mul_le_mul A.ht.2 A.ht.2 ht (by norm_num),
      mul_le_mul A.hr.2 A.ht.2 ht (by norm_num)]
  have hE : A.E ≤ 3 := by
    unfold E
    linarith only [mul_le_mul A.C_bounds.2 he (by positivity) (by norm_num)]
  have hZ : 0 ≤ q.Z := by linarith only [hz₁]
  have hi : 0 ≤ q.X := by linarith only [hX]
  have hj : -q.Y ≤ 7/20 := by linarith only [hY]
  unfold gain
  linarith only [mul_le_mul hE hz₂ hZ (by norm_num), mul_nonneg hc hZ,
    mul_nonneg A.F_bounds.1.le hi,mul_le_mul_of_nonneg_left hj (mul_nonneg hc ht),
    mul_le_mul A.C_bounds.2 A.ht.2 ht (by norm_num)]

private theorem penalty {ε : ℝ} (he : 0 < ε)
    (hp : (left p 1 ε).Weak) (h : Weak p 0 0) :
    ε ≤ (left p 1 0).eval 1 A.u := by
  obtain ⟨_,_,hy,_,hz,_⟩ := h.bounds
  have hu : 0 ≤ A.u := by linarith only [A.hu.1]
  have hb : 3/5 ≤ 4*p.Z/3+2*p.Y/3*A.u := by
    linarith only [hz,mul_le_mul_of_nonneg_right hy hu,A.hu.2]
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb 2) he.le
  have ha := hp 1 A.u
  unfold left at ha ⊢
  rw [Block.eval_penalize] at ha ⊢
  linarith only [ha,hc,he]

/-- A positive quadratic penalty costs a uniform amount of rate separation. -/
theorem gap {ε : ℝ} (he : 0 < ε)
    (hp : (left p 1 ε).Weak ∧ (right p 1 ε).Weak)
    (hq : (left q r ε).Weak ∧ (right q r ε).Weak)
    (hz : p.Z = q.Z) (hl : p.L = q.L) : ε/4 ≤ A.r-r := by
  have a : (left p 1 0).Weak ∧ (right p 1 0).Weak :=
    ⟨Block.Weak.relax hp.1 he.le,Block.Weak.relax hp.2 he.le⟩
  have b : (left q r 0).Weak ∧ (right q r 0).Weak :=
    ⟨Block.Weak.relax hq.1 he.le,Block.Weak.relax hq.2 he.le⟩
  have h : Weak p 0 0 := ⟨a.1,a.2,by simpa [ratio] using a⟩
  have h₁ := (A.penalty he hp.1 h).trans (A.score_lower a b).1
  rw [A.score_eq hz hl r] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (A.gain_bound a b hz) (sub_nonneg.mpr (A.upper a b hz hl))
  linarith only [h₁,h₂]

/-- The affine support vanishes at the critical contrast for every trial pair. -/
theorem weight_zero (P : SplitDesign) :
    A.weight (left P.slow 1 0) (right P.slow 1 0)
      (left P.fast A.r 0) (right P.fast A.r 0) = 0 := by
  change A.score P.slow P.fast A.r = 0
  rw [A.score_eq (p := P.slow) (q := P.fast) rfl rfl,sub_self,zero_mul]

/-- Support gained per unit decrease in contrast. -/
def contrastGain (P : SplitDesign) := 2/3 * A.gain P.fast

/-- The positive rank-one term subtracted per unit penalty. -/
def penaltyBlock (x y : ℝ) : Block := ⟨15/4*x^2,15/4*y^2,15/4*x*y⟩

/-- Support lost per unit inverse squared rate. -/
def cost (P : SplitDesign) :=
  A.weight (penaltyBlock (4*P.slow.Z/3) (2*P.slow.Y/3))
    (penaltyBlock (4*P.slow.Z/3-P.slow.L) (2*P.slow.Y/3))
    (penaltyBlock (4*P.fast.Z/3) (2*P.fast.Y/3))
    (penaltyBlock (4*P.fast.Z/3-P.fast.L) (2*P.fast.Y/3))

theorem gain_pos : 0 < A.contrastGain A.design := by
  rw [contrastGain,fast_eq]
  exact mul_pos (by norm_num) (A.gain_pos_of A.hp A.hq A.hz le_rfl)

private theorem penaltyBlock_eval (x y u v : ℝ) :
    (penaltyBlock x y).eval u v = 15/4*(x*u+y*v)^2 := by
  unfold penaltyBlock Block.eval
  ring

private theorem penaltyBlock_weak (x y : ℝ) : (penaltyBlock x y).Weak := by
  intro u v
  rw [penaltyBlock_eval]
  positivity

theorem cost_pos : 0 < A.cost A.design := by
  unfold cost
  refine lt_of_lt_of_le ?_ (A.weight_lower (penaltyBlock_weak _ _) (penaltyBlock_weak _ _)
    (penaltyBlock_weak _ _) (penaltyBlock_weak _ _)).1
  obtain ⟨_,_,hy,_,hz,_⟩ := A.weak.slow.bounds
  have hu : 0 ≤ A.u := by linarith only [A.hu.1]
  rw [penaltyBlock_eval]
  exact mul_pos (by norm_num) (sq_pos_of_pos (by
    linarith only [hz,mul_le_mul_of_nonneg_right hy hu,A.hu.2]))

set_option maxHeartbeats 800000 in
theorem support_eq (P : SplitDesign) (c ε : ℝ) :
    A.weight (left P.slow 1 ε) (right P.slow 1 ε)
      (left P.fast (ratio c) ε) (right P.fast (ratio c) ε) =
      (A.contrast-c)*A.contrastGain P - ε*A.cost P := by
  have h : (A.contrast-c)*A.contrastGain P = A.score P.slow P.fast (ratio c) := by
    rw [A.score_eq (p := P.slow) (q := P.fast) rfl rfl,contrastGain,contrast,ratio]
    ring
  rw [h]
  unfold score cost weight left right Block.eval Block.penalize penaltyBlock
  ring

theorem budget {P : SplitDesign} {c ε : ℝ} (h : P.Weak c ε) :
    ε*A.cost P ≤ (A.contrast-c)*A.contrastGain P := by
  rw [← sub_nonneg,← A.support_eq]
  exact (h.1 1 A.u).trans (A.weight_lower h.1 h.2.1 h.2.2.1 h.2.2.2).1

end
end Mhd.HallContrast.SplitContact
