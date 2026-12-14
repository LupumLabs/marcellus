import Mhd.Kyp.Hall.Contact.System

/-!
# Recovering the split Hall support by scalar elimination

We use scaled adjugates for the first three blocks. The slow right
multiplier is one. Slow X fixes the slow left multiplier, and the seventh
residual then supplies slow Y. Fast X eliminates the first diagonal of
the fourth weight, leaving three equations for three unknowns.
-/

namespace Mhd.HallContrast.Continuation.Dual
noncomputable section
open SplitSupport

def adj (m : ℝ) (H : Block) : Block := ⟨m*H.b, m*H.a, -m*H.d⟩

theorem singular {H : Block} (hb : 0 < H.b) (h : H.det = 0)
    {m : ℝ} (hm : 0 < m) :
    H.Weak ∧ (adj m H).Weak ∧ (adj m H).pair H = 0 := by
  unfold Block.det at h
  refine ⟨?_,?_,?_⟩
  · intro x y
    apply nonneg_of_mul_nonneg_right _ hb
    have hsq := sq_nonneg (H.d*x+H.b*y)
    unfold Block.eval
    linarith only [hsq,congrArg (fun z => z*x^2) h]
  · intro x y
    apply nonneg_of_mul_nonneg_right _ hb
    have hsq := mul_nonneg hm.le (sq_nonneg (H.b*x-H.d*y))
    simp only [Block.eval,adj]
    linarith only [hsq,congrArg (fun z => m*z*y^2) h]
  · simp only [Block.pair,adj]
    linear_combination 2*m*h

theorem singular_pos {H : Block} (hb : 0 < H.b) (hd : H.d < 0) (h : H.det = 0) :
    0 < H.a :=
  pos_of_mul_pos_left (show 0 < H.a*H.b from (sub_eq_zero.mp h).symm ▸
    sq_pos_of_ne_zero hd.ne) hb.le

def slowMultiplier (P : SplitDesign) (ε : ℝ) :=
  gx P ε / (4*(left P.slow 1 ε).b)

theorem slow_equations (P : SplitDesign) (ε : ℝ) (hb : 0 < (left P.slow 1 ε).b)
    (hq : fx P ε * gy P ε - fy P ε * gx P ε = 0) :
    let U := adj (slowMultiplier P ε) (left P.slow 1 ε)
    let V := adj 1 (right P.slow 1 ε)
    gradX U V 1 = 0 ∧ gradY U V P.slow 1 ε = 0 := by
  let m := slowMultiplier P ε
  have hm : m * (4*(left P.slow 1 ε).b) = gx P ε :=
    div_mul_cancel₀ _ (by positivity)
  have hy : m * fy P ε + gy P ε = 0 := by
    apply mul_left_cancel₀ (show 4*(left P.slow 1 ε).b ≠ 0 by positivity)
    unfold fx at hq
    linear_combination fy P ε * hm - hq
  change gradX (adj m _) (adj 1 _) _ = _ ∧ gradY (adj m _) (adj 1 _) _ _ _ = _
  constructor
  · simp only [gradX,adj]
    unfold gx at hm
    linear_combination -hm
  · simp only [gradY,adj]
    unfold fy gy at hy
    linear_combination hy

/-- The remaining equations in the fast left multiplier m and the
off-diagonal T and trailing diagonal E of the fast right weight. -/
structure Elim where
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  y1 : ℝ
  y2 : ℝ
  y3 : ℝ
  z0 : ℝ
  z1 : ℝ
  z2 : ℝ
  z3 : ℝ

namespace Elim

variable (s : Elim)

def Equations (m T E : ℝ) : Prop :=
  s.l2*T = s.l0-s.l1*m ∧
  s.y3*E = s.y1*m-s.y2*T ∧
  s.z0+s.z1*m-s.z2*T-s.z3*E = 0

def t0 := s.l0/s.l2
def t1 := s.l1/s.l2
def e0 := -(s.y2*s.t0)/s.y3
def e1 := (s.y1+s.y2*s.t1)/s.y3
def pivot := s.z3*s.e1-s.z2*s.t1-s.z1
def multiplier := (s.z0-s.z2*s.t0-s.z3*s.e0)/s.pivot

theorem solve (hl : 0 < s.l2) (hy : 0 < s.y3) (hz : 0 < s.pivot) :
    s.Equations s.multiplier (s.t0-s.t1*s.multiplier) (s.e0+s.e1*s.multiplier) := by
  have ht0 : s.l2*s.t0 = s.l0 := mul_div_cancel₀ _ hl.ne'
  have ht1 : s.l2*s.t1 = s.l1 := mul_div_cancel₀ _ hl.ne'
  have he0 : s.y3*s.e0 = -(s.y2*s.t0) := mul_div_cancel₀ _ hy.ne'
  have he1 : s.y3*s.e1 = s.y1+s.y2*s.t1 := mul_div_cancel₀ _ hy.ne'
  have hm : s.pivot*s.multiplier = s.z0-s.z2*s.t0-s.z3*s.e0 :=
    mul_div_cancel₀ _ hz.ne'
  refine ⟨?_,?_,?_⟩
  · linear_combination ht0 - s.multiplier*ht1
  · linear_combination he0 + s.multiplier*he1
  · unfold pivot at hm
    linear_combination -hm

end Elim

def reduced (U V H : Block) (P : SplitDesign) (r ε : ℝ) : Elim :=
  let x := 4*P.slow.Z/3
  let p := x-P.slow.L
  let q := 2*P.fastY/3
  ⟨-gradL U V P.slow ε,
   -2*H.d+15/2*ε*H.b*p,
   2+15/2*ε*(r*p/2+q),
   -2*r*H.d+4/3*H.a-5*ε*(-H.d*x+H.a*q),
   5*ε*p,
   4/3+5*ε*q,
   gradZ U V P.slow 1 ε,
   4*r*H.b-10*ε*(H.b*x-H.d*q+H.b*p),
   10*ε*(r*p/2+q),
   4*r/3⟩

def fourth (H : Block) (r m T E : ℝ) : Block :=
  ⟨m*H.b+r*T/2,E,T⟩

theorem fast_equations (U V H : Block) (P : SplitDesign) (r ε m T E : ℝ)
    (he : (reduced U V H P r ε).Equations m T E) :
    let C := adj m H
    let J := fourth H r m T E
    gradX C J r = 0 ∧ gradY C J P.fast r ε = 0 ∧
    gradZ U V P.slow 1 ε + gradZ C J P.fast r ε = 0 ∧
    gradL U V P.slow ε + gradL C J P.fast ε = 0 := by
  obtain ⟨hl,hy,hz⟩ := he
  simp only [reduced] at hl hy hz
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [gradX,adj,fourth]
    ring
  · simp only [gradY,adj,fourth,SplitDesign.fast]
    linear_combination -hy
  · simp only [gradZ,adj,fourth,SplitDesign.fast] at hz ⊢
    linear_combination hz
  · simp only [gradL,adj,fourth,SplitDesign.fast] at hl ⊢
    linear_combination hl

end
end Mhd.HallContrast.Continuation.Dual
