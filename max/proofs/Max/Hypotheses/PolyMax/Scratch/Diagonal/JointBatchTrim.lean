import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTune

/-! # One relatively large affordable column suffices

A strict comparison on a real anchor is obtained for a target
supported on the omitted labels and at most two members of the
pool. There is no assumption on any other cost or direction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrim

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchNine (rest pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open JointBatchGrid JointBatchTune
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

def bits (m b n : ℕ) := m+n+2+n+2*b+6

omit [NeZero n] in
private theorem gain (m n b : ℕ) {t : ℝ} (low : 1 ≤ t*(8*2^b)) :
    tol (bits m b n) * (5*2^b*n) ≤ t*tol (m+n+2) := by
  have lt : (n:ℝ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have eq : tol (bits m b n) = tol (m+n+2) / (2^n*(2^b)^2*64) := by
    rw [bits,tol,tol,pow_add,pow_add _ (m+n+2+n),pow_add _ (m+n+2),
      Nat.mul_comm 2 b,pow_mul]
    norm_num
    ring
  rw [eq,mul_comm t]
  have hp := pos (m+n+2)
  field_simp
  linarith only [lt,mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ 2^n),
    pow_pos (by norm_num : (0:ℝ) < 2) n]

theorem signal {φ : ℝ} (unit : |φ| = 1) (off : ∀ i, x ≠ p i)
    (hl : l ∈ V) (ha : a ∈ V) (hd : d ∈ grid b n)
    (low : 1 ≤ t*(8*2^b))
    (pivot : Pivotal p q j k (m+n+2) x V a)
    (sg : 0 < minor p q (merge q i j) k x * (φ * signed p q j k x a.val))
    (eq : projected p q (tune q j V l a b d-q) k x = t*(φ * signed p q j k x a.val)) :
    Signal p q (tune q j V l a b d) i j k (bits m b n) x := by
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le low) (by positivity)
  rw [Signal,eq,mul_left_comm (minor ..)]
  refine ⟨?_,mul_pos ht sg⟩
  rw [abs_mul,abs_of_pos ht,abs_mul,unit,one_mul]
  have hi : margin p q j (m+n+2) x V < |signed p q j k x a.val| :=
    lt_of_le_of_lt (by linarith only [JointBatchResponse.nonneg p q j (m+n+2) x V]) pivot
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hi ht)
  have sp := pos (bits m b n)
  apply (mul_le_mul_of_nonneg_left (JointBatchTune.size off q hl ha hd)
    (mul_nonneg sp.le (sq_nonneg _))).trans
  have nn : 0 ≤ mass p q j x V :=
    sum_nonneg fun _ _ => (norm_nonneg _).trans (le_max_right ..)
  have h := mul_le_mul_of_nonneg_right (gain m n b low) (mul_nonneg
    (sq_nonneg (slope p q x)) nn)
  change _ ≤ t * (tol (m+n+2) * slope p q x ^ 2 * mass p q j x V)
  linarith only [h]

def Level (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis)
    (x : Space) (b : ℕ) (V : Finset ↥(senders j)) (a : ↥(senders j)) :=
  ∀ l ∈ V, |signed p q j k x l.val| ≤ (2:ℝ)^b * |signed p q j k x a.val|

def Seat (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m b : ℕ) (x : Space) (V : Finset ↥(senders j)) :=
  ∃ i y k w, Probe p q j T F m i x y k w ∅ ∧ ∃ a ∈ V,
    Pivotal p q j k (m+n+2) x V a ∧ Level p q j k x b V a ∧
    ∃ φ : ℝ, |φ| = 1 ∧ 0 < minor p q (merge q i j) k x * (φ * signed p q j k x a.val) ∧
      φ * inflow p q i j k x w.2 a ≤ 2^b * demand p q k w.2

theorem price (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (seat : Seat p q j T F m b x V) :
    ∃ l ∈ V, ∃ a ∈ V, ∃ d ∈ grid b n,
      Claim p q (tune q j V l a b d) j (bits m b n) x := by
  obtain ⟨i,y,k,w,h,a,ha,piv,level,φ,unit,sg,aff⟩ := seat
  obtain ⟨di,pair⟩ := real r big sub h
  have off := (ends r di pair).1.1
  have D := (measure r big sub good h).1
  have card := (card_le_univ V).trans (JointBatchRoster.card j)
  obtain ⟨l,hl,d,hd,t,lo,hi,eq,le⟩ := JointBatchGrid.select
    (fun l : ↥(senders j) => signed p q j k x l.val)
    (inflow p q i j k x w.2) unit card ha
    (right_ne_zero_of_mul (right_ne_zero_of_mul sg.ne')) level
  rw [← shift] at eq
  have vi : Visible p q (merge q i j) k (bits m b n) x :=
    (mul_le_mul_of_nonneg_right (JointOrderPivot.mono (by unfold bits; omega : m ≤ bits m b n))
      (pow_pos (slope_pos ⟨i,r.prepared.active i⟩ off) 3).le).trans h.vis
  refine ⟨l,hl,a,ha,d,hd,i,di,y,pair,k,vi,signal unit off hl ha hd lo piv sg eq,w,h.point,?_⟩
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le lo) (by positivity)
  have cut := le.trans (mul_le_mul_of_nonneg_left aff ht.le)
  rw [shift,show orient p q i j k x *
      adjust V n b l a d (fun u => signed p q j k w.2 u.val) =
        adjust V n b l a d (inflow p q i j k x w.2) by
      simp only [adjust,inflow,Finset.mul_sum,mul_sub]; ring]
  linarith only [cut,D,mul_le_mul_of_nonneg_right hi D.le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrim
