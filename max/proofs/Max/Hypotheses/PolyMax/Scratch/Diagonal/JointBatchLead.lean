import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoll

/-! # One leading column on either side of a physical probe

With two anchors, the largest initial response picks a real
direction. With one anchor a small absolute price also works
for the opposite direction. No return is added to the family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLead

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
open JointBatchTrim JointBatchMenu
open JointBatchClass (Single Twin)
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

def Top (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis)
    (x : Space) (V : Finset ↥(senders j)) (a : ↥(senders j)) :=
  ∀ l ∈ V, |signed p q j k x l.val| ≤ |signed p q j k x a.val|

omit [NeZero n] in
theorem level (top : Top p q j k x V a) (b : ℕ) : Level p q j k x b V a :=
  fun l hl => (top l hl).trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ (by norm_num)))

theorem best (hl : l ∈ V) (piv : Pivotal p q j k m x V l) :
    ∃ a ∈ V, Top p q j k x V a ∧ Pivotal p q j k m x V a := by
  obtain ⟨a,ha,hi⟩ := V.exists_max_image
    (fun i => |signed p q j k x i.val|) ⟨l,hl⟩
  exact ⟨a,ha,hi,lt_of_lt_of_le piv (hi l hl)⟩

theorem drop (h : Probe p q j T F m i x y k w W) : Probe p q j T F m i x y k w ∅ :=
  ⟨h.anchor,h.vis,h.point,h.later,by simp⟩

theorem cost (d : 0 < demand p q k w.2)
    (low : toll p q i j k x w.2 a ≤ 2) :
    inflow p q i j k x w.2 a ≤ (2:ℝ)^1*demand p q k w.2 := by
  rw [pow_one]
  exact (le_max_left _ (0:ℝ)).trans ((div_le_iff₀ d).mp low)

theorem signedSeat (h : Probe p q j T F m i x y k w W) (ha : a ∈ V)
    (piv : Pivotal p q j k (m+n+2) x V a) (top : Top p q j k x V a)
    (sg : 0 < minor p q (merge q i j) k x * signed p q j k x a.val)
    (d : 0 < demand p q k w.2) (low : toll p q i j k x w.2 a ≤ 2) :
    Seat p q j T F m 1 x V :=
  ⟨i,y,k,w,drop h,a,ha,piv,level top 1,1,abs_one,by rw [one_mul]; exact sg,
    by rw [one_mul]; exact cost d low⟩

theorem absolute (h : Probe p q j T F m i x y k w W) (ha : a ∈ V)
    (piv : Pivotal p q j k (m+n+2) x V a) (lead : Level p q j k x b V a)
    (sp : 0 < slope p q x) (cheap : capacity p q a.val j k w.2 ≤ 2^b*demand p q k w.2) :
    Seat p q j T F m b x V := by
  have pos := (mul_pos (pos m) (pow_pos sp 3)).trans_le h.vis
  have nz := abs_pos.mp pos
  have nz' := abs_pos.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (JointBatchResponse.nonneg p q j (m+n+2) x V)).trans_lt piv)
  have le : |inflow p q i j k x w.2 a| ≤ 2^b*demand p q k w.2 := by
    rw [inflow,abs_mul,JointDoseSign.unit,one_mul]
    exact cheap
  refine ⟨i,y,k,w,drop h,a,ha,piv,lead,?_⟩
  rcases (mul_ne_zero nz nz').lt_or_gt with neg|plus
  · refine ⟨-1,by norm_num,?_,?_⟩
    · rw [neg_one_mul,mul_neg]; exact neg_pos.mpr neg
    rw [neg_one_mul]
    exact (neg_le_abs _).trans le
  exact ⟨1,abs_one,by rw [one_mul]; exact plus,by rw [one_mul]; exact (le_abs_self _).trans le⟩

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
  (good : Good p q j T m F)
include r big sub good

theorem single (large : H+4 < n) (h : Single p q j T F m (H+1) x) :
    covers p q j T F m 1 H x := by
  obtain ⟨i,y,k,w,V,h,many,low⟩ := h
  obtain ⟨di,pair⟩ := real r big sub h
  have off := (ends r di pair).1.1
  have ne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨l,hl,mx⟩ := V.exists_max_image (fun l => magnitude p (delta q j l) x) ne
  obtain ⟨a,ha,top,piv⟩ := best hl (JointBatchResponse.pivot r big off (h.agrees l hl).2.1 mx)
  have sg := (JointBatchUnanimous.each r big off (h.agrees a ha)).2
  exact ⟨V,many,signedSeat h ha piv top sg (measure r big sub good h).1
    ((single_le_sum (f := toll p q i j k x w.2) (fun _ _ => nn ..) ha).trans low)⟩

theorem twin (h : Twin p q j T F m (H+1) x) :
    covers p q j T F m 1 H x := by
  obtain ⟨i,u,y,z,k,w,v,h,g,opp,V,many,low,l,hl,_,base⟩ := h
  obtain ⟨a,ha,top,piv⟩ := best hl base
  have cheap := (single_le_sum (f := JointBatchRoster.cost p q i u j k x w v)
    (fun _ _ => JointBatchRoster.positive ..) ha).trans low
  have nz := abs_pos.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (JointBatchResponse.nonneg p q j (m+n+2) x V)).trans_lt piv)
  have pick : 0 < minor p q (merge q i j) k x * signed p q j k x a.val ∨
      0 < minor p q (merge q u j) k x * signed p q j k x a.val := by
    rcases mul_neg_iff.mp opp with o|o <;> rcases nz.lt_or_gt with e|e
    · exact Or.inr (mul_pos_of_neg_of_neg o.2 e)
    · exact Or.inl (mul_pos o.1 e)
    · exact Or.inl (mul_pos_of_neg_of_neg o.1 e)
    exact Or.inr (mul_pos o.2 e)
  refine ⟨V,by omega,?_⟩
  rcases pick with sg|sg
  · exact signedSeat h ha piv top sg (measure r big sub good h).1 ((le_max_left ..).trans cheap)
  exact signedSeat g ha piv top sg (measure r big sub good g).1 ((le_max_right ..).trans cheap)

theorem rows (large : H+4 < n) :
    JointBatchClass.rows p q j T F m (H+1) ⊆ JointBatchRoll.rows p q j T F m 1 H := by
  intro x hx
  obtain ⟨tx,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨tx,h.elim (single r big sub good large) (twin r big sub good)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLead
