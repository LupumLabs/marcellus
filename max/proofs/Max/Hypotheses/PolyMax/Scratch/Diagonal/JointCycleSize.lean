import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleComponent

/-! # Price of the two endpoint inventories at any bit depth -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleSize

open Electrostatics Conditioned JointWeakDeleteGeneric JointWeakDeleteTips
open JointCycleEnds JointCyclePairing JointCycleFlux JointGlobalPartition Finset
open JointGlobalFactors JointGlobalClear JointGlobalRadius JointGlobalTail JointGlobalCount
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {r : Ready p q} {d : Directed q i j}

theorem cells :
    ∃ A : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space},
      Inventory p q T → ∀ L, (T.image (cell p q L)).card ≤ A*n*(L+1)^3 := by
  obtain ⟨A,cap⟩ := component_encard
  refine ⟨A,?_⟩
  intro n _ p q T h L
  let u := ((2:ℝ)^L)⁻¹
  have sub : ↑(T.image (cell p q L)) ⊆ cell p q L '' core p q u := by
    intro C hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    have eq := (h.zeros _).mp hx
    have pos := Resolution.Component.scale_positive h.live eq.1
    exact ⟨x,⟨eq.1,by rw [eq.2,norm_zero]; unfold u; positivity⟩,rfl⟩
  have cost := (Set.encard_le_encard sub).trans (cap (p := p) h.live L le_rfl)
  rwa [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at cost

theorem vertices :
    ∃ A : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} (M : Matching r d) (L : ℕ),
      (univ.image (stop M L)).card ≤ A*(m+1)*(L+1)^3 := by
  obtain ⟨A,inv⟩ := cells
  refine ⟨2*A+1,?_⟩
  intro m _ p q i j r d M L
  let B := reduced p q i j
  let U := (JointWeakDeleteIndex.all p q).image (cell p q L)
  let V := (JointWeakDeleteIndex.all B.1 B.2).image (cell B.1 B.2 L)
  let a := fun C : Set Space => some (true,C)
  let b := fun C : Set Space => some (false,C)
  have sub : univ.image (stop M L) ⊆ U.image a ∪ V.image b ∪ {none} := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    unfold stop
    rcases (M.partner e).val with x|y|z
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem a
        (mem_image_of_mem (cell p q L) x.property)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem b
        (mem_image_of_mem (cell B.1 B.2 L) y.property)))
    exact mem_union_right _ (mem_singleton_self _)
  have ha : (U.image a).card ≤ A*(m+1)*(L+1)^3 :=
    card_image_le.trans (inv (before r) L)
  have hb : (V.image b).card ≤ A*(m+1)*(L+1)^3 :=
    card_image_le.trans ((inv (after r d) L).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  rw [card_singleton]
  have one : 0 < (m+1)*(L+1)^3 := by positivity
  exact (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) one).trans_eq (by ring)

def rate := 1 + 10*(2000*4)^3*64

theorem comparison (n L : ℕ) [NeZero n] : cost n L ≤ rate*n^7*(L+1)^3 := by
  have pos := NeZero.pos n
  have log : (Nat.log 2 n+2)^3 ≤ 64*n := (JointGlobalRate.cubic _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (NeZero.ne n)))
  have sp : span n (steps L) ≤ n * (2000*(L+1)) := by
    unfold span power steps
    apply (Nat.add_le_add_left (show 1 ≤ n from pos) _).trans
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have sz : size n ≤ 4*n*(Nat.log 2 n+2) := by
    unfold JointGlobalFactors.size base order
    nlinarith
  rw [rate,add_mul,one_mul,add_mul,cost,JointGlobalCount.budget]
  refine Nat.add_le_add (((Nat.sub_le _ _).trans (Nat.le_self_pow (by decide : 7 ≠ 0) n)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))) ?_
  calc
    _ ≤ 2*(5*(n*(2000*(L+1))*(4*n*(Nat.log 2 n+2)))^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul sp sz) _))
    _ = 10*(2000*4)^3*n^6*(L+1)^3*(Nat.log 2 n+2)^3 := by ring
    _ ≤ 10*(2000*4)^3*n^6*(L+1)^3*(64*n) := Nat.mul_le_mul_left _ log
    _ = _ := by ring

theorem both (m L : ℕ) [NeZero m] : fee m L ≤ (2*rate+1)*(m+1)^7*(L+1)^3 := by
  have next : cost m L ≤ rate*(m+1)^7*(L+1)^3 :=
    (comparison m L).trans (by gcongr; omega)
  exact (Nat.add_le_add (comparison (m+1) L)
    (Nat.add_le_add next (show 0 < (m+1)^7*(L+1)^3 by positivity))).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleSize
