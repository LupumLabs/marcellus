import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharts
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceQuadratic
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSandwich

/-! # From two strict Coulomb chart tests to a compact family

Intersect the enclosure with both weak inequalities before multiplying.
This excludes the spurious branch with two negative factors. The degree
budget is the sum of the test degrees plus six for the chart boundary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDetection

open Set MvPolynomial Conditioned Packing.Charts
open JointMixedSandwich JointMixedDetector JointMixedForm JointMixedPrism
  JointSliceQuadratic JointSliceCharts JointSliceSeed JointSlicePanel
  JointSliceNetwork JointSliceDouble
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {A B S : Region Space} {a : Label}

theorem make (h : Detects p A B d) (g : Good p a) :
    ∃ F : Seed (Fin 3) Space (d+6), F.f = view a.1.center ∧ F.outer ⊆ B ∧
      ∀ w ∈ A, w.2 ∈ a.2.region a.1 → F.accepts w := by
  obtain ⟨c,u⟩ := a
  obtain ⟨W,H,dh,op,cp,sub,edge,pos⟩ := enclosure u c
  obtain ⟨R,S,deg,test⟩ := h.test c g.1
  let K := W ∩ {z | 0 ≤ eval z R} ∩ {z | 0 ≤ eval z S}
  let P := R*S*H
  have compact : IsCompact K := (cp.inter_right
    (isClosed_le continuous_const R.continuous_eval)).inter_right
      (isClosed_le continuous_const S.continuous_eval)
  have dp : P.totalDegree ≤ d+6 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans deg) dh)
  have strict (z) (hz : z ∈ K) (pass : 0 < eval z P) :
      z ∈ prism u c ∧ 0 < eval z R ∧ 0 < eval z S := by
    simp only [P,map_mul] at pass
    have ne := left_ne_zero_of_mul pass.ne'
    exact ⟨edge z hz.1.1 (right_ne_zero_of_mul pass.ne'),
      lt_of_le_of_ne hz.1.2 (left_ne_zero_of_mul ne).symm,
      lt_of_le_of_ne hz.2 (right_ne_zero_of_mul ne).symm⟩
  have wall (z) (hz : z ∈ K) (pass : 0 < eval z P) : z ∈ interior K := by
    obtain ⟨inU,r,s⟩ := strict z hz pass
    refine interior_maximal ?_ ((op.inter (isOpen_lt continuous_const R.continuous_eval)).inter
      (isOpen_lt continuous_const S.continuous_eval)) ⟨⟨inU,r⟩,s⟩
    exact fun y hy => ⟨⟨sub hy.1.1,(show 0 < eval y R from hy.1.2).le⟩,
      (show 0 < eval y S from hy.2).le⟩
  let F : Seed (Fin 3) Space (d+6) :=
    ⟨K,compact,P,dp,wall,view c.center,JointSliceQuadratic.continuous _,
      JointSliceQuadratic.onto _,JointSliceQuadratic.proper _⟩
  have compare (z) (hz : z ∈ prism u c) := test z hz.1 (g.2 _ hz.2).1 (g.2 _ hz.2).2
  refine ⟨F,rfl,?_,?_⟩
  · rintro _ ⟨z,⟨hz,pass⟩,rfl⟩
    obtain ⟨here,both⟩ := strict z hz pass
    exact (compare z here).2 both
  rintro _ hw hx z rfl
  have here : z ∈ prism u c := ⟨(h.domain _ hw).1,hx⟩
  obtain ⟨r,s⟩ := (compare z here).1 hw
  refine ⟨⟨⟨sub here,r.le⟩,s.le⟩,?_⟩
  change 0 < eval z (R*S*H)
  rw [map_mul,map_mul]
  exact mul_pos (mul_pos r s) (pos _ here)

theorem family :
    ∃ M : ℕ, ∀ {n d : ℕ} [NeZero n] {p : Fin n → Space} {A B S : Region Space},
      Detects p A B d → IsCompact S → S ⊆ A →
      ∃ (F : Finset Label) (P : F → Panel (Fin 3) Space (2*(d+6)+2)), F.card ≤ M*n ∧
        (∀ i j, Compatible (P i) (P j)) ∧ S ⊆ area P ∧ area P ⊆ B := by
  obtain ⟨M,cover⟩ := charts
  refine ⟨M,?_⟩
  intro n d _ p A B S h cp sub
  have away : ∀ x ∈ Prod.snd '' S, ∀ i, x ≠ p i := by
    rintro _ ⟨w,hw,rfl⟩
    exact (h.domain w (sub hw)).2
  obtain ⟨F,size,g,hit⟩ := cover p _ (cp.image continuous_snd).isBounded away
  choose Z pos out accept using fun a : F => make h (g _ a.property)
  have all : ∀ w ∈ S, ∃ i, (Z i).accepts w := by
    intro w hw
    obtain ⟨a,ha,here⟩ := hit _ (mem_image_of_mem Prod.snd hw)
    exact ⟨⟨a,ha⟩,accept _ w (sub hw) here⟩
  obtain ⟨P,f,enter,stay⟩ := uniform Z cp all
  exact ⟨F,P,size,fun i j => compatible ((f i).trans (pos i)) ((f j).trans (pos j)),
    enter,iUnion_subset fun i => (stay i).trans (out i)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDetection
