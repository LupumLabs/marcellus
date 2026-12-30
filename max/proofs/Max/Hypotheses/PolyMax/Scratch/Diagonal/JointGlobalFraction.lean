import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSnapshot

/-! # Almost complete cancellation in crowded initial cells

Any fixed proportional saving on these initial sign counts, even
at a precision chosen after seeing the retained witness, would
already prove a degree bound independent of that proportion.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalFraction

open Electrostatics Challenge Level SignSpread RaySurface JointWeakDeleteGeneric
open JointMixedKept JointMixedSectionPrice JointWeakFloor JointTailCensus JointGlobalSnapshot
open JointMixedConfinement JointMixedRepeat JointMixedStationary Filter Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n l k B d : ℕ}

theorem top [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}
    (h : ∀ x ∈ T, Nondegenerate p q x) (a l : ℕ) :
    2 * charge p q T a l ≤ T.card := by
  let F := crowded p q T a l
  have disj : Set.PairwiseDisjoint (F : Set (Set Space)) (inCell T) := by
    intro U hu V hv ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_filter.mp (show U ∈ F from hu)).1
    obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_filter.mp (show V ∈ F from hv)).1
    exact (connectedComponentIn_eq (mem_filter.mp hx).2).trans
      (connectedComponentIn_eq (mem_filter.mp hy).2).symm
  have sub : F.biUnion (inCell T) ⊆ T := by
    intro x hx
    obtain ⟨_,_,mem⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp mem).1
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion disj,charge,mul_sum]
  refine sum_le_sum fun U _ => ?_
  have parts := Index.card_partition (inCell T U) fun _ hx => h _ (mem_filter.mp hx).1
  unfold Index.minorityCount
  omega

theorem equivalence : PolynomialMaxwell ↔ ∃ A B d, Target A B d := by
  constructor
  · rintro ⟨C,d,h⟩
    have le := (bound_iff_maxCount _).mp ((bound_iff_isolated _).mpr h)
    refine ⟨0,C,d+1,?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    intro _
    obtain ⟨p,q,z,s,b,_,u,r,f,g,_,obs⟩ := JointMixedScaleTarget.witness n hn
    refine ⟨p,q,z,s,b,u,r,f,g,obs,0,by decide,?_⟩
    have sub : kept s b 8 u ⊆ rows s := fun _ hx => (JointMixedKept.member s hx).1
    have up := card_le_card sub
    rw [JointTailCensus.count] at up
    have cap := top (p := p) (q := q) (T := kept s b 8 u)
      (fun x hx => JointTailCensus.regular s x (sub hx)) 18 0
    rw [zero_mul,zero_add,pow_succ',mul_left_comm C]
    exact Nat.mul_le_mul_left _ ((show charge p q (kept s b 8 u) 18 0 ≤ maxCount n
      by omega).trans (le _ (NeZero.pos n)))
  rintro ⟨_,_,_,h⟩
  obtain ⟨C,b⟩ := direct h
  exact ⟨C,_,b⟩

def Saving (n k B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (b : ℝ) (u : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q b ∧ Cheap s b u ∧
      ∃ l ≤ 18, maxCount n + k * (2*charge p q (kept s b 8 u) 18 l) ≤ k*maxCount n+B*n^d

theorem shrink {K M v : ℕ} (big : 280*k ≤ n) (pos : 0 < n)
    (low : n*M ≤ 2*(n*v)+140*M+K*n^62) (hi : M+k*(2*v) ≤ k*M+B*n^d) :
    M ≤ (2*(k*K+B))*n^(max 61 d) := by
  have loss := Nat.mul_le_mul_right M big
  have a := Nat.mul_le_mul_left k low
  have b := Nat.mul_le_mul_left n hi
  have price : n*M ≤ 2*(k*K*n^62+n*(B*n^d)) := by
    nlinarith only [a,b,loss]
  apply le_of_mul_le_mul_left _ pos
  apply price.trans
  rw [show (62:ℕ) = 61+1 by decide,pow_succ',mul_left_comm (k*K),← mul_add,
    mul_assoc 2 (k*K+B),add_mul _ B, mul_left_comm 2 n]
  gcongr <;> omega

theorem degree (h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Saving n k B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max 61 d)) := by
  obtain ⟨K,price⟩ := JointGlobalKept.lower
  apply JointPolynomialGate.extend (c := 2*(k*K+B))
  filter_upwards [h,eventually_ge_atTop 200000000,eventually_ge_atTop (280*k)]
    with n test hn big
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,b,u,r,f,g,obs,l,le,hi⟩ := test
  have lo := price hn r f g s obs l le
  exact shrink big (NeZero.pos n) (lo.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n)
      (show max 56 (3*l+8) ≤ 62 by omega)))
    _)) hi

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalFraction
