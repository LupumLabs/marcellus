import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStar

/-! # One large family and its actual packed edges suffice

The cost of packing all full transfers at H n^7 bits is O_H(n^51).
The root excess on a single restricted family suffices. The test
does not quantify over other families passing the same rounds.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStarTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar JointMixedNetwork
open JointMixedNetworkPrice JointMixedReuseTarget JointSliceRounds JointSliceExcess JointCycleStar
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a H K A B d : ℕ}

def Large {n : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (M k R a K : ℕ) (F : Finset (Edge n)) :=
  Chain p q j T M k R (n^a) F ∧ (pool p q j T).card ≤ F.card + K*n^(56+a)

theorem available (M k R H : ℕ) :
    ∃ K C : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {j : Fin (m+1)} (r : Ready p q) (big : Hub q j) (T : Finset Space) (a : ℕ),
      ∃ F, Large p q j T M k R a K F ∧
        ∀ P : Books r big (H*(m+1)^7), (F \ packed P F).card ≤ loss P ∧
          loss P ≤ C*(m+1)^51 ∧ excess T F ≤ excess T (packed P F) + 2*loss P := by
  obtain ⟨K,full⟩ := JointSliceRounds.full M k R
  obtain ⟨C,h⟩ := JointCycleStar.cost H 7
  refine ⟨K,C,?_⟩
  intro m _ p q j r big T a
  obtain ⟨F,chain,pay⟩ := full r big T a
  exact ⟨F,⟨chain,pay⟩,fun P =>
    ⟨charge P chain.sub,h P,JointCycleStar.compare P chain.sub⟩⟩

def Test (m M k R a H K A B d : ℕ) [NeZero m] : Prop :=
  ∃ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (z : Fin (maxCount (m+1)) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin (m+1)) (u : Plane) (r : Ready p q)
    (big : Hub q j), DeleteStart.Full p q ∧ Floor p q τ ∧ Cheap s τ u ∧
      ∃ F, Large p q j (kept s τ 8 u) M k R a K F ∧ ∃ P : Books r big (H*(m+1)^7),
        excess (kept s τ 8 u) (packed P F) ≤ A*maxCount (m+1) + B*(m+1)^d

def Target (M k R a H K A B d : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Test m M k R a H K A B d

theorem weaken (h : JointSliceTarget.Target M k R a A B d) (H : ℕ) :
    ∃ K, Target M k R a H K A B d := by
  obtain ⟨K,full⟩ := JointSliceRounds.full M k R
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,f,g,b,o,le⟩ := large (m+1) (by omega)
  obtain ⟨F,chain,pay⟩ := full r b (kept s τ 8 u) a
  let P := books r b (H*(m+1)^7)
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,F,⟨chain,pay⟩,P,le_trans ?_ (le F chain)⟩
  exact Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right
    (Finset.card_le_card (Finset.image_mono _
      (Finset.filter_subset_filter _ (packed_sub P F)))) _

theorem star (h : Target M k R a H K A B d) :
    ∃ C, Star (A+3) C (max d (56+a)) := by
  obtain ⟨D,cost⟩ := JointCycleStar.cost H 7
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨B+2*D+2*K,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  intro _
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,F,⟨chain,pay⟩,P,low⟩ := large m (by omega)
    have e := JointCycleStar.compare P chain.sub
    have fee : loss P ≤ D*(m+1)^51 := cost P
    have high := JointSliceExcess.small r b chain.sub
    have retained := kept_le s τ u
    have up (k l : ℕ) (le : l ≤ max d (56+a)) :
        k*(m+1)^l ≤ k*(m+1)^(max d (56+a)) :=
      Nat.mul_le_mul_left k (Nat.pow_le_pow_right (Nat.succ_pos m) le)
    refine ⟨p,q,z,s,τ,j,u,r,f,g,b,o,?_⟩
    rw [population r b,add_mul,add_mul,add_mul, mul_assoc 2 D,mul_assoc 2 K]
    have lo := up B d (le_max_left ..)
    have hi := up K (56+a) (le_max_right ..)
    have mid := up D 51 (by omega)
    omega

theorem donor (h : Target M k R a H K A B d) :
    ∃ C, JointMixedOne.Target 8 ((A+3)/2+1) C (max d (56+a)) := by
  obtain ⟨C,pay⟩ := star h
  exact ⟨C,JointMixedReuseTarget.donor pay⟩

theorem degree (h : Target M k R a H K A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d (56+a)) (A+103))) := by
  obtain ⟨C,pay⟩ := star h
  have large : 56 ≤ max d (56+a) := by omega
  simpa only [max_eq_left large,add_assoc] using star_degree pay

theorem polynomial (h : Target M k R a H K A B d) : PolynomialMaxwell := by
  obtain ⟨C,le⟩ := degree h
  exact ⟨C,max (max d (56+a)) (A+103),le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStarTarget
