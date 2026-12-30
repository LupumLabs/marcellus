import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleLargest

/-! # One donor and one largest family of cycles

Keep all K231 choices through the cheap bearing. Use H n^7 bits
for the spatial joins on each end. Every largest packing omits at
most order n^50 edges. Count only the mixed components whose two
starts were retained. The option to credit final pairs uses the
very same packing on the very same physical transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleTarget

open Electrostatics Challenge Level SignSpread RaySurface JointWeakDeleteGeneric
open JointWeakDeleteTips JointMixedKept JointMixedStar JointWeakFloor JointPolynomialPrice
open JointCycleEnds JointCyclePairing JointCycleCover JointCycleAccount JointCycleLargest Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m H A B a : ℕ} {useCredit : Bool}

def price {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
    {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} (M : Matching r d)
    (T : Finset Space) (G : Finset (Plus p q i j)) (useCredit : Bool) :=
  if useCredit then excess M T G else (returned r d T G).card

def Test (useCredit : Bool) (m H A B a : ℕ) [NeZero m] : Prop :=
  ∃ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (z : Fin (maxCount (m+1)) → Space)
    (s : Sample p q 0 z) (b : ℝ) (j : Fin (m+1)) (u : Plane) (r : Ready p q),
    DeleteStart.Full p q ∧ Floor p q b ∧ Hub q j ∧ Cheap s b u ∧
      ∃ i ∈ senders j, ∃ (d : Directed q i j) (M : Matching r d) (G : Finset (Plus p q i j)),
        Largest M (H*(m+1)^7) G ∧
          (m+1) * price M (kept s b 8 u) G useCredit ≤ A*maxCount (m+1)+B*(m+1)^a

def Target (useCredit : Bool) (H A B a : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Test useCredit m H A B a

theorem restrict (H : ℕ) (h : JointMixedOne.Target 8 A B a) :
    Target false H A B a := by
  obtain ⟨N,ok⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with m hm
  intro _
  obtain ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,low⟩ := ok (m+1) (by omega)
  have d : Directed q i j := ⟨(Finset.mem_erase.mp mem).1,big i⟩
  obtain ⟨M⟩ := exists_matching r d
  obtain ⟨G,pack⟩ := exists_largest M (H*(m+1)^7)
  refine ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,d,M,G,pack,?_⟩
  unfold JointMixedMatch.amount at low
  rw [JointMixedMinority.cardinality r d] at low
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left)).trans low

theorem donor (h : Target false H A B a) :
    ∃ C, JointMixedOne.Target 8 A C (max a 51) := by
  obtain ⟨K,fee⟩ := JointCycleLargest.price H 7
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨B+K,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  intro _
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,d,M,G,pack,low⟩ := large m (by omega)
    exact ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,(Nat.mul_le_mul_left _ (fee pack _)).trans
      (combine (Nat.succ_pos m) low le_rfl)⟩

theorem credit (h : Target false H A B a) : Target true H A B a := by
  filter_upwards [h] with m test
  intro _
  obtain ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,d,M,G,pack,low⟩ := test
  exact ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,d,M,G,pack,(Nat.mul_le_mul_left _
    (Nat.sub_le _ _)).trans low⟩

theorem recurrence (h : Target true H A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, 1000*linear n*n*change n ≤
      (1000*linear n*(2*A)+69305*n)*maxCount n + C*linear n*n^(max a 56) := by
  obtain ⟨K,small⟩ := exceptions H 7
  obtain ⟨J,cost⟩ := JointPolynomialCrowd.bounds
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨2000*(B+K)+20000*J+1000,?_⟩
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000] with n hn bigN
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,d,M,G,pack,low⟩ := large m (by omega)
    have high := combine (Nat.succ_pos m) low (small pack)
    rw [show max a 56 = max (max a 51) 56 by omega]
    have step := retained f M G s b u
    apply JointMixedRate.charge bigN s r g obs (cost (by omega) ⟨0,r.prepared.active 0⟩ s) step
    apply (Nat.mul_le_mul_left _ high).trans
    rw [add_mul _ (m+1) (maxCount (m+1)),add_right_comm,
      show 1000*linear (m+1)*(2*A)*maxCount (m+1) +
      2000*linear (m+1)*(B+K)*(m+1)^(max a 51) =
      2000*linear (m+1)*(A*maxCount (m+1)+(B+K)*(m+1)^(max a 51)) by
        generalize m+1 = n; ring]
    exact Nat.le_add_right ..

theorem degree (h : Target true H A B a) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max (max a 56) (2*A+100))) := by
  obtain ⟨_,inc⟩ := recurrence h
  exact JointMixedDegree.isolated inc

theorem polynomial (h : Target true H A B a) : PolynomialMaxwell := by
  obtain ⟨C,b⟩ := degree h
  exact ⟨C,_,b⟩

theorem forced (no : ¬ PolynomialMaxwell) (H A B a : ℕ) :
    ∃ᶠ m : ℕ in atTop, ∃ _inst : NeZero m,
      ∀ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (z : Fin (maxCount (m+1)) → Space)
        (s : Sample p q 0 z) (b : ℝ) (j : Fin (m+1)) (u : Plane) (r : Ready p q),
        DeleteStart.Full p q → Floor p q b → Hub q j → Cheap s b u →
        ∀ i ∈ senders j, ∀ (d : Directed q i j) (M : Matching r d) (G : Finset (Plus p q i j)),
          Largest M (H*(m+1)^7) G →
          A*maxCount (m+1)+B*(m+1)^a < (m+1) * excess M (kept s b 8 u) G := by
  have fail : ¬ Target true H A B a := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleTarget
