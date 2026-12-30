import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAverage

/-! # It suffices to pay only repeated four-donor incidences

The two star tests bound H and twice the total number of pairs.
They differ by at most three times the original population and
a fixed degree-56 fee. A minimizing donor on the same observation
then satisfies K231. The second proof keeps the real coefficient
through the recurrence to avoid integer rounding in the degree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuseTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar
open JointMixedReuse JointMixedAverage JointPolynomialPrice

set_option autoImplicit false
noncomputable section

variable {n R A B d : ℕ}

def Test (n R A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
      JointMixedReuse.count p q j (kept s τ 8 a) R ≤ A*maxCount n + B*n^d

def Target (R A B d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n R A B d

def Star (A B d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
      Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
        2*JointMixedMatch.total s τ j 8 a ≤ A*maxCount n + B*n^d

theorem lower (h : Star A B d) (R : ℕ) : Target R A B d := by
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  rw [JointMixedNetworkPrice.population r b] at pay
  exact ⟨p,q,z,s,τ,j,a,r,f,g,b,o,(JointMixedReuse.lower r b _ R).trans pay⟩

theorem upper (h : Target R A B d) : ∃ C, Star (A+3) C (max d 56) := by
  obtain ⟨K,price⟩ := JointMixedOutside.comparison R
  refine ⟨B+K,?_⟩
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  have lo := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (NeZero.pos n) (le_max_left d 56))
  have hi := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (NeZero.pos n) (le_max_right d 56))
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,(price r b s τ a).2.trans ?_⟩
  rw [add_mul,add_mul]
  omega

theorem donor (h : Star A B d) : JointMixedOne.Target 8 (A/2+1) B d := by
  filter_upwards [h,eventually_ge_atTop (2*(A/2+1))] with n test large
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  obtain ⟨i,hi,le⟩ := JointMixedAverage.choose (by omega) s pay
  exact ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,JointMixedAverage.round (by omega) large le⟩

theorem reduce (h : Target R A B d) :
    ∃ C, JointMixedOne.Target 8 ((A+3)/2+1) C (max d 56) := by
  obtain ⟨_,sum⟩ := upper h
  exact ⟨_,donor sum⟩

theorem star_degree (h : Star A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (A+100))) := by
  obtain ⟨K,price⟩ := JointPolynomialCrowd.bounds
  apply JointMixedDegree.isolated (C := 2000*B+20000*K+1000)
  filter_upwards [h,eventually_ge_atTop 200000000,eventually_ge_atTop (1000*A+1)]
    with n test hn large
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  obtain ⟨i,hi,le⟩ := JointMixedAverage.choose (by omega) s pay
  have dir : JointWeakDeleteTips.Directed q i j := ⟨(Finset.mem_erase.mp hi).1,b i⟩
  exact JointMixedRate.advance hn s r f g dir o (price (by omega) ⟨0,r.prepared.active 0⟩ s)
    (scaled (by omega) large (JointPolynomialPrice.range n).1 le)

theorem degree (h : Target R A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (A+103))) := by
  obtain ⟨_,star⟩ := upper h
  simpa only [max_eq_left (le_max_right d 56),add_assoc] using star_degree star

theorem polynomial (h : Target R A B d) : PolynomialMaxwell := by
  obtain ⟨C,le⟩ := degree h
  exact ⟨C,max (max d 56) (A+103),le⟩

theorem forced (no : ¬PolynomialMaxwell) (R A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → Cheap s τ a →
        A*maxCount n + B*n^d < JointMixedReuse.count p q j (kept s τ 8 a) R := by
  have fail : ¬Target R A B d := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuseTarget
