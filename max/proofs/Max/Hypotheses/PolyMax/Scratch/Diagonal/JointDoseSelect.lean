import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseAverage
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDegree

/-! # Averaging selects a single credited array

The test uses positions on the anchor components, with no target
peak data. Neither agreement nor a crossing is required everywhere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSelect

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedStar JointMixedNetwork JointMixedKept
open JointCycleEnds JointCycleInventory JointCycleStar JointOrderFamily JointDoseDebit
open JointPolynomialPrice JointCycleLargest
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a J K A B d : ℕ}

def Test {n : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (b : ↥(senders j) → ℕ) (N : ℕ) :=
  ∃ S : Finset ↥(senders j), S.Nonempty ∧ ∃ c : Space → ℕ,
    (∀ x ∈ T, JointDoseAverage.Price p q j T F (2*n^17) S x (c x)) ∧
      n*(∑ x ∈ T, c x) ≤ S.card*N + n*(2*∑ l ∈ S, b l)

def Target (M k R a J K A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointDoseTarget.Choice m M k R a J K fun p q j T F b =>
    Test p q j T F b (A*maxCount (m+1)+B*(m+1)^d)

theorem select (h : Target M k R a J K A B d) :
    JointDoseTarget.Target M k R a J K A B d := by
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,S,ne,c,test,budget⟩ := ok
  obtain ⟨l,_,low⟩ := JointDoseAverage.select r b hf.large.1.sub hf.good
    ne (JointDoseTarget.bonus P) c test budget
  exact ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,l,low⟩

theorem degree (h : Target M k R a J K A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max (max d 56) (A+50))) :=
  JointDoseDegree.degree (select h)

theorem polynomial (h : Target M k R a J K A B d) : PolynomialMaxwell := by
  obtain ⟨C,b⟩ := degree h
  exact ⟨C,_,b⟩

theorem forced (no : ¬PolynomialMaxwell) (M k R a J A B d : ℕ) :
    ∃ K, ∃ᶠ m : ℕ in atTop, ∃ _inst : NeZero m,
      JointDoseTarget.Choice m M k R a J K (fun _ _ _ _ _ _ => True) ∧
      ¬ JointDoseTarget.Choice m M k R a J K (fun p q j T F b =>
        Test p q j T F b (A*maxCount (m+1)+B*(m+1)^d)) := by
  obtain ⟨K,ok⟩ := JointDoseTarget.available M k R J
  have fail : ¬Target M k R a J K A B d := fun h => no (polynomial h)
  unfold Target at fail
  push Not at fail
  refine ⟨K,?_⟩
  apply (fail.and_eventually (eventually_ge_atTop 4)).mono
  rintro m ⟨⟨inst,absent⟩,large⟩
  exact ⟨inst,ok m (by omega) a,absent⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSelect
