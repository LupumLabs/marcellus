import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRelief
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrip
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBearings
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHeavy
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedClass
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuseTarget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceCost
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshotTarget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTransit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMidpoint
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScreen
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoTrace
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalArray

/-! # Polynomial Maxwell — K362 retired

**Stop here. Do not resume the K231–K362 transfer-bill sequence.**
This supersedes earlier restart instructions in the campaign ledger.
See `proofs/POLYMAX_K362_REVIEW.md` for the post-mortem.

* **K275–K276.** At the K225 fee, the windows cover at most 9n/8
  distinct regular roots. Even with a fixed quadratic allowance,
  they cannot cover a fixed fraction of the maximum.
* **K280–K281.** The static minority μ approaches M(n)/2 along
  any sequence on which M(n) dominates every polynomial. A fixed
  fractional saving up to polynomial error would already prove
  Polynomial Maxwell.
* **Distant tetrahedra (§3 of the post-mortem).** Four distant
  charges can preserve an arbitrary finite regular selection while
  hiding every merge direction. A second tetrahedron can also
  produce small signed slope or NearNeutral. These examples allow
  Ready but do not establish Full or a surviving physical return.

The unconditional bound remains O(2^n n^(5/2)). The declarations below
record earlier conditional results. The population estimate and the
public conjecture remain open. Further work awaits a separate decision.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHandoff

open Challenge

set_option autoImplicit false
noncomputable section

/-- The current population estimate suffices without using the batch alternative. -/
theorem population (h : JointBatchMidpoint.CampaignMidpoint) : PolynomialMaxwell :=
  Challenge.polynomial_iff.mp (JointBatchMidpoint.iff_public.mp h)

/-- The physical inequality, with weight cutoff 7/8. -/
def OneDonor : Prop := ∃ A B d, JointMixedOne.Target 8 A B d

theorem connected (h : OneDonor) : PolynomialMaxwell := by
  obtain ⟨_,_,_,test⟩ := h
  exact JointMixedOne.polynomial test

theorem pair_degree {A B d : ℕ} (h : JointMixedOne.Target 8 A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (4*(A+576)+2))) := by
  obtain ⟨_,inc⟩ := JointMixedOne.recurrence h
  rw [show 4*(A+576) = 2*(2*(A+64*(8+1))) by ring]
  exact JointWeakDeleteGrowth.isolated inc

theorem sharp_pair_degree {A B d : ℕ} (h : JointMixedOne.Target 8 A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (2*A+100))) :=
  JointMixedDegree.one h

/-- The equivalent K231 test after removing the priced classes. -/
def Residual : Prop := ∃ A B d, JointMixedScaleTarget.Target 18 A B d

theorem residual_iff : Residual ↔ OneDonor := by
  constructor
  · rintro ⟨A,_,_,h⟩
    obtain ⟨C,test⟩ := JointMixedScaleTarget.reduce h
    exact ⟨A,C,_,test⟩
  rintro ⟨A,B,d,h⟩
  exact ⟨A,B,d,JointMixedScaleTarget.weaken h 18⟩

/-- The sum of distinct repeated endpoint incidences over the common star. -/
def Reuse : Prop := ∃ R A B d, JointMixedReuseTarget.Target R A B d

theorem reuse (h : Reuse) : OneDonor := by
  obtain ⟨_,_,_,_,test⟩ := h
  obtain ⟨_,one⟩ := JointMixedReuseTarget.reduce test
  exact ⟨_,_,_,one⟩

theorem reuse_degree {R A B d : ℕ} (h : JointMixedReuseTarget.Target R A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (A+103))) :=
  JointMixedReuseTarget.degree h

/-- A sufficient test with only spatial observations and initial sign counts. -/
def Snapshot : Prop := ∃ A B d, JointMixedSnapshotTarget.Target A B d

theorem snapshot (h : Snapshot) : OneDonor := by
  obtain ⟨_,_,_,test⟩ := h
  obtain ⟨_,one⟩ := JointMixedSnapshotTarget.reduce test
  exact ⟨_,_,_,one⟩

/-- Earlier sufficient estimate on all original weighted stops. -/
def Outstanding : Prop := ∃ A B a, JointMixedTarget.Target A B a

/-- Earlier sufficient estimate with opposite signs and fresh-root credits. -/
def WithCredit : Prop := ∃ r A B a, 1 ≤ r ∧ JointMixedRelief.Target r A B a

theorem degree {A B a : ℕ} (h : JointMixedTarget.Target A B a) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max a 56) (2*(A+65)+2))) := by
  obtain ⟨_,inc⟩ := JointMixedIncrementRoot.recurrence h
  exact JointWeakDeleteGrowth.isolated inc

theorem polynomial (h : WithCredit) : PolynomialMaxwell := by
  obtain ⟨_,_,_,_,hr,test⟩ := h
  exact JointMixedRelief.polynomial hr test

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHandoff
