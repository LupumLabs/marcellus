import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnNonvertical

/-!
# Captured comparisons for the two nonvertical launches

Each enclosure refers to one candidate and one observable. Lower
comparisons use one minus mass or two minus price. The interval
computations and the velocity weight search are external.
-/

namespace Navier.HomPolyCapture.Meaning.ShearNonvertical

open Navier.Shear.Nonlinear.Column.LaunchTail BranchPrice Set

set_option autoImplicit false

def row (n cap : ℕ) : StrictRatio := ⟨n, 10^14, cap, 10^14⟩

inductive Candidate where
  | eight | challenger

inductive Quantity where
  | velocityMismatch | scalarMismatch | integratedStrain | velocityL1
  | detectorL1 | scalarL1 | scalarMax | massComplement
  | mass | priceComplement | price | velocityL2
  | detectorL2 | scalarL2 | centeredMax | adjointNorm
  | adjointStrain | adjointL2 | gradient

def endpoint (c : Candidate) : Quantity → StrictRatio
  | .velocityMismatch => match c with
    | .eight => row 8 100
    | .challenger => row 51 100
  | .scalarMismatch => row 15 100
  | .integratedStrain => match c with
    | .eight => row 147792554158875 200000000000000
    | .challenger => row 148081871138724 200000000000000
  | .velocityL1 => match c with
    | .eight => row 283705 350000
    | .challenger => row 347629 350000
  | .detectorL1 => match c with
    | .eight => row 58233 100000
    | .challenger => row 90285 100000
  | .scalarL1 => match c with
    | .eight => row 231802 460000
    | .challenger => row 456965 460000
  | .scalarMax => match c with
    | .eight => row 2079204128127328 2100000000000000
    | .challenger => row 2079009600276576 2100000000000000
  | .massComplement => match c with
    | .eight => row 91264700712917 91265000000000
    | .challenger => row 91266471630323 91267000000000
  | .mass => match c with
    | .eight => row 8735299287084 8736000000000
    | .challenger => row 8733528369678 8734000000000
  | .priceComplement => match c with
    | .eight => row 32307009869771 32307009900000
    | .challenger => row 32297350279662 32297350300000
  | .price => match c with
    | .eight => row 167692990130230 167692990200000
    | .challenger => row 167702649720339 167702649800000
  | .velocityL2 => match c with
    | .eight => row 368845 1000000
    | .challenger => row 687353 1000000
  | .detectorL2 => match c with
    | .eight => row 171103 400000
    | .challenger => row 361362 400000
  | .scalarL2 => match c with
    | .eight => row 2363921 6000000
    | .challenger => row 4995224 6000000
  | .centeredMax => match c with
    | .eight => row 1933204092288398 1934000000000000
    | .challenger => row 1933516547803582 1934000000000000
  | .adjointNorm => match c with
    | .eight => row 80828087709910 81000000000000
    | .challenger => row 80870699535860 81000000000000
  | .adjointStrain => match c with
    | .eight => row 289544569945048 290000000000000
    | .challenger => row 289555872049180 290000000000000
  | .adjointL2 => match c with
    | .eight => row 2669789 3100000
    | .challenger => row 3038136 3100000
  | .gradient => match c with
    | .eight => row 878766275485 880000000000
    | .challenger => row 454526265 460000000

private theorem pass {n cap : ℕ} (fit : (row n cap).Fits) (lt : n < cap) :
    (row n cap).Fits ∧ (row n cap).Accepted := by
  refine ⟨fit, ((row n cap).accepted_iff fit).mpr ?_⟩
  exact Nat.mul_lt_mul_of_pos_right lt (by decide : 0 < 10^14)

theorem accepted (c : Candidate) (q : Quantity) :
    (endpoint c q).Fits ∧ (endpoint c q).Accepted := by
  cases c <;> cases q <;> simp only [endpoint] <;>
    apply pass (by unfold StrictRatio.Fits; exact ⟨rfl,rfl,rfl,rfl⟩) (by decide)

/-- The analytic quantity is enclosed by its own computed endpoint,
before the rounded budget is applied. -/
def Enclosed (c : Candidate) (q : Quantity) (x : ℝ) (cap : ℕ) :=
  ∃ n, endpoint c q = row n cap ∧ x ≤ (n:ℝ)/10^14

theorem Enclosed.bound {c : Candidate} {q : Quantity} {x : ℝ} {cap : ℕ}
    (h : Enclosed c q x cap) : x ≤ (cap:ℝ)/10^14 := by
  obtain ⟨n,entry,hx⟩ := h
  have hrow := accepted c q
  rw [entry] at hrow
  obtain ⟨fit,ok⟩ := hrow
  apply hx.trans
  simpa only [row,Nat.cast_pow,Nat.cast_ofNat] using
    ((row n cap).bound fit ok (by norm_num [row]) rfl).le

theorem budget {c : Candidate} {T M : ℝ} {B G R P Rp U Ru : ℝ → ℝ}
    (time : T ∈ Icc (0:ℝ) 0.64829497291)
    (velocity : Enclosed c .velocityMismatch (Real.sqrt (B 0)) 100)
    (scalar : Enclosed c .scalarMismatch (Real.sqrt (U 0)) 100)
    (detector : P 0 = 0)
    (growth : Enclosed c .integratedStrain (G T) 200000000000000)
    (size : Enclosed c .scalarMax M 2100000000000000)
    (flow : Enclosed c .velocityL1 (R T) 350000)
    (reverse : Enclosed c .detectorL1 (Rp T) 100000)
    (forward : Enclosed c .scalarL1 (Ru T) 460000) : Budget T M B G R P Rp U Ru := by
  refine ⟨time,?_,?_,?_,detector,?_,?_,?_,?_⟩
  · linarith only [growth.bound]
  · linarith only [size.bound]
  · exact (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 0.000000000001)).mp
      (by linarith only [velocity.bound])
  · exact (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 0.000000000001)).mp
      (by linarith only [scalar.bound])
  · linarith only [flow.bound]
  · linarith only [reverse.bound]
  · linarith only [forward.bound]

theorem trial {p q : ℝ}
    (p₀ : Enclosed .eight .priceComplement (2-p) 32307009900000) (p₁ : Enclosed .eight .price p 167692990200000)
    (q₀ : Enclosed .eight .massComplement (1-q) 91265000000000) (q₁ : Enclosed .eight .mass q 8736000000000) :
    p ∈ Icc 1.676929901 1.676929902 ∧ q ∈ Icc 0.08735 0.08736 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [p₀.bound,p₁.bound,q₀.bound,q₁.bound]

theorem refined {p q : ℝ}
    (p₀ : Enclosed .challenger .priceComplement (2-p) 32297350300000) (p₁ : Enclosed .challenger .price p 167702649800000)
    (q₀ : Enclosed .challenger .massComplement (1-q) 91267000000000) (q₁ : Enclosed .challenger .mass q 8734000000000) :
    p ∈ Icc 1.677026497 1.677026498 ∧ q ∈ Icc 0.08733 0.08734 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [p₀.bound,p₁.bound,q₀.bound,q₁.bound]


theorem work {c : Candidate} {B p U adj center strain residual : ℝ}
    (rb : Enclosed c .velocityL2 B 1000000) (rp : Enclosed c .detectorL2 p 400000) (ru : Enclosed c .scalarL2 U 6000000)
    (value : Enclosed c .centeredMax center 1934000000000000) (norm : Enclosed c .adjointNorm adj 81000000000000)
    (stress : Enclosed c .adjointStrain strain 290000000000000) (error : Enclosed c .adjointL2 residual 3100000) :
    B ≤ 0.00000001 ∧ p ≤ 0.000000004 ∧ U ≤ 0.00000006 ∧ center ≤ 19.34 ∧
    adj ≤ 0.81 ∧ strain ≤ 2.90 ∧ residual ≤ 0.000000031 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [rb.bound]
  · linarith only [rp.bound]
  · linarith only [ru.bound]
  · linarith only [value.bound]
  · linarith only [norm.bound]
  · linarith only [stress.bound]
  · linarith only [error.bound]

theorem slopes {a b : ℝ} (x : Enclosed .eight .gradient a 880000000000) (y : Enclosed .challenger .gradient b 460000000) :
    a ≤ 0.0088 ∧ b ≤ 0.0000046 := by
  exact ⟨by linarith only [x.bound],by linarith only [y.bound]⟩

end Navier.HomPolyCapture.Meaning.ShearNonvertical

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.Enclosed.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.Enclosed.bound

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.budget

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.trial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.trial

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.refined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.refined

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.work

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNonvertical.slopes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNonvertical.slopes
