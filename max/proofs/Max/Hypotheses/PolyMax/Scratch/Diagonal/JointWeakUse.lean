import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPath

/-! # A single rational menu on the path and at every finite limit

The family of models is fixed before the ray, height, point and
transport plan. A selected model satisfies the full derivative
and denominator contract. Its pivot forces the signed transport
estimate, including a positive fraction of the unsigned slope.
At a limit only the existence of one such cone is asserted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse

open Electrostatics RayTrace RayAngle JointWeak JointWeakFloor JointWeakLimit JointWeakPath
open JointWeakEntry RayRationalFrame RayShiftPivot RayShiftModel RaySurface JointProbe
open Resolution.SplitScale RaySignedPlan Conditioned
open Set
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Menu (n : ℕ) := Key n → JointApprox.Model (Slot n)

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {u : unitInterval} {a : Plane} {τ : ℝ} {M : Menu n} {k : Key n}

structure Valid (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (M : Menu n) : Prop where
  degree : ∀ k, JointApprox.Low (M k) (RayShiftModel.degree n (d+3))
  models : ∀ k y, Ready p q k y →
    ∃ E, JointApprox.Fits (M k) (1/2^(d+3)) p q y E ∧ ratio (M k).G y = pivot p q k y

theorem menu (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    ∃ M, Valid p q d M := by
  obtain ⟨M,low,fit⟩ := RayShift.menu p q (d+3)
  exact ⟨M,low,fit⟩

def Pays (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (y : Space) :=
  ∀ l, ∀ w : Fin n → ℝ, ∀ T : Plan n l, add w T = q →
    τ / 250 * (gap p y * slope p q y) + ((2:ℝ)^d - 1) * field p q y 0 ≤
      gap p y * (225 * slope p w y + 907875 * RayMomentField.edges p T y 3)

structure Checked (p : Fin n → Space) (q : Fin n → ℝ) [NeZero n] (τ : ℝ) (d : ℕ)
    (M : Menu n) (k : Key n) (y : Space) : Prop where
  usable : Usable p q τ d k y
  fits : ∃ E, JointApprox.Fits (M k) (1/2^(d+3)) p q y E ∧ ratio (M k).G y = pivot p q k y
  pays : Pays p q τ d y

theorem check (models : Valid p q d M) (tp : 0 < τ) (ok : Usable p q τ d k y)
    (cap : ∀ j, |field p q y j| ≤ field p q y 0) : Checked p q τ d M k y := by
  refine ⟨ok,models.models k y ok.1,?_⟩
  intro l w T eq
  have high := ok.2
  unfold threshold at high
  have lo := mul_le_mul_of_nonneg_left (JointWeakFloor.lower q ok.1.cone) tp.le
  linarith only [lo,high,RayShiftSigned.upper ok.1 cap eq]

def Protected (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ)
    (M : Menu n) (a : Plane) (x : Space) :=
  ∀ c : Space, 0 < c 0 → angle c = a → ∀ u y,
    ((u,y) ∈ route p q x c → ∀ f, Fits p f y → ∃ k, k.1 = f ∧
      threshold p q τ d f y < pivot p q k y ∧ Checked p q τ d M k y) ∧
    ((u,y) ∈ closure (route p q x c) → ∃ k, Checked p q τ d M k y)

theorem protect (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (tp : 0 < τ)
    (models : Valid p q d M) (sq : a ∈ RayBudget.square) (out : a ∉ exposed p q τ d x) :
    Protected p q τ d M a x := by
  intro c cp dir u y
  constructor
  · intro reg f fit
    obtain ⟨k,hk,rfl,lo⟩ := strict ⟨0,hq 0⟩ tp sq out cp dir reg fit
    exact ⟨k,rfl,lo,check models tp ⟨hk,lo.le⟩
      (cap cp (dir ▸ sq) (FlowLift.signed reg))⟩
  intro lim
  obtain ⟨_,bound,k,ok⟩ := endpt hp hq tp sq out cp dir lim
  exact ⟨k,check models tp ok bound⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse
