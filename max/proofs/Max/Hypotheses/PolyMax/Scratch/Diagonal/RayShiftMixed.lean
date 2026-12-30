import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedEntry
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate

/-! # Angular price of mixed conditioning on the original sample

Let A be the sum of the residual unsigned slope and the first-order
transport cost at the start. A bearing costs k bits when, for some
0 < β ≤ 1, the least singular value is at least βA and the inverse
image of the bearing under the derivative has norm at most 2^k β/A.

The area bound charges the union over all signed plans, independently
at every point, with no menu size or measurability requirement. It
counts the area again for every different starting equilibrium.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixed

open Electrostatics RaySurface RayAngle RayTrace RaySignedPlan RayShiftMixedCost
open RayShiftMixedRate RayShiftMixedTravel JointWeak JointWeakFloor JointWeakEntry
open Set MeasureTheory Resolution.BranchCuspImplicit
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n k b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane} {τ C : ℝ} {S : Finset Space}

def directions (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : ℕ) :=
  {a ∈ RayBudget.square | ∃ (l : ℕ) (u : Fin n → ℝ) (T : Plan n l),
    add u T = q ∧ Fits p q x (cost p u T x) k a}

theorem dyadic {l L m : ℕ} {u : Fin n → ℝ} {T : Plan n l} {w : Space}
    (sq : a ∈ RayBudget.square) (eq : add u T = q)
    (low : ∀ v, cost p u T x * ‖v‖ ≤ 2^L * ‖J p q x v‖)
    (image : J p q x w = dir a) (small : cost p u T x * ‖w‖ ≤ 2^m) :
    a ∈ directions p q x (L+m) := by
  refine ⟨sq,l,u,T,eq,⟨1/2^L,by positivity,div_le_self zero_le_one
    (one_le_pow₀ (by norm_num)),?_,w,image,?_⟩⟩
  · intro v
    rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity)]
    exact low v
  rw [pow_add]
  exact small.trans_eq (by field_simp)

variable [NeZero n]

theorem entry (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (floor : Floor p q τ) (root : Nondegenerate p q x) :
    directions p q x k ⊆ exposed p q τ d x := by
  rintro a ⟨sq,l,u,T,eq,fit⟩
  obtain ⟨y,hit,loss,_⟩ := RayShiftMixedEntry.failed bounds fee hd floor root eq sq fit
  obtain ⟨v,z,_,_,path,bad,_⟩ := JointWeakFirst.first (initial floor root.1 d) hit loss
  have tp := pos (positive bounds root eq) root.1.1 d
  exact ⟨sq,signal p x (cost p u T x) d • dir a,by rw [head]; exact tp,
    angle_eq tp a,v,z,path,bad⟩

theorem sum (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (floor : Floor p q τ) (hn : 2 ≤ n) (reg : ∀ x ∈ S, Nondegenerate p q x) :
    ∑ x ∈ S, volume (directions p q x k) ≤ (JointWeakArea.budget n d : ℝ≥0∞) :=
  (Finset.sum_le_sum fun x hx => measure_mono
    (entry bounds fee hd floor (reg x hx))).trans (JointWeakArea.all hn floor d reg)

omit [NeZero n] in
theorem polynomial (hn : 0 < n) (k b : ℕ) :
    JointWeakArea.budget n (k+b+31) ≤ 2^219 * (b+32)^6 * n^49 * (k+1)^6 := by
  have le : k+b+31+1 ≤ (b+32)*(k+1) := by nlinarith
  unfold JointWeakArea.budget JointWeakPrice.budget
  calc
    _ ≤ 2048*n^4 * (2^208*n^45*((b+32)*(k+1))^6) := by
      have := JointWeakRate.labels hn
      gcongr
    _ = _ := by ring

theorem universal : ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {τ : ℝ} {S : Finset Space}, Floor p q τ → 2 ≤ n → (∀ x ∈ S, Nondegenerate p q x) →
    ∀ k : ℕ, ∑ x ∈ S, volume (directions p q x k) ≤ (K : ℝ≥0∞) * n^49 * (k+1)^6 := by
  obtain ⟨C,bounds⟩ := RayShiftMixedRate.universal
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨2^219 * (b+32)^6,?_⟩
  intro n _ p q τ S floor hn reg k
  exact (sum bounds hb.le le_rfl floor hn reg).trans (by
    exact_mod_cast polynomial (NeZero.pos n) k b)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixed
