import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakGap
import Max.Hypotheses.PolyMax.Challenge.Record.Entire

/-! # Integral examples with arbitrary prescribed avoidance of charge relations

A nearby rational perturbation preserves the full count and both
charge inequalities. Separate positive dilations then give lattice
sites and integer strengths. There is no bound on their height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakIntegral

open Electrostatics Challenge Record Set Filter Topology RayShiftWeakBalance RayShiftWeakApply
open RayShiftWeakRows RayShiftWeakThreshold RayRationalFrame Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {δ τ ε : ℝ} {i j : Fin n}

theorem scale (h : RayShiftWeakBalance.Small δ q i j) {b : ℝ} (bp : 0 < b) :
    RayShiftWeakBalance.Small δ (b • q) i j := by
  intro k
  have e : rest (b • q) i j k = b * rest q i j k := by
    simp only [rest,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  rw [e,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_pos bp,mul_left_comm δ]
  exact mul_lt_mul_of_pos_left (h k) bp

theorem perturb (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (total : (∑ i, q i) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (size : {x | Equilibrium p q x}.ncard = m)
    (i : Fin n) (h : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : Fin (m+1) → Space),
      Integral h a r ∧ Exhaustive δ τ a r 0 i.succ v ∧
        RayShiftWeakBalance.Small δ r 0 i.succ ∧ RayShiftWeakBalance.Small δ r i.succ 0 := by
  let e : Space := EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨t,sep,small⟩ := ((exact_connected hp hq (.inl total) reg i he ang low).and
    (RayShiftWeakBalance.eventual ang p q i)).exists
  obtain ⟨s,ok,U,op,con,sub,stable⟩ := sep.exists
  have nz : (∑ k, split q i t k) ≠ 0 := (split_sum q i t).trans_ne total
  have full := eventually_exhaustive ok.sites ok.active nz ok.regular ok.finite
    (ok.count.trans (congrArg (· + 1) size)) ok.pair op con sub stable
  have tiny := mem_of_mem_nhds small
  have a : ∀ᶠ z in 𝓝 (shift p i e s,split q i t),
      RayShiftWeakBalance.Small δ z.2 0 i.succ ∧ RayShiftWeakBalance.Small δ z.2 i.succ 0 :=
    (continuous_snd.tendsto (shift p i e s,split q i t)).eventually
      ((nearby tiny.1).and (nearby tiny.2))
  obtain ⟨z,⟨a,b,ha,hb,int⟩,⟨w,hw⟩,l,r⟩ :=
    ((frequently_integral h (by omega : 0 < n+1) (shift p i e s) (split q i t)).and_eventually
      (full.and a)).exists
  exact ⟨_,_,_,int,hw.smul ha hb,scale l hb,scale r hb⟩

theorem record (hn : 3 ≤ n) (j : Fin n) (h : ℕ) (he : 0 < ε) (low : 0 < τ) :
    ∃ δ > (0:ℝ), ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ)
      (v : Fin (maxCount n + 1) → Space), Integral h a r ∧ Exhaustive δ τ a r 0 j.succ v ∧
      Record.Minimal (n+1) (maxCount n+1) ∧ ¬SignSpread.DeleteStart.Full a r ∧
      ∀ x, Equilibrium a r x →
        Tiny a r x (ε/250 * (gap a x * slope a r x)) ∧ All a r ε x ∧
          ∀ d f, Fits a f x → JointWeak.Dim a r ε d f x := by
  obtain ⟨δ,cut⟩ := choice (n+1) (by positivity : 0 < ε/250)
  obtain ⟨C,_,gp,_,net,size⟩ := maxCount_certified 0 (by omega : 0 < n)
  have eq : {x | Equilibrium (sites C) (charges C) x} = equilibria (charges C) (sites C) :=
    Set.ext fun _ => mem_iff.symm
  have count : {x | Equilibrium (sites C) (charges C) x}.ncard = maxCount n := by
    rw [eq,Set.ncard,size,ENat.toNat_coe]
  obtain ⟨a,r,v,int,full,l,u⟩ := perturb gp.injective gp.active net gp.nondegenerate
    count j h cut.1 low
  refine ⟨δ,cut.1,a,r,v,int,full,Record.minimal (Nat.lt_succ_self _),
    (RayShiftWeakGap.missing hn full.count).2,?_⟩
  intro x hx
  have small := whole cut full l u x hx
  have all := every he small
  exact ⟨small,all,fun d _ h => dim all hx d h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakIntegral
