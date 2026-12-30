import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary.Repeated

/-! # Differentiating the full jet at two movable poles -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap Five

abbrev Input (n : ℕ) := Sites n × ℝ × Space
abbrev Jet := Space × (Fin 3 → Space)

variable {n : ℕ} {path : ℝ → Sites n} {q : Fin n → ℝ} {a : Sites n}
  {t : ℝ} {x : Space}

def jet (path : ℝ → Sites n) (q : Fin n → ℝ) (u : Input n) : Jet :=
  let p := u.1 + path u.2.1
  let x := u.2.2
  (field p q x,fun i => jacobian p q x (unit i))

theorem jet_smooth (sm : ContDiff ℝ 1 path) (q : Fin n → ℝ) (u : Input n)
    (away : ∀ i, u.2.2 ≠ (u.1 + path u.2.1) i) : ContDiffAt ℝ 1 (jet path q) u := by
  have hs : ContDiffAt ℝ 1 (fun d : Input n => (d.1+path d.2.1,q)) u :=
    (contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst)).prodMk contDiffAt_const
  exact (smooth_field hs contDiffAt_snd.snd away).prodMk (contDiffAt_pi.mpr fun i =>
    (smooth_test hs contDiffAt_snd.snd (contDiffAt_const (c := unit i)) away).snd.snd)

def site (i : Fin n) : Space →ₗ[ℝ] Input n :=
  (-(LinearMap.single ℝ (fun _ : Fin n => Space) i)).prod 0

def Probe (p : Sites n) (q : Fin n → ℝ) (x : Space) (L : Input n →L[ℝ] Jet) : Prop :=
  ∀ i w, (L (site i w)).1 = q i • tidal w (x-p i) ∧
    ∀ k, (L (site i w)).2 k = q i • quad (unit k) w (x-p i)

theorem jet_probe (sm : ContDiff ℝ 1 path) (q : Fin n → ℝ)
    (away : ∀ i, x ≠ (a+path t) i) :
    Probe (a+path t) q x (fderiv ℝ (jet path q) (a,t,x)) := by
  intro i w
  let h := -(Pi.single i w : Sites n)
  have d : HasFDerivAt (jet path q) (fderiv ℝ (jet path q) (a,t,x)) (a+(0:ℝ) • h,t,x) := by
    simpa using ((jet_smooth sm q (a,t,x) away).differentiableAt one_ne_zero).hasFDerivAt
  have slope := d.comp_hasDerivAt (0:ℝ)
    (HasDerivAt.prodMk (fixed_line a h) (hasDerivAt_const 0 (t,x)))
  have eq (k : Fin 3) :
      ((fderiv ℝ (jet path q) (a,t,x) (site i w)).1,
        (fderiv ℝ (jet path q) (a,t,x) (site i w)).2 k) =
        q i • signal (x-(a+path t) i) (unit k) w := by
    let A : Jet →L[ℝ] Signal := (fst ℝ Space (Fin 3 → Space)).prod
      ((proj k).comp (snd ℝ Space (Fin 3 → Space)))
    have dl := A.hasFDerivAt.comp_hasDerivAt (0:ℝ) slope
    refine dl.unique ((physical_slope (away i) q (unit k) w).congr_of_eventuallyEq ?_)
    refine Eventually.of_forall fun r => ?_
    change physical (a+r • h+path t) q x (unit k) = physical (a+path t+r • h) q x (unit k)
    rw [add_right_comm]
  exact ⟨congrArg Prod.fst (eq 0),fun k => congrArg Prod.snd (eq k)⟩

variable {p : Sites n} {L : Input n →L[ℝ] Jet}

theorem Probe.separate (test : Probe p q x L) (away : ∀ i, x ≠ p i) (active : ∀ i, q i ≠ 0)
    {i j : Fin n} (ne : p i ≠ p j) {h k : Space} (same : L (site i h) = L (site j k)) :
    h = 0 ∧ k = 0 := by
  have hx (l) := sub_ne_zero.mpr (away l)
  have eq : tidal (q i • h) (x-p i) = tidal (q j • k) (x-p j) := by
    rw [Five.scale,Five.scale,← (test i h).1,← (test j k).1,same]
  have same' : fderiv ℝ (tidal (q i • h)) (x-p i) = fderiv ℝ (tidal (q j • k)) (x-p j) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro u
    change quad (q i • h) (unit u) (x-p i) = quad (q j • k) (unit u) (x-p j)
    rw [quad_swap (hx i),quad_swap (hx j),quad,quad,column,column,map_smul,map_smul]
    exact ((test i h).2 u).symm.trans (by rw [same]; exact (test j k).2 u)
  have zero : q i • h = 0 := by_contra fun hz =>
    pair_distinct (hx i) (hx j) (fun e => ne (sub_right_inj.mp e)) hz eq same'
  have other : q j • k = 0 := tidal_injective (hx j) (eq.symm.trans
    (by rw [zero]; simp [tidal,action,dipole]))
  exact ⟨(smul_eq_zero.mp zero).resolve_left (active i),
    (smul_eq_zero.mp other).resolve_left (active j)⟩

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary
