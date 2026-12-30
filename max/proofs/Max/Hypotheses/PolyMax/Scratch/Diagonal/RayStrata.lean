import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection
import Mathlib.Analysis.Analytic.Order

/-! # Smooth hypersurfaces covering the critical set

Use logarithmic radius along the line from one fixed pole. The determinant
cannot vanish identically there by the finite site-line theorem, even if
the line contains other poles. At any critical point some radial derivative
of the determinant therefore vanishes with nonzero spatial differential.
The countable family below works for every net charge and dipole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayStrata

open Electrostatics Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a : Space}

def det (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (fderiv ℝ (field p q) x).det

theorem analytic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    AnalyticAt ℝ (det p q) x := by
  let A := fderiv ℝ (field p q)
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M (y) := LinearMap.toMatrix B B (A y).toLinearMap
  have entry (i j : Fin 3) : AnalyticAt ℝ (fun y => M y i j) x := by
    let L := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j (1:ℝ)))
    have eq : (fun y => M y i j) = L ∘ A := by
      funext y
      simp [M,L,B,LinearMap.toMatrix_apply]
    rw [eq]
    exact (L.analyticAt _).comp (analyticAt_field off q).fderiv
  have eq : det p q = fun y => (M y).det := by
    funext y
    simp only [M,LinearMap.det_toMatrix]
    rfl
  rw [eq]
  simp only [Matrix.det_fin_three]
  fun_prop

def radial (a : Space) (f : Space → ℝ) : ℕ → Space → ℝ
  | 0 => f
  | k+1 => fun y => fderiv ℝ (radial a f k) y (y-a)

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a : Space) (k m : ℕ) :
    ContDiffAt ℝ m (radial a (det p q) k) x := by
  induction k generalizing m with
  | zero => exact (analytic off q).contDiffAt
  | succ k ih =>
    rw [radial]
    exact ((ih (m+1)).fderiv_right (by simp)).clm_apply (contDiffAt_id.sub contDiffAt_const)

def curve (a x : Space) (s : ℝ) := a + Real.exp s • (x-a)

theorem base (a x : Space) : curve a x 0 = x := by simp [curve]

theorem along (a x : Space) (s : ℝ) :
    HasDerivAt (curve a x) (curve a x s - a) s := by
  rw [curve,add_sub_cancel_left]
  exact (((Real.hasDerivAt_exp s).smul_const (x-a)).const_add a)

theorem series (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a : Space) (k : ℕ) :
    iteratedDeriv k (det p q ∘ curve a x) =ᶠ[𝓝 0] radial a (det p q) k ∘ curve a x := by
  induction k with
  | zero => simp [radial]
  | succ k ih =>
    have away : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, curve a x s ≠ p i := by
      refine eventually_all.mpr fun i => ?_
      exact (along a x 0).continuousAt.eventually_ne (by rw [base]; exact off i)
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv,away] with s eq good
    rw [eq]
    exact (((smooth good q a k 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      s (along a x s)).deriv

theorem order (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (off : ∀ j, x ≠ p j) :
    analyticOrderAt (det p q ∘ curve (p i) x) 0 ≠ ⊤ := by
  let Z := {s : ℝ | Discriminant.critical p q (p i + s • (x-p i))}
  have fin : Z.Finite := (Discriminant.site_line hp hq i (x-p i)).1
  have clear := (fin.sdiff (t := {(1:ℝ)})).isClosed.isOpen_compl.eventually_mem
    (show (1:ℝ) ∈ (Z \ {1})ᶜ by simp)
  have avoid : ∀ᶠ s in 𝓝 (0:ℝ), Real.exp s ∉ Z \ {1} :=
    Real.continuous_exp.continuousAt.eventually (by rw [Real.exp_zero]; exact clear)
  have away := eventually_all.mpr fun j => (along (p i) x 0).continuousAt.eventually_ne
    (show curve (p i) x 0 ≠ p j by rw [base]; exact off j)
  intro top
  have near := ((analyticOrderAt_eq_top.mp top).and (avoid.and away)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s,⟨zero,clear,free⟩,pos⟩ := (near.and self_mem_nhdsWithin).exists
  exact clear ⟨⟨free,zero⟩,(Real.one_lt_exp_iff.mpr pos).ne'⟩

theorem cover (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (crit : Discriminant.critical p q x) :
    ∃ k, radial (p i) (det p q) k x = 0 ∧
      fderiv ℝ (radial (p i) (det p q) k) x (x-p i) ≠ 0 := by
  let f := det p q ∘ curve (p i) x
  have analyticCurve : AnalyticAt ℝ (curve (p i) x) 0 :=
    analyticAt_const.add (analyticAt_rexp.smul analyticAt_const)
  have an : AnalyticAt ℝ f 0 :=
    (analytic (p := p) (x := curve (p i) x 0) (by rw [base]; exact crit.1) q).comp analyticCurve
  have finite := order hp hq i crit.1
  have first := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an).mp
    (Nat.cast_analyticOrderNatAt finite).symm
  have eq (k : ℕ) : iteratedDeriv k f 0 = radial (p i) (det p q) k x := by
    simpa only [Function.comp_apply,base] using (series crit.1 q (p i) k).self_of_nhds
  generalize analyticOrderNatAt f 0 = m at first
  cases m with
  | zero => exact (first.2 ((eq 0).trans crit.2)).elim
  | succ k =>
    exact ⟨k,(eq k).symm.trans (first.1 k (Nat.lt_succ_self _)),
      fun bad => first.2 ((eq (k+1)).trans bad)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayStrata
