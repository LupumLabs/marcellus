import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSurface

/-! # A parity budget for a restricted distance product

The prime associated with the selected profile contributes one to
each corresponding numerator and zero to all others. The common
geometric denominator contributes zero. Any two rational numerator
and denominator squares add only even multiplicities.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusParity

open HeightApolloniusForm HeightApolloniusPolar HeightApolloniusRestriction
open HeightApolloniusSurface HeightApolloniusProfiles
open HeightApolloniusCurve (den den_eval)
open Polynomial Finset Filter Topology
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {A : Form} {x u v : Space}

theorem finite {P R : ℝ[X]} (deg : P.natDegree = 2) (rn : R ≠ 0) :
    FiniteMultiplicity P R := by
  refine FiniteMultiplicity.def.mpr ⟨R.natDegree,fun d => ?_⟩
  have h := natDegree_le_of_dvd d rn
  rw [natDegree_pow,deg] at h
  omega

theorem parity {P D L R : ℝ[X]} {m : ℕ} (pr : Prime P) (deg : P.natDegree = 2)
    (nd : ¬ P ∣ D) (rn : R ≠ 0) (F : ι → ℝ[X]) (fn : ∀ i ∈ s, F i ≠ 0)
    (eq : L^2 * D^m = R^2 * ∏ i ∈ s, F i)
    (hit : ι → Prop) (price : ∀ i ∈ s, emultiplicity P (F i) = if hit i then 1 else 0) :
    Even (s.filter hit).card := by
  have ln : L ≠ 0 := by
    intro z
    have h := mul_ne_zero (pow_ne_zero 2 rn) (prod_ne_zero_iff.mpr fn)
    exact h (by rw [← eq,z,zero_pow (by decide),zero_mul])
  have h := congrArg (emultiplicity P) eq
  rw [emultiplicity_mul pr,emultiplicity_mul pr,emultiplicity_pow pr,
    emultiplicity_pow pr,emultiplicity_pow pr,emultiplicity_eq_zero.mpr nd,
    mul_zero,add_zero,emultiplicity_prod pr,
    sum_congr rfl price,sum_boole,(finite deg ln).emultiplicity_eq_multiplicity,
    (finite deg rn).emultiplicity_eq_multiplicity] at h
  have e : 2 * multiplicity P L = 2 * multiplicity P R + (s.filter hit).card := by
    exact_mod_cast h
  rw [Nat.even_iff]
  omega

theorem tied (hx : x ∈ visible A p s) (hu : Flat A x u) (hv : v ≠ 0)
    (orth : ⟪normal A x,v⟫ = 0) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (eq : profile (visible A p s) x (p j) = profile (visible A p s) x (p i)) :
    den v (u-inv (p j-x)) = den v (u-inv (p i-x)) := by
  have cv := at_pivot x u hv
  have ok : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k ∈ s, axis x u v t ≠ p k := by
    exact (Finset.eventually_all s).mpr fun k h => cv.eventually
      (eventually_ne_nhds (hx.2 k h))
  refine eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds (0:ℝ) ?_)
  filter_upwards [localize hv u,ok] with t ne ht
  let y : visible A p s := ⟨axis x u v t,restrict hx.1 hu orth ne,ht⟩
  have step (k) (hk : k ∈ s) :
      eval t (den v (u-inv (p k-x))) =
        ‖v+t • u‖^2 * (profile (visible A p s) x (p k) y)^2 := by
    have nz := dist_ne_zero.mpr (hx.2 k hk)
    rw [den_eval,profile,div_pow,← mul_div_assoc]
    change _ = ‖v+t • u‖^2 * dist (axis x u v t) (p k)^2 / _
    rw [quadratic (hx.2 k hk) ne]
    field_simp
  exact (step j hj).trans (by rw [eq,← step i hi])

theorem charge (hx : x ∈ visible A p s) (hu : Flat A x u) (hv : v ≠ 0)
    (orth : ⟪normal A x,v⟫ = 0) {i : ι} (hi : i ∈ s)
    (live : u ≠ inv (p i-x)) (even : ⟪u-inv (p i-x),v⟫ = 0)
    (sep : ∀ j ∈ s, profile (visible A p s) x (p j) ≠ profile (visible A p s) x (p i) →
      ‖u-inv (p i-x)‖^2 ≠ ‖u-inv (p j-x)‖^2) (j : ι) (hj : j ∈ s) :
    emultiplicity (den v (u-inv (p i-x))) (factor x u v (p j)) =
      if profile (visible A p s) x (p j) = profile (visible A p s) x (p i) then 1 else 0 := by
  have pr := HeightApolloniusPrime.prime hv (sub_ne_zero.mpr live) even
  have deg := HeightApolloniusPrime.degree (sub_ne_zero.mpr live) even
  have unit : IsUnit (C (dist x (p j)^2) : ℝ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (dist_ne_zero.mpr (hx.2 j hj))))
  rw [HeightApolloniusRestriction.factor,emultiplicity_mul pr,
    emultiplicity_eq_zero.mpr (fun d => pr.not_unit (isUnit_of_dvd_unit d unit)),zero_add]
  split
  next h =>
    rw [tied hx hu hv orth hi hj h]
    exact (finite deg pr.ne_zero).emultiplicity_self
  next h =>
    exact emultiplicity_eq_zero.mpr fun d => sep j hj h
      (HeightApolloniusPrime.leading hv (sub_ne_zero.mpr live) even d)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusParity
