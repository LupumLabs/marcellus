import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPrime

/-! # Restricting an ambient rational square to one line

An identity on a surface means a polynomial identity after clearing
a rational denominator which is nonzero somewhere on the surface.
The identity must hold on the whole real surface, including points
where that denominator vanishes. No interpolation on a finite set of
occupied observations is used to infer such an identity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRestriction

open HeightApolloniusForm HeightApolloniusPolar HeightApolloniusPrime
open HeightApolloniusCurve (den den_eval num)
open Polynomial Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Pol := MvPolynomial (Fin 3) ℝ

def read (y : Space) := MvPolynomial.eval (fun j => y j)

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {A : Form} {x u v : Space}

def product (p : ι → Space) (s : Finset ι) (y : Space) := ∏ i ∈ s, dist y (p i)^2

def SquareAt (A : Form) (x : Space) (p : ι → Space) (s : Finset ι) :=
  ∃ P Q : Pol, read x Q ≠ 0 ∧ ∀ y, value A y = 0 →
    (read y P)^2 = (read y Q)^2 * product p s y

def Square (A : Form) (p : ι → Space) (s : Finset ι) :=
  ∃ x, value A x = 0 ∧ SquareAt A x p s

theorem localize (hv : v ≠ 0) (u : Space) : ∀ᶠ t : ℝ in 𝓝 0, v+t • u ≠ 0 :=
  (show Continuous fun t : ℝ => v+t • u by fun_prop).continuousAt.eventually_ne (by simpa)

theorem coordinate (x : Space) (j : Fin 3) (t : ℝ) (ne : v+t • u ≠ 0) :
    (num x v u X j).eval t = (den v u).eval t * axis x u v t j := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)
  simp only [num,eval_mul,eval_add,eval_C,den_eval,HeightApolloniusCurve.axis,
    eval_X,axis,PiLp.add_apply,inv_eq,PiLp.smul_apply,smul_eq_mul]
  field_simp

theorem pull (x u : Space) (hv : v ≠ 0) (P : Pol) :
    ∃ a b : ℝ[X], b.eval 0 ≠ 0 ∧ ∀ t : ℝ, v+t • u ≠ 0 →
      a.eval t = b.eval t * read (axis x u v t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,by simp,fun t _ => by simp [read]⟩
  | add _ _ left right =>
    obtain ⟨a,b,bn,ha⟩ := left
    obtain ⟨c,d,dn,hc⟩ := right
    refine ⟨a*d+c*b,b*d,by rw [eval_mul]; exact mul_ne_zero bn dn,fun t ne => ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_mul,ha t ne,hc t ne,map_add]
    ring
  | mul_X _ j ih =>
    obtain ⟨a,b,bn,ha⟩ := ih
    refine ⟨a*num x v u X j,b*den v u,by
      rw [eval_mul]; exact mul_ne_zero bn (zero_eval u hv),fun t ne => ?_⟩
    rw [eval_mul,eval_mul,coordinate x j t ne,ha t ne,map_mul,read,MvPolynomial.eval_X]
    ring

def factor (x u v z : Space) : ℝ[X] := C (dist x z^2)*den v (u-inv (z-x))

theorem multiply (off : ∀ i ∈ s, x ≠ p i) (t : ℝ) (ne : v+t • u ≠ 0) :
    (∏ i ∈ s, factor x u v (p i)).eval t =
      (den v u).eval t ^ s.card * product p s (axis x u v t) := by
  rw [eval_prod,product,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [factor,eval_mul,eval_C,den_eval,den_eval,quadratic (off i hi) ne]

theorem identity (hx : value A x = 0) (hu : Flat A x u) (hv : v ≠ 0)
    (orth : ⟪normal A x,v⟫ = 0) (off : ∀ i ∈ s, x ≠ p i) (sq : SquareAt A x p s) :
    ∃ L R : ℝ[X], R ≠ 0 ∧ L^2 * den v u ^ s.card =
      R^2 * ∏ i ∈ s, factor x u v (p i) := by
  obtain ⟨P,Q,qn,e⟩ := sq
  obtain ⟨a,b,bn,ha⟩ := pull x u hv P
  obtain ⟨c,d,dn,hc⟩ := pull x u hv Q
  have cn : c.eval 0 ≠ 0 := by
    rw [hc 0 (by simpa),axis,zero_smul,add_zero]
    exact mul_ne_zero dn qn
  refine ⟨a*d,c*b,fun h => mul_ne_zero cn bn (by rw [← eval_mul,h,eval_zero]),?_⟩
  refine eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds (0:ℝ) ?_)
  filter_upwards [localize hv u] with t ne
  change eval t _ = eval t _
  rw [eval_mul,eval_pow,eval_mul,eval_pow,eval_mul,eval_pow,eval_mul,
    multiply off t ne,ha t ne,hc t ne,mul_pow,mul_pow,e _ (restrict hx hu orth ne)]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRestriction
