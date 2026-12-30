import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusVelocity
import Max.Hypotheses.PolyMax.Curve.Power

/-! # Arbitrary real powers on a spatial algebraic graph

Let U denote the chosen coordinate of the polynomial tangent field.
Each derivative adds a factor U⁻² and lowers the base exponent by
one. Its new numerator is polynomial in the original spatial variables.
The sign of U need not be positive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPower

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet HeightApolloniusVelocity
open MvPolynomial Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {ι : Type*}

def numerator (V : Triple) (k : Fin 3) (A B : Poly) (e : ℝ) : ℕ → Poly
  | 0 => A
  | r+1 =>
    let S := numerator V k A B e r
    V k * B * tangent V S + S * (C (e-r) * V k * tangent V B - C (2*(r:ℝ)) * B *
      tangent V (V k))

def factor (f : ℝ → Point) (U : Poly) (t : ℝ) := (observe f U t ^ 2)⁻¹

def powers (f : ℝ → Point) (V : Triple) (k : Fin 3) (A B : ι → Poly) (e : ι → ℝ)
    (i : ι) : Curve.Jet := fun r t =>
  observe f (numerator V k (A i) (B i) (e i) r) t *
    observe f (B i) t ^ (e i - r) * factor f (V k) t ^ r

theorem derivative (G : Chart P Q k I f) (ht : t ∈ I) (r : ℕ) :
    HasDerivAt (fun s => factor f (normal P Q k) s ^ r)
      (-(2*(r:ℝ)) * observe f (tangent (normal P Q) (normal P Q k)) t *
        factor f (normal P Q k) t ^ (r+1)) t := by
  let U := normal P Q k
  let a := observe f (tangent (normal P Q) U) t
  have nz : observe f U t ≠ 0 := G.live _ ht
  have da : HasDerivAt (factor f U) (-2 * a * factor f U t ^ 2) t := by
    convert! ((slope G ht U).fun_pow 2).inv (pow_ne_zero 2 nz) using 1
    change -2 * a * ((observe f U t ^ 2)⁻¹)^2 = -(_ * _ * (a / observe f U t)) / _
    norm_num
    field_simp
  induction r with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ r ih =>
    simp only [pow_succ,Nat.cast_succ]
    convert! ih.fun_mul da using 1
    simp only [pow_succ]
    dsimp [a,U]
    ring

theorem system (G : Chart P Q k I f) (ht : t ∈ I) (A B : ι → Poly) (e : ι → ℝ)
    (pos : ∀ i, 0 < observe f (B i) t) :
    Curve.SystemAt (powers f (normal P Q) k A B e) t := by
  have nz : observe f (normal P Q k) t ≠ 0 := G.live _ ht
  constructor
  · intro i r
    refine ((analytic G ht _).mul ?_).mul
      ((((analytic G ht _).pow 2).inv (pow_ne_zero 2 nz)).pow r)
    have a := analytic G ht (B i)
    refine ((a.log (pos i)).mul (analyticAt_const (v := e i - r))).rexp.congr ?_
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds (pos i))] with y hy
    exact (Real.rpow_def_of_pos hy _).symm
  intro i r
  have db := (slope G ht (B i)).rpow_const (p := e i - r) (Or.inl (pos i).ne')
  let N := numerator (normal P Q) k (A i) (B i) (e i) r
  convert! ((slope G ht N).fun_mul db).fun_mul (derivative G ht r) using 1
  have he : observe f (B i) t ^ (e i - r) =
      observe f (B i) t ^ (e i - r - 1) * observe f (B i) t := by
    rw [← Real.rpow_add_one (pos i).ne',sub_add_cancel]
  simp only [powers,numerator,N,Nat.cast_succ,pow_succ]
  rw [show e i - ((r : ℝ) + 1) = e i - r - 1 by ring,he]
  simp only [factor,observe,map_add,map_sub,map_mul,eval_C] at nz ⊢
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPower
