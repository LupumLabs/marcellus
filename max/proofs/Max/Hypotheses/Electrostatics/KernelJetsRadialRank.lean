import Max.Hypotheses.Electrostatics.KernelJetsRadialRule

/-! # Four moment rows determine the five contact masses up to scale -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile

open Matrix
set_option autoImplicit false
noncomputable section

/-- Physical masses at the two meridians, equator, inner edge and pole. -/
@[ext] structure ContactMasses where
  first : ℝ
  second : ℝ
  equator : ℝ
  edge : ℝ
  pole : ℝ

/-- The rows Z₂, Z₆, S, J with adjustable multipliers for Z₂ and J. -/
def contactRows (a b : ℝ) : Fin 4 → OcticProfile :=
  ![⟨a,0,0,0,0,0,0,0⟩, ⟨0,0,0,1,0,0,0,0⟩, ⟨0,0,0,0,1,0,0,0⟩, ⟨0,0,0,0,0,0,0,b⟩]

/-- Subtract the pole from the edge and extract a factor q³ from the inner columns. -/
def contactMatrix (q s x y u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i => ![(contactRows (q^2) 1 i).value 1 x ((1-x)^2),
    (contactRows (q^2) 1 i).value 1 y ((1-y)^2), (contactRows (q^2) 1 i).value 1 0 u,
    (contactRows 1 q i).value 1 s v - (contactRows 1 q i).value 1 1 0]

private theorem inner_rows (q t a : ℝ) (i : Fin 4) :
    (contactRows (q^2) 1 i).value q t a = q^3 * (contactRows 1 q i).value 1 t a := by
  fin_cases i <;> simp [contactRows, value, symFour, symSix, symEight] <;> ring

namespace ContactMasses

def inner (m : ContactMasses) := m.edge + m.pole

def total (m : ContactMasses) := m.first + m.second + m.equator + m.inner

def scale (m : ContactMasses) (k : ℝ) : ContactMasses :=
  ⟨k * m.first, k * m.second, k * m.equator, k * m.edge, k * m.pole⟩

/-- No normalization or sign assumptions on the five weights. -/
def Balanced (m : ContactMasses) (q s x y u v : ℝ) : Prop :=
  ∀ d : OcticProfile,
    m.first * d.value 1 x ((1-x)^2) + m.second * d.value 1 y ((1-y)^2) +
      m.equator * d.value 1 0 u + (m.edge * d.value q s v + m.pole * d.value q 1 0) = 0

variable {q s x y u v : ℝ} {m n : ContactMasses}

private def column (m : ContactMasses) (q : ℝ) : Fin 4 → ℝ :=
  ![m.first, m.second, m.equator, q^3 * m.edge]

private theorem Balanced.rows (hm : m.Balanced q s x y u v) (i : Fin 4) :
    (contactMatrix q s x y u v *ᵥ m.column q) i =
      -(q^3 * m.inner * (contactRows 1 q i).value 1 1 0) := by
  have h := hm (contactRows (q^2) 1 i)
  rw [inner_rows, inner_rows] at h
  simp [contactMatrix, column, mulVec, dotProduct, Fin.sum_univ_four, inner]
  linear_combination h

private theorem Balanced.eq_scale (hm : m.Balanced q s x y u v)
    (hn : n.Balanced q s x y u v) (hq : 0 < q)
    (rank : (contactMatrix q s x y u v).det ≠ 0)
    {k : ℝ} (mass : m.inner = k * n.inner) : m = n.scale k := by
  have eq : m.column q = k • n.column q := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr rank))
    rw [mulVec_smul]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hm.rows, hn.rows, mass]
    ring
  have edge : m.edge = k * n.edge := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hq.ne')
    rw [mul_left_comm]
    exact congrFun eq 3
  ext
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2
  · exact edge
  · change m.pole = k * n.pole
    unfold inner at mass
    linear_combination mass - edge

/-- Every nonzero balanced vector spans the kernel. Zero inner mass forces all
five masses to vanish, so one can normalize even when neither shell was assumed active. -/
theorem Balanced.unique (hm : m.Balanced q s x y u v)
    (hn : n.Balanced q s x y u v) (hq : 0 < q)
    (rank : (contactMatrix q s x y u v).det ≠ 0)
    (nonzero : n ≠ ⟨0,0,0,0,0⟩) : m = n.scale (m.inner / n.inner) := by
  have hi : n.inner ≠ 0 := by
    intro h
    apply nonzero
    simpa [scale] using hn.eq_scale hn hq rank (k := 0) (by simp [h])
  exact hm.eq_scale hn hq rank (div_mul_cancel₀ m.inner hi).symm

end ContactMasses

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile
