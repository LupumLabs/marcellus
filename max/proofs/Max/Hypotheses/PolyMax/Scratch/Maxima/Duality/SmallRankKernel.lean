import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankDistance

/-! # Resolving four charges by two marked coordinates

The two residual vectors have to cancel. If the signed inverse-cube sum is
nonzero at the first observation, at least one residual is nonzero. With
nonzero weights on the last two labels, both must then be nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankKernel

open Jet Exclusion DependRays SmallRankFrame
set_option autoImplicit false
noncomputable section

/-- Four distinct sites, off both observations, with the first two marked. -/
structure Layout (p : Fin 4 → V) (x y : V) : Prop where
  inj : Function.Injective p
  opp : Opposite (p 0) (p 1) x y
  offx : ∀ i, p i ≠ x
  offy : ∀ i, p i ≠ y

/-- The two gradient equations, linear in the strengths. -/
def forces (p : Fin 4 → V) (x y : V) : (Fin 4 → ℝ) →ₗ[ℝ] V × V :=
  let f := LinearMap.fst ℝ V Sym
  (f.comp (load p x)).prod (f.comp (load p y))

def K (p : Fin 4 → V) (x : V) (i : Fin 4) : V := coeff x (p 0) (p 1) (p i)

def residual (p : Fin 4 → V) (x y : V) (i : Fin 4) : V := K p x i - K p y i

variable {p : Fin 4 → V} {x y : V} {q : Fin 4 → ℝ}

theorem ker_iff :
    q ∈ LinearMap.ker (forces p x y) ↔ (load p x q).1 = 0 ∧ (load p y q).1 = 0 := by
  rw [LinearMap.mem_ker,Prod.ext_iff]
  rfl

theorem basis (h : Layout p x y) :
    area (force x (p 0)) (force x (p 1)) ≠ 0 ∧ area (force y (p 0)) (force y (p 1)) ≠ 0 :=
  let ne := (sign (h.inj.ne (by decide)) h.opp).ne
  ⟨left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩

theorem resolve (nz : area (force x (p 0)) (force x (p 1)) ≠ 0) :
    (load p x q).1 = 0 ↔ (q 0,q 1) + q 2 • K p x 2 + q 3 • K p x 3 = 0 := by
  let C := coords (force x (p 0)) (force x (p 1))
  have iff (z : V) : z = 0 ↔ C z = 0 := by
    refine ⟨fun e => by rw [e,map_zero],fun e => ?_⟩
    rw [← recover nz z]
    change (C z).1 • _ + (C z).2 • _ = 0
    rw [e]
    simp
  rw [iff]
  have sum : (load p x q).1 = ∑ i, q i • force x (p i) := by
    change (∑ i, q i • atom (p i - x)).1 = _
    rw [Prod.fst_sum]
    rfl
  rw [sum,Fin.sum_univ_four]
  unfold C
  simp only [map_add,map_smul,SmallRankFrame.fst nz,SmallRankFrame.snd nz,K,coeff]
  rw [show q 0 • ((1,0) : V) + q 1 • ((0,1) : V) = (q 0,q 1) by ext <;> simp]

theorem pair_iff (h : Layout p x y) :
    q ∈ LinearMap.ker (forces p x y) ↔
      (q 0,q 1) + q 2 • K p x 2 + q 3 • K p x 3 = 0 ∧
      q 2 • residual p x y 2 + q 3 • residual p x y 3 = 0 := by
  rw [ker_iff,resolve (basis h).1,resolve (basis h).2]
  apply and_congr_right
  intro eq
  unfold residual
  rw [smul_sub,smul_sub]
  have relation :
      q 2 • K p x 2 - q 2 • K p y 2 + (q 3 • K p x 3 - q 3 • K p y 3) =
        -((q 0,q 1) + q 2 • K p y 2 + q 3 • K p y 3) := by
    rw [← sub_eq_zero,← eq]
    abel
  rw [relation,neg_eq_zero]

theorem nonzero (h : Layout p x y) (hq : q ∈ LinearMap.ker (forces p x y))
    (ht : tr (load p x q).2 ≠ 0) (h₂ : q 2 ≠ 0) (h₃ : q 3 ≠ 0) :
    residual p x y 2 ≠ 0 ∧ residual p x y 3 ≠ 0 := by
  obtain ⟨gx,gy⟩ := ker_iff.mp hq
  have ab : p 0 ≠ p 1 := h.inj.ne (by decide)
  obtain ⟨i,hi⟩ := SmallRankDistance.nonzero h.inj ab h.opp h.offx h.offy gx gy ht
  have nd : ¬(residual p x y 2 = 0 ∧ residual p x y 3 = 0) := by
    rintro ⟨z,w⟩
    apply hi
    fin_cases i
    · exact sub_eq_zero.mpr ((SmallRankFrame.fst (basis h).1).trans
        (SmallRankFrame.fst (basis h).2).symm)
    · exact sub_eq_zero.mpr ((SmallRankFrame.snd (basis h).1).trans
        (SmallRankFrame.snd (basis h).2).symm)
    · exact z
    · exact w
  have cancel := ((pair_iff h).mp hq).2
  constructor
  · intro z
    rw [z,smul_zero,zero_add] at cancel
    exact nd ⟨z,(smul_eq_zero.mp cancel).resolve_left h₃⟩
  intro w
  rw [w,smul_zero,add_zero] at cancel
  exact nd ⟨(smul_eq_zero.mp cancel).resolve_left h₂,w⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankKernel
