import Max.Hypotheses.PolyMax.Annulus.Probe.Cost
import Max.Hypotheses.PolyMax.Annulus.Physical

/-! # Turning a small force into a simple root at the same physical point -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Lift Electrostatics ComplexDegree ComplexDegree.Linearization ComplexRoots

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {M δ : ℝ} {p : Fin n → Space} {o : Fin n}
  {t : Fin 10 → ℕ} {x : Space} {q : Fin n → ℝ} {c : Fin 10 → ℂ} {h : ℂ}

private theorem radial (p : Fin n → Space) (x : Space) (i : Fin n) (ne : x ≠ p i) :
    invDist (physical p x) i ^ 2 * square (pos (physical p x) - embed (p i)) = 1 := by
  have nz : (‖x - p i‖:ℂ) ≠ 0 := by simp [sub_ne_zero.mpr ne]
  rw [← quad_eq,quad_physical]
  change ((‖x - p i‖:ℂ)⁻¹)^2 * _ = 1
  rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz)]

private theorem original (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin 3) :
    jet p (fun i => (q i:ℂ)) (physical p x) (.inl j) = embed (field p q x) j := by
  have sum : field p q x j = ∑ i, weight p q x i * (x j - p i j) := by
    change (EuclideanSpace.proj j) (field p q x) = _
    simp [field,map_sum,EuclideanSpace.proj]
  simp [jet,row,column,pos,invDist,sum,Electrostatics.weight,dist_eq_norm,div_eq_mul_inv,inv_pow,mul_assoc]

private theorem joined (p : Fin n → Space) (a : Fin n → ℂ) (x : Space)
    (t : Fin 10 → ℕ) (b : Fin 10 → ℂ) (l : Entry) :
    let r := Fin.append p (curve ∘ t)
    jet r (Fin.append a b) (physical r x) l = jet p a (physical p x) l +
      jet (curve ∘ t) b (physical (curve ∘ t) x) l := by
  simp only [jet,Fin.sum_univ_add (a := n) (b := 10),row,pos,invDist,Function.comp_apply,
    physical_right,Fin.append_left,Fin.append_right]
  rfl

private theorem probe_jet (away : ∀ i, x ≠ curve (t i)) {f : V}
    (law : ∀ d, d < 10 → moment t c d = target (embed x) f h d) (l : Entry) :
    jet (curve ∘ t) (restore x t c) (physical (curve ∘ t) x) l = change f h l := by
  rw [← realize law]
  refine sum_congr rfl fun i _ => ?_
  rw [row,WeakCore.factor (radial _ _ i (away i)) l,restore]
  have nz : (‖x - curve (t i)‖:ℂ) ≠ 0 := by simp [sub_ne_zero.mpr (away i)]
  change c i * (‖x - curve (t i)‖:ℂ)^5 *
    (((‖x - curve (t i)‖:ℂ)⁻¹)^5 * _) = _
  rw [inv_pow,← mul_assoc,mul_assoc (c i),mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one]
  rfl

/-- The original strengths are untouched. Only the ten auxiliary strengths vary. -/
theorem Frame.simple (frame : Frame p o M t) (big : 8 ≤ M) (small : ‖x‖ ≤ 2*M)
    (away : ∀ i, x ≠ p i) (pos : 0 < δ) (tiny : ‖field p q x‖ ≤ δ) :
    let r := Fin.append p (curve ∘ t)
    ∃ b : Fin 10 → ℂ, (∀ i, ‖b i‖ ≤ M^14000 * δ) ∧
      Simple (system r (Fin.append (fun i => (q i:ℂ)) b)) (physical r x) := by
  let f := embed (field p q x)
  let a (i) := (q i:ℂ)
  let J := jet p a (physical p x)
  obtain ⟨h,pert,reg⟩ := perturb J f pos
  have low (j) : ‖f j‖ ≤ δ := (Distance.coord_le _ j).trans tiny
  obtain ⟨c,law,cost⟩ := correction big frame small low pert
  have far (i) : x ≠ curve (t i) := by
    intro e
    have le := (frame.far i).trans (curve_lower (t i))
    rw [← e] at le
    linarith
  let r := Fin.append p (curve ∘ t)
  let b := restore x t c
  have eq : jet r (Fin.append a b) (physical r x) = J + change f h := by
    ext l : 1
    rw [joined,probe_jet far law]
    rfl
  have root : system r (Fin.append a b) (physical r x) = 0 := by
    rw [root_iff,eq]
    constructor
    · intro i
      apply radial
      cases i using Fin.addCases <;> simp [r,away,far]
    intro j
    exact add_neg_eq_zero.mpr (original _ _ _ _)
  exact ⟨b,cost,(simple_iff root).mpr (eq.symm ▸ reg)⟩

end
end Max.Hypotheses.PolyMax.Annulus.Probe
