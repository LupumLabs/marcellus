import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWindow

/-! # Eliminate the one free strength

Each line changes one charge by an additive scalar. The required
increment is a scalar function of position in the original field.
The polar locus is the radial alignment equation. For a nonzero
initial charge the increment determines the reversal time, provided
it lies in range. Several positions can have the same increment.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Polar

open Electrostatics Challenge Prepared Transport FoldWindow

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x : Space} {u : ℝ} {t s : unitInterval}

def ray (p : Fin n → Space) (i : Fin n) (x : Space) :=
  (dist x (p i)^3)⁻¹ • (x - p i)

def increment (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  -dist x (p i) * ⟪x - p i,field p q x⟫

def locus (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :=
  {x | (∀ j, x ≠ p j) ∧ field p q x + increment p q i x • ray p i x = 0}

theorem add (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : ℝ) (x : Space) :
    field (line p q i u).1 (line p q i u).2 x = field p q x + u • ray p i x := by
  rw [line,Generic.sites]
  simp only [field,weight,Generic.axis,Prod.mk_add_mk,Pi.add_apply,add_div,add_smul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [ray,smul_smul,div_eq_mul_inv]
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

theorem scalar (off : x ≠ p i)
    (eq : field p q x + u • ray p i x = 0) : increment p q i x = u := by
  have pos : dist x (p i) ≠ 0 := dist_ne_zero.mpr off
  rw [increment,eq_neg_of_add_eq_zero_left eq,ray,inner_neg_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,← dist_eq_norm]
  field_simp

theorem characterize :
    Equilibrium (line p q i u).1 (line p q i u).2 x ↔
      x ∈ locus p q i ∧ increment p q i x = u := by
  constructor
  · intro h
    have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using h.1
    have e := h.2
    rw [add] at e
    have eq := scalar (off i) e
    exact ⟨⟨off,by rwa [eq]⟩,eq⟩
  rintro ⟨⟨off,h⟩,rfl⟩
  exact ⟨by simpa only [line,Generic.sites] using off,(add _ _ _ _ _).trans h⟩

theorem level :
    Equilibrium p (move q i t) x ↔
      x ∈ locus p q i ∧ increment p q i x = Prepared.time q i t := by
  simpa only [Prepared.path] using
    (characterize (p := p) (q := q) (i := i) (x := x) (u := Prepared.time q i t))

theorem injective (active : q i ≠ 0) : Function.Injective (Prepared.time q i) := by
  intro a b e
  exact Subtype.ext (by linarith [mul_right_cancel₀ active e])

theorem original (h : Equilibrium p q x) (i : Fin n) :
    x ∈ locus p q i ∧ increment p q i x = 0 := by
  simpa [start,Prepared.time] using
    (level (p := p) (q := q) (i := i) (x := x) (t := 0)).mp (by rwa [start])

theorem nonzero (data : Prepared.Data p q) (e : Event p q i t x) : field p q x ≠ 0 := by
  intro zero
  have h : Equilibrium p q x := ⟨e.1.1,zero⟩
  have eq := (level.mp e.1).2.symm.trans (original h i).2
  have z : t = 0 := injective (data.active i) (by simpa [Prepared.time] using eq)
  have good := data.initial x h
  apply e.2
  rwa [z,start]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Polar
