import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Transport

/-! # The anchor pencil and its polynomial site and contact charts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def coeff (b : Fin n → ℂ) (t : ℂ) (i : Fin n) : ℂ := 1 + t * (b i - 1)

/-- The anchor has order zero and all other strengths have order six.
At parameter one we reach any prescribed strength vector. -/
def strengths (j : Fin n) (b : Fin n → ℂ) (t : ℂ) (i : Fin n) : ℂ :=
  (if i = j then 1 else t ^ 6) * coeff b t i

@[simp] theorem coeff_zero (b : Fin n → ℂ) (i : Fin n) : coeff b 0 i = 1 := by
  simp [coeff]

@[simp] theorem strengths_one (j : Fin n) (b : Fin n → ℂ) :
    strengths j b 1 = b := by
  ext i : 1
  simp [strengths, coeff]

/-- A spatial blowup at one weak site, or a simultaneous rescaling at
a subset of the quadratic distance divisors. -/
inductive Chart (n : ℕ)
  | site (i : Fin n)
  | cut (s : Finset (Fin n))
  deriving DecidableEq

namespace Chart

def support : Chart n → Finset (Fin n)
  | site i => {i}
  | cut s => s

def scale (p : Fin n → Space) (t : ℂ) : Chart n → Scale n
  | site i => ⟨embed (p i), t^3, fun k => if k = i then t^3 else 1⟩
  | cut s => ⟨0, 1, fun k => if k ∈ s then t^2 else 1⟩

theorem regular (p : Fin n → Space) {t : ℂ} (ht : t ≠ 0) (c : Chart n) :
    (c.scale p t).Regular := by
  cases c <;> constructor <;> simp [scale, ht] <;> intro i <;> split <;> simp [ht]

def mass (j : Fin n) (b : Fin n → ℂ) (t : ℂ) (c : Chart n) (i : Fin n) : ℂ :=
  (if i = j ∨ i ∈ c.support then 1 else t ^ 6) * coeff b t i

def frame (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ) (t : ℂ) (c : Chart n) :
    Frame n :=
  match c with
  | site i =>
    ⟨fun k => if k = i then 1 else t ^ 3, fun k => embed (p k) - embed (p i),
      c.mass j b t, fun _ => 1⟩
  | cut s =>
    ⟨fun _ => 1, fun k => embed (p k), c.mass j b t,
      fun k => if k ∈ s then t ^ 4 else 1⟩

private theorem coeff_poly (b : Fin n → ℂ) (i : Fin n) :
    CPoly (fun z : Vec (Option (Lift.Coord n)) => coeff b (z none) i) :=
  (CPoly.const 1).add ((CPoly.coord none).mul (CPoly.const (b i - 1)))

theorem pencil (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ) (c : Chart n) :
    Pencil (fun t => (c.frame p j b t).system) := by
  have m (i) : CPoly (fun z : Vec (Option (Lift.Coord n)) => c.mass j b (z none) i) := by
    by_cases h : i = j ∨ i ∈ c.support
    · simpa only [mass, if_pos h, one_mul] using coeff_poly b i
    simp only [mass, if_neg h]
    exact ((CPoly.coord none).pow 6).mul (coeff_poly b i)
  cases c with
  | site i =>
    refine Frame.pencil _ ?_ (fun _ _ => CPoly.const _) m (fun _ => CPoly.const _)
    intro k
    by_cases e : k = i
    · simp only [frame, if_pos e]; exact CPoly.const _
    simp only [frame, if_neg e]
    exact (CPoly.coord none).pow 3
  | cut s =>
    refine Frame.pencil _ (fun _ => CPoly.const _) (fun _ _ => CPoly.const _) m ?_
    intro k
    by_cases e : k ∈ s
    · simp only [frame, if_pos e]; exact (CPoly.coord none).pow 4
    simp only [frame, if_neg e]
    exact CPoly.const _

end Chart

theorem pencil_strengths (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ) :
    Pencil (fun t => Lift.system p (strengths j b t)) := by
  have a (i) : CPoly (fun z : Vec (Option (Lift.Coord n)) => strengths j b (z none) i) := by
    by_cases e : i = j
    · simpa only [strengths, if_pos e, one_mul] using Chart.coeff_poly b i
    simp only [strengths, if_neg e]
    exact ((CPoly.coord none).pow 6).mul (Chart.coeff_poly b i)
  rintro (k | i)
  · simp only [Lift.system, Sum.elim_inl, Function.comp_apply]
    exact CPoly.sum _ fun i _ =>
      ((a i).mul ((CPoly.coord (some (Sum.inr i) : Option (Lift.Coord n))).pow 3)).mul
        ((CPoly.coord (some (Sum.inl k) : Option (Lift.Coord n))).sub (CPoly.const _))
  simp only [Lift.system, Sum.elim_inr, quad, Function.comp_apply]
  exact (((CPoly.coord (some (Sum.inr i) : Option (Lift.Coord n))).pow 2).mul (CPoly.sum _ fun k _ =>
    ((CPoly.coord (some (Sum.inl k) : Option (Lift.Coord n))).sub (CPoly.const _)).pow 2)).sub (CPoly.const 1)

end
end Max.Hypotheses.PolyMax.ComplexDegree
