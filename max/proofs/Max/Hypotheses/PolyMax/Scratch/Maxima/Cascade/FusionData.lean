import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainMaximum
import Max.Hypotheses.PolyMax.Challenge.Record.Exact

/-! # A strong pair with independently small moment and reciprocal strength

Write the new strength as 1/ε and its displacement as ε times m.
The other strength at the old site is reduced by 1/ε. The base
positions and net charges may all move, and the two small parameters
can approach zero at unrelated rates. No sign or unit direction is
imposed on the displacement.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionData

open Electrostatics Challenge.Record Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Data (n : ℕ) := (Fin n → Space) × (Fin n → ℝ) × ℝ × Space

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

def base (p : Fin n → Space) (q : Fin n → ℝ) : Data n := (p,q,0,0)

def sites (a : Data n) (i : Fin n) := shift a.1 i a.2.2.2 a.2.2.1

def load (a : Data n) (i : Fin n) := split a.2.1 i (a.2.2.1)⁻¹

def Hit (a : Data n) (i : Fin n) (x : Space) : Prop :=
  a.2.2.1 ≠ 0 ∧ Equilibrium (sites a i) (load a i) x

theorem away {a : Data n} {x : Space} (h : Hit a i x) (j) : x ≠ a.1 j := by
  simpa only [sites,shift_succ] using h.2.1 j.succ

theorem fresh {a : Data n} {x : Space} (h : Hit a i x) :
    x - a.1 i - a.2.2.1 • a.2.2.2 ≠ 0 := by
  rw [sub_sub,sub_ne_zero]
  exact h.2.1 0

def rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∑ j ∈ Finset.univ.erase i, weight p q x j • (x - p j)

theorem divide (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    field p q x = (q i/‖x-p i‖^3) • (x-p i) + rest p q i x := by
  rw [field,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [rest,weight,dist_eq_norm]

theorem smooth {x : Space} (off : ∀ j, j ≠ i → x ≠ p j) (q : Fin n → ℝ) :
    ContDiffAt ℝ 1 (fun z : Data n × Space => rest z.1.1 z.1.2.1 i z.2)
      (base p q,x) := by
  refine ContDiffAt.sum fun j hj => ?_
  have ne := off j (Finset.mem_erase.mp hj).1
  have site : ContDiffAt ℝ 1 (fun z : Data n × Space => z.1.1 j) (base p q,x) := by fun_prop
  have str : ContDiffAt ℝ 1 (fun z : Data n × Space => z.1.2.1 j) (base p q,x) := by fun_prop
  exact (str.div ((contDiffAt_snd.dist ℝ site ne).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr ne))).smul (contDiffAt_snd.sub site)

theorem equation {a : Data n} {x : Space} (h : Hit a i x) :
    field a.1 a.2.1 x + a.2.2.1⁻¹ •
      (radial a.2.2.2 a.2.2.1 (x-a.1 i) - radial a.2.2.2 0 (x-a.1 i)) = 0 := by
  rw [← shift_field]
  exact h.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionData
