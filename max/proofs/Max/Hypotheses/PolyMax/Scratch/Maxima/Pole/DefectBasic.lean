import Max.Hypotheses.PolyMax.Offplane.Side.Count
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # Directed defect of a physical source

A point in the open half-plane is equipped with the two tangent vectors dual
to the logarithmic distance differentials at the marked sites. These coordinates
turn the frozen, balanced curvature into a graph quadratic form on three nodes.
Its evaluations at (1,0), (0,1) and (1,1) recover its three edge coefficients,
including their signs. There is no assumption on the side of a unit source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectBasic

open Electrostatics Challenge Offplane.Side Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {k l : Fin n} {v e : Space} {b : ℝ}

/-- A frame in the plane of the sites. The positive half-plane is the side of e. -/
structure Frame (p : Fin n → Space) (k l : Fin n) (v e : Space) (b : ℝ) : Prop where
  unit : ‖v‖ = 1
  level : ∀ j, ⟪v, p j⟫ = b
  distinct : p k ≠ p l
  tangent : ⟪v, e⟫ = 0
  perp : ⟪e, p l - p k⟫ = 0
  nonzero : e ≠ 0

/-- The two dual tangent vectors at a point with coordinates z. The third
tilt coordinate is identically zero, fixing the additive constant. -/
structure Node (p : Fin n → Space) (k l : Fin n) (v e : Space) where
  z : ℝ × ℝ
  up : z ∈ upperHalf
  u : Space
  w : Space
  vu : ⟪v, u⟫ = 0
  vw : ⟪v, w⟫ = 0
  tu : tilt p k l (place p k l e z) u = ![1, 0, 0]
  tw : tilt p k l (place p k l e z) w = ![0, 1, 0]

/-- Evaluation point in space. -/
def Node.x (A : Node p k l v e) : Space := place p k l e A.z

/-- Every point of the open half-plane admits this representation. -/
theorem exists_node (f : Frame p k l v e b) {x : Space} (on : ⟪v, x⟫ = b)
    (above : 0 < ⟪e, x - p k⟫) : ∃ A : Node p k l v e, A.x = x := by
  obtain ⟨z, rfl⟩ := place_surj f.unit f.level f.distinct f.tangent f.perp f.nonzero on
  have up : z ∈ upperHalf := by
    rw [place_side f.perp] at above
    have := f.nonzero
    exact (pos_iff_pos_of_mul_pos above).mpr (by positivity)
  have get (a c : ℝ) :
      ∃ u : Space, ⟪v, u⟫ = 0 ∧ tilt p k l (place p k l e z) u = ![a, c, 0] := by
    obtain ⟨u, hu, ht⟩ := tilt_surj f.level f.distinct f.tangent f.perp f.nonzero up ![a, c, 0]
    refine ⟨u, hu, funext fun i => ?_⟩
    have eq := ht i 2
    change tilt p k l (place p k l e z) u i - 0 = ![a, c, 0] i - 0 at eq
    simpa only [sub_zero] using eq
  obtain ⟨u, hu, tu⟩ := get 1 0
  obtain ⟨w, hw, tw⟩ := get 0 1
  exact ⟨⟨z, up, u, w, hu, hw, tu, tw⟩, rfl⟩

theorem Node.above (A : Node p k l v e) (f : Frame p k l v e b) :
    0 < ⟪e, A.x - p k⟫ := by
  rw [Node.x, place_side f.perp]
  have := f.nonzero
  exact mul_pos A.up (by positivity)

theorem Node.tuw (A : Node p k l v e) :
    tilt p k l A.x (A.u + A.w) = ![1, 1, 0] := by
  have add : tilt p k l A.x (A.u + A.w) = tilt p k l A.x A.u + tilt p k l A.x A.w := by
    ext i
    fin_cases i <;> simp [tilt, inner_add_right, add_div]
  rw [add, Node.x, A.tu, A.tw]
  ext i
  fin_cases i <;> simp

/-- A linear combination of three quadratic evaluations. It is the pairing of
the kernel K with the three unordered edge weights of that form. -/
def pair (K : Fin 3 → Fin 3 → ℝ) (a b c : ℝ) : ℝ :=
  a * ((K 0 1 + K 0 2 - K 1 2) / 2) + b * ((K 0 1 - K 0 2 + K 1 2) / 2) +
    c * ((K 0 2 + K 1 2 - K 0 1) / 2)

/-- Reconstructed weights. Put each unordered edge into a single entry. -/
def graph (a b c : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, (a + b - c) / 2, (a + c - b) / 2], ![0, 0, (b + c - a) / 2], ![0, 0, 0]]

theorem pair_graph (K : Fin 3 → Fin 3 → ℝ) (a b c : ℝ) :
    pair K a b c = ∑ i, ∑ j, graph a b c i j * K i j := by
  simp [pair, graph, Fin.sum_univ_three]
  ring

theorem graph_form (a b c : ℝ) (d : Fin 3 → ℝ) :
    (∑ i, ∑ j, graph a b c i j * (d i - d j) ^ 2) =
      (d 0 - d 2) ^ 2 * a + (d 1 - d 2) ^ 2 * b +
        (d 0 - d 2) * (d 1 - d 2) * (c - a - b) := by
  simp [graph, Fin.sum_univ_three]
  ring

/-- Pairing at a point, applied to a given function of tangent directions. -/
def pairing (A : Node p k l v e) (K : Fin 3 → Fin 3 → ℝ) (Q : Space → ℝ) : ℝ :=
  pair K (Q A.u) (Q A.w) (Q (A.u + A.w))

/-- The balanced second directional derivative with the sign and factor in Ψ. -/
def form (A : Node p k l v e) (s ξ : Space) : ℝ := -curve p k l s A.x ξ / 3

/-- The base or tip kernel evaluated on the three marked-distance ratios. -/
def kernel (L : ℝ → ℝ → ℝ) (A B : Node p k l v e) (i j : Fin 3) : ℝ :=
  L (ratio p k l A.x B.x i) (ratio p k l A.x B.x j)

/-- The base pairing in the directed comparison of A with B. -/
def first (A B : Node p k l v e) (s : Space) : ℝ :=
  pairing A (kernel baseKernel A B) (form A s)

/-- The tip pairing uses the same ratios and the curvature at B. -/
def second (A B : Node p k l v e) (s : Space) : ℝ :=
  pairing B (kernel tipKernel A B) (form B s)

/-- Directed defect of a physical unit source at s. Use this off the two
evaluation points. The first term is the actual tangent gap in the chart. -/
def psi (A B : Node p k l v e) (s : Space) : ℝ :=
  defect p k l s A.x B.x - first A B s - second A B s

theorem psi_self (f : Frame p k l v e b) (A : Node p k l v e) (s : Space) :
    psi A A s = 0 := by
  obtain ⟨ha, hb⟩ := place_ne_marked f.perp f.nonzero A.up
  have hρ : ratio p k l A.x A.x = fun _ => 1 := by
    ext i
    fin_cases i <;>
      simp [ratio, Node.x, div_self (dist_pos.mpr ha).ne', div_self (dist_pos.mpr hb).ne']
  simp [psi, defect, Offplane.Line.dot, first, second, pairing, pair, kernel, hρ, baseKernel,
    tipKernel]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectBasic
