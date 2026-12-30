import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

/-! # Paired jets of the library potential

The two coordinate directions form an orthonormal basis for the plane orthogonal to v.
All sources and test points lie at the same level in direction v. The plane need not
contain the origin. Gradients use the sign of the potential, opposite to the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

open Electrostatics Challenge Offplane Finset Jet Exclusion
open scoped RealInnerProductSpace Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {v x y : Space} {b : ℝ} {k l : Fin n}

/-- Orthonormal axes of the plane normal to v. -/
structure Axes (v : Space) where
  e : Space
  f : Space
  unit₁ : ‖e‖ = 1
  unit₂ : ‖f‖ = 1
  perp : ⟪e, f⟫ = 0
  flat₁ : ⟪v, e⟫ = 0
  flat₂ : ⟪v, f⟫ = 0
  span : ∀ z : Space, ⟪v, z⟫ = 0 → z = ⟪z, e⟫ • e + ⟪z, f⟫ • f

/-- The library frame supplies the axes for any unit normal. -/
theorem axes (hv : ‖v‖ = 1) : Nonempty (Axes v) := by
  obtain ⟨e, f, h₁, h₂, orth, he, hf, hs⟩ := Offplane.frame hv
  exact ⟨⟨e, f, h₁, h₂, orth, he, hf, hs⟩⟩

/-- Project a physical vector onto our two coordinates. -/
def coord (B : Axes v) : Space →ₗ[ℝ] V where
  toFun z := (⟪z, B.e⟫, ⟪z, B.f⟫)
  map_add' z t := by ext <;> simp [inner_add_left]
  map_smul' c z := by ext <;> simp [real_inner_smul_left]

/-- Realize a coordinate displacement as a tangent vector. -/
def vector (B : Axes v) (w : V) : Space := w.1 • B.e + w.2 • B.f

variable (B : Axes v)

theorem flat (w : V) : ⟪v, vector B w⟫ = 0 := by
  simp [vector, inner_add_right, real_inner_smul_right, B.flat₁, B.flat₂]

theorem vector_coord (h : ⟪v, x⟫ = 0) : vector B (coord B x) = x := (B.span x h).symm

theorem coord_vector (w : V) : coord B (vector B w) = w := by
  change (⟪vector B w, B.e⟫, ⟪vector B w, B.f⟫) = w
  have h : ⟪B.f, B.e⟫ = 0 := (real_inner_comm _ _).trans B.perp
  simp [vector, inner_add_left, real_inner_smul_left, B.unit₁, B.unit₂, h, B.perp]

theorem coord_ne (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b) (h : x ≠ y) :
    coord B x ≠ coord B y := by
  intro he
  have h₀ : ⟪v, x - y⟫ = 0 := by rw [inner_sub_right, hx, hy, sub_self]
  have hh := vector_coord B h₀
  rw [map_sub, he, sub_self, vector] at hh
  exact (sub_ne_zero.mpr h) (by simpa using hh.symm)

theorem coord_dot (x : Space) (w : V) : dot (coord B x) w = ⟪x, vector B w⟫ := by
  change ⟪x, B.e⟫ * w.1 + ⟪x, B.f⟫ * w.2 = _
  rw [vector, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem dist_coord (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b) :
    radius (coord B y - coord B x) = dist x y := by
  have h₀ : ⟪v, y - x⟫ = 0 := by rw [inner_sub_right, hx, hy, sub_self]
  have eq := coord_dot B (y - x) (coord B (y - x))
  rw [vector_coord B h₀, real_inner_self_eq_norm_sq] at eq
  rw [← map_sub, dist_comm, dist_eq_norm]
  unfold radius
  rw [sq, sq, ← show dot (coord B (y - x)) (coord B (y - x)) =
    (coord B (y - x)).1 * (coord B (y - x)).1 +
      (coord B (y - x)).2 * (coord B (y - x)).2 from rfl, eq, Real.sqrt_sq (norm_nonneg _)]

/-- The gradient slot is exactly the negative of the projected physical field. -/
theorem grad_eq (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (q : Fin n → ℝ) :
    (load (coord B ∘ p) (coord B x) q).1 = -coord B (field p q x) := by
  change (∑ j, q j • atom (coord B (p j) - coord B x)).1 = _
  simp only [Prod.fst_sum, Prod.smul_fst, atom, field, map_sum, map_smul, map_sub,
    weight, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dist_coord B hx (level j), smul_smul, mul_one_div, ← smul_neg, neg_sub]

/-- At any nonsingular observation point we have the genuine gradient of the potential. -/
theorem grad_potential (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) :
    (load (coord B ∘ p) (coord B x) q).1 = coord B (∇ (potential q p) x) := by
  rw [grad_eq B level hx, gradient_eq away, map_neg]

theorem trace_load (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) :
    tr (load (coord B ∘ p) (coord B x) q).2 = ∑ j, weight p q x j := by
  change tr (∑ j, q j • atom (coord B (p j) - coord B x)).2 = _
  rw [Prod.snd_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Prod.smul_snd, map_smul, tr_atom (sub_ne_zero.mpr (coord_ne B (level j) hx (away j).symm)),
    dist_coord B hx (level j), smul_eq_mul, mul_one_div, weight]

/-- Directional second derivative in the actual plane for every tangent displacement. -/
theorem hess_eq (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (w : V) :
    quad w (hess (load (coord B ∘ p) (coord B x) q).2) =
      iteratedFDeriv ℝ 2 (potential q p) x ![vector B w, vector B w] := by
  have hw : dot w w = ‖vector B w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← coord_dot, coord_vector]
  rw [quad_hess, trace_load B level hx away, hw, hessian_self away]
  congr 2
  change quad w (∑ j, q j • atom (coord B (p j) - coord B x)).2 = _
  rw [Prod.snd_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Prod.smul_snd, map_smul, atom, map_smul, quad_outer, dist_coord B hx (level j),
    smul_eq_mul, smul_eq_mul, ← map_sub, coord_dot, ← neg_sub x (p j), inner_neg_left, neg_sq]
  ring

/-- A physical equilibrium with negative definite tangential Hessian gives a MaxJet. -/
theorem max_of_crest (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (eq : x ∈ equilibria q p)
    (down : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0) :
    MaxJet (load (coord B ∘ p) (coord B x) q) := by
  obtain ⟨away, zero⟩ := mem_iff.mp eq
  refine ⟨by rw [grad_eq B level hx, zero, map_zero, neg_zero], fun w ne => ?_⟩
  rw [hess_eq B level hx away]
  apply down _ (flat B w)
  intro h
  exact ne ((coord_vector B w).symm.trans (by rw [h, map_zero]))

/-- The converse recovers the full field equation because the physical field is tangent. -/
theorem crest_of_max (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (hm : MaxJet (load (coord B ∘ p) (coord B x) q)) :
    x ∈ equilibria q p ∧
      ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0 := by
  obtain ⟨zero, down⟩ := hm
  rw [grad_eq B level hx, neg_eq_zero] at zero
  have tang : ⟪v, field p q x⟫ = 0 := by
    simp [field, inner_sum, real_inner_smul_right, inner_sub_right, hx, level]
  refine ⟨mem_iff.mpr ⟨away, ?_⟩, fun u hu ne => ?_⟩
  · rw [← vector_coord B tang, zero, vector]
    simp
  have hne : coord B u ≠ 0 := by
    intro he
    apply ne
    rw [← vector_coord B hu, he, vector]
    simp
  have hv := down _ hne
  rwa [hess_eq B level hx away, vector_coord B hu] at hv

/-- A physical straddling pair maps to a straddling pair in Cartesian coordinates. -/
theorem project_opposite (level : ∀ j, ⟪v, p j⟫ = b)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b) {e : Space}
    (perp : ⟪e, p l - p k⟫ = 0) (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0) :
    Opposite (coord B (p k)) (coord B (p l)) (coord B x) (coord B y) := by
  have hi (z : Space) (hz : ⟪v, z⟫ = b) :
      dot (coord B e) (coord B z - coord B (p k)) = ⟪e, z - p k⟫ := by
    rw [← map_sub, coord_dot, vector_coord B (by rw [inner_sub_right, hz, level, sub_self])]
  exact ⟨coord B e, (hi _ (level l)).trans perp, up.trans_eq (hi _ hx).symm,
    (hi _ hy).trans_lt dn⟩

/-- Conditional S1 for the physical equilibrium and Hessian predicates. Strengths at the
two marked sites are unrestricted. All remaining sites have nonnegative strengths. -/
theorem s1 (sep : Separates) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (kl : p k ≠ p l) (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    {e : Space} (perp : ⟪e, p l - p k⟫ = 0)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b) (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_opposite sep (coord_ne B (level k) (level l) kl)
    (project_opposite B level hx hy perp up dn) ?_ ?_ ?_ (max_of_crest B level hx ex dx)
    (max_of_crest B level hy ey dy)
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  exact fun j h₁ h₂ => pos j (fun e => h₁ (congrArg (coord B ∘ p) e))
    (fun e => h₂ (congrArg (coord B ∘ p) e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual
