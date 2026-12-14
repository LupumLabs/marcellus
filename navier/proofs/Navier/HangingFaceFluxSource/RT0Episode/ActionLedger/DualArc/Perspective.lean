import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Hamiltonian

/-! # Perspective actions and the tangent bound for `H₊`

The integrand is `f(x, v) = ∑ vᵀSᵢv / mᵢ(x)` with forms `Sᵢ` and affine masses
`mᵢ(x) = aᵢ + bᵢ·x`; `G(x) = ∑ Sᵢ / mᵢ(x)` and `H₊(x, P)` means `H₊(G(x), P)`. A landed cell is
one such term (`cellTerm`). Every bound below assumes the `Sᵢ` positive semidefinite.

Each term obeys `2(Sᵢzᵢ)·v - mᵢ(x) zᵢᵀSᵢzᵢ ≤ vᵀSᵢv / mᵢ(x)` for every test vector `zᵢ` and
every state with `mᵢ(x) > 0`: completing the square in the perspective. At a state with every
`mᵢ(x) > 0`, with residual `w = P - 2∑ Sᵢzᵢ ≤ 0` and `v ≥ 0`, this gives
`P·v - f(x, v) ≤ ∑ mᵢ(x) zᵢᵀSᵢzᵢ`, an affine function of the state. Choosing `zᵢ = v̂/mᵢ(x̂)` at
an anchor `x̂` with nonzero masses turns it into the tangent `G(x̂)(v̂) + g·(x - x̂)`,
`g = ∑ bᵢ (v̂ᵀSᵢv̂)/mᵢ(x̂)²`. Only the sign of the residual at the anchor is used, and the anchor
masses need only be nonzero; the priced states need positive masses. With positive anchor masses,
`G(x̂)` positive definite and `v̂` the velocity maximizing `P·v - vᵀG(x̂)v` over `v ≥ 0` at fixed
`P`, this is the tangent bound `H₊(x, P) ≤ H₊(x̂, P) + g·(x - x̂)` at every state with positive
masses. If `G` is positive definite throughout the positive-mass region, `x ↦ H₊(x, P)` is
concave there. The same minorants give joint convexity of `f`. No derivative of `H₊` is taken.
-/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc

open PotentialLower (Coord dot Cell action)

noncomputable section

/-- One perspective term `vᵀSv / m(x)` with affine mass `m(x) = base + slope·x`. -/
structure Term where
  form : Form
  base : ℝ
  slope : Coord

def Term.mass (T : Term) (x : Coord) : ℝ := T.base + dot T.slope x

theorem dot_add (p x y : Coord) : dot p (x + y) = dot p x + dot p y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_smul (p x : Coord) (s : ℝ) : dot p (s • x) = s * dot p x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem add_dot (p q x : Coord) : dot (p + q) x = dot p x + dot q x := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem smul_dot (p x : Coord) (s : ℝ) : dot (s • p) x = s * dot p x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem sub_dot (p q x : Coord) : dot (p - q) x = dot p x - dot q x := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem sum_dot {ι : Type*} (s : Finset ι) (p : ι → Coord) (x : Coord) :
    dot (∑ i ∈ s, p i) x = ∑ i ∈ s, dot (p i) x := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

theorem Term.mass_combo (T : Term) (x y : Coord) {a b : ℝ} (h : a + b = 1) :
    T.mass (a • x + b • y) = a * T.mass x + b * T.mass y := by
  simp only [Term.mass, dot_add, dot_smul]
  linear_combination (-T.base) * h

theorem Form.eval_smul (G : Form) (s : ℝ) (v : Coord) : G.eval (s • v) = s ^ 2 * G.eval v := by
  simp only [Form.eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- For a positive semidefinite form and `m(x) > 0`, `2(Sz)·v - m(x) zᵀSz ≤ vᵀSv/m(x)`: completing
the perspective square. -/
theorem Term.support {T : Term} (hS : T.form.PosSemidef) {x : Coord} (hm : 0 < T.mass x)
    (z v : Coord) :
    2 * dot (T.form.apply z) v - T.mass x * T.form.eval z ≤ T.form.eval v / T.mass x := by
  have gap : T.form.eval v / T.mass x - 2 * dot (T.form.apply z) v + T.mass x * T.form.eval z =
      T.form.eval (v - T.mass x • z) / T.mass x := by
    field_simp
    simp only [Form.eval, Form.apply, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have := div_nonneg (hS.eval_nonneg (v - T.mass x • z)) hm.le
  linarith

variable {ι : Type*} [Fintype ι]

/-- `f(x, v) = ∑ vᵀSᵢv / mᵢ(x)`. -/
def integrand (terms : ι → Term) (x v : Coord) : ℝ :=
  ∑ i, (terms i).form.eval v / (terms i).mass x

/-- `G(x) = ∑ Sᵢ / mᵢ(x)`. -/
def metric (terms : ι → Term) (x : Coord) : Form :=
  ⟨∑ i, (terms i).form.g₁₁ / (terms i).mass x, ∑ i, (terms i).form.g₁₂ / (terms i).mass x,
    ∑ i, (terms i).form.g₂₂ / (terms i).mass x⟩

/-- `∑ Sᵢ`. -/
def formSum (terms : ι → Term) : Form :=
  ⟨∑ i, (terms i).form.g₁₁, ∑ i, (terms i).form.g₁₂, ∑ i, (terms i).form.g₂₂⟩

/-- The positive-mass region. -/
def wet (terms : ι → Term) : Set Coord := {x | ∀ i, 0 < (terms i).mass x}

theorem metric_eval (terms : ι → Term) (x v : Coord) :
    (metric terms x).eval v = integrand terms x v := by
  simp only [Form.eval, metric, integrand, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype ι] in
theorem convex_wet (terms : ι → Term) : Convex ℝ (wet terms) := by
  intro x hx y hy a b ha hb hab i
  rw [(terms i).mass_combo x y hab]
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [zero_add] at hab
    subst hab
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

/-- Summed perspective support, for positive semidefinite forms at a wet state. -/
theorem integrand_ge {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {x : Coord}
    (hx : x ∈ wet terms) (z : ι → Coord) (v : Coord) :
    ∑ i, (2 * dot ((terms i).form.apply (z i)) v - (terms i).mass x * (terms i).form.eval (z i))
      ≤ integrand terms x v :=
  Finset.sum_le_sum fun i _ => (terms i).support (hS i) (hx i) (z i) v

/-! ## Test vectors -/

/-- The residual `P - 2∑ Sᵢzᵢ` of per-term test vectors. -/
def testResidual (terms : ι → Term) (P : Coord) (z : ι → Coord) : Coord :=
  P - (2 : ℝ) • ∑ i, (terms i).form.apply (z i)

/-- The affine majorant `∑ mᵢ(x) zᵢᵀSᵢzᵢ`. -/
def testValue (terms : ι → Term) (z : ι → Coord) (x : Coord) : ℝ :=
  ∑ i, (terms i).mass x * (terms i).form.eval (z i)

theorem test_bound {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {x : Coord}
    (hx : x ∈ wet terms) (P : Coord) (z : ι → Coord) (v : Coord) :
    dot P v - integrand terms x v ≤ dot (testResidual terms P z) v + testValue terms z x := by
  have h := integrand_ge hS hx z v
  have e : dot (testResidual terms P z) v =
      dot P v - ∑ i, 2 * dot ((terms i).form.apply (z i)) v := by
    rw [testResidual, sub_dot, smul_dot, sum_dot, Finset.mul_sum]
  rw [e, testValue]
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- For positive semidefinite forms, at a wet state with a nonpositive residual every forward
velocity is priced by the affine majorant. -/
theorem test_bound_forward {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {x : Coord} (hx : x ∈ wet terms) {P : Coord} {z : ι → Coord}
    (hw : (testResidual terms P z).1 ≤ 0 ∧ (testResidual terms P z).2 ≤ 0) {v : Coord}
    (hv : v ∈ forward) : dot P v - integrand terms x v ≤ testValue terms z x := by
  have := test_bound hS hx P z v
  have := dot_nonpos hw hv
  linarith

/-- For positive semidefinite forms, at a wet state with zero residual every velocity is priced by
the affine majorant. -/
theorem test_bound_free {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    {x : Coord} (hx : x ∈ wet terms) {P : Coord} {z : ι → Coord}
    (hw : testResidual terms P z = 0) (v : Coord) :
    dot P v - integrand terms x v ≤ testValue terms z x := by
  have := test_bound hS hx P z v
  rw [hw] at this
  simpa [dot] using this

theorem testValue_combo (terms : ι → Term) (z : ι → Coord) (x y : Coord) {a b : ℝ}
    (h : a + b = 1) :
    testValue terms z (a • x + b • y) = a * testValue terms z x + b * testValue terms z y := by
  simp only [testValue, Term.mass_combo _ _ _ h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ## Anchors -/

/-- The test vectors `v̂ / mᵢ(x̂)` of an anchor. -/
def anchorTests (terms : ι → Term) (xh vh : Coord) (i : ι) : Coord :=
  ((terms i).mass xh)⁻¹ • vh

/-- `g = ∑ bᵢ (v̂ᵀSᵢv̂) / mᵢ(x̂)²`. -/
def tangentSlope (terms : ι → Term) (xh vh : Coord) : Coord :=
  ∑ i, ((terms i).form.eval vh / (terms i).mass xh ^ 2) • (terms i).slope

theorem anchor_residual (terms : ι → Term) (P xh vh : Coord) :
    testResidual terms P (anchorTests terms xh vh) = (metric terms xh).residual P vh := by
  have e : ∑ i, (terms i).form.apply (anchorTests terms xh vh i) = (metric terms xh).apply vh := by
    ext <;> simp only [Form.apply, anchorTests, metric, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  rw [testResidual, Form.residual, e]

theorem anchor_value {terms : ι → Term} {xh : Coord} (hxh : ∀ i, (terms i).mass xh ≠ 0)
    (vh x : Coord) :
    testValue terms (anchorTests terms xh vh) x =
      (metric terms xh).eval vh + dot (tangentSlope terms xh vh) (x - xh) := by
  rw [metric_eval, tangentSlope, sum_dot, integrand, ← Finset.sum_add_distrib, testValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := hxh i
  have e : (terms i).mass x = (terms i).mass xh + dot (terms i).slope (x - xh) := by
    simp only [Term.mass, dot_sub]
    ring
  rw [anchorTests, Form.eval_smul, smul_dot, e]
  field_simp

/-- Tangent bound from an anchor, for positive semidefinite forms, at a wet state and a forward
rate. The residual sign is checked at the anchor only; the anchor masses need only be nonzero. -/
theorem tangent_bound {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {xh : Coord}
    (hxh : ∀ i, (terms i).mass xh ≠ 0) {P vh : Coord}
    (hw : ((metric terms xh).residual P vh).1 ≤ 0 ∧ ((metric terms xh).residual P vh).2 ≤ 0)
    {x : Coord} (hx : x ∈ wet terms) {v : Coord} (hv : v ∈ forward) :
    dot P v - integrand terms x v ≤
      (metric terms xh).eval vh + dot (tangentSlope terms xh vh) (x - xh) := by
  rw [← anchor_residual] at hw
  rw [← anchor_value hxh]
  exact test_bound_forward hS hx hw hv

theorem values_nonempty (G : Form) (P : Coord) : (G.values P).Nonempty :=
  ⟨_, 0, ⟨le_rfl, le_rfl⟩, rfl⟩

/-- For positive semidefinite forms and a wet state `x`, `H₊(G(x), P)` lies below the tangent of any
anchor with nonzero masses and nonpositive residual. -/
theorem hplus_le_tangent {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {xh : Coord}
    (hxh : ∀ i, (terms i).mass xh ≠ 0) {P vh : Coord}
    (hw : ((metric terms xh).residual P vh).1 ≤ 0 ∧ ((metric terms xh).residual P vh).2 ≤ 0)
    {x : Coord} (hx : x ∈ wet terms) :
    (metric terms x).hplus P ≤
      (metric terms xh).eval vh + dot (tangentSlope terms xh vh) (x - xh) := by
  refine csSup_le (values_nonempty _ P) ?_
  rintro _ ⟨v, hv, rfl⟩
  change dot P v - (metric terms x).eval v ≤ _
  rw [metric_eval]
  exact tangent_bound hS hxh hw hx hv

/-- Tangent bound at the branch velocity: `H₊(G(x), P) ≤ H₊(G(x̂), P) + g·(x - x̂)` with
`g = ∑ bᵢ (v̂ᵀSᵢv̂)/mᵢ(x̂)²` and `v̂` the velocity maximizing `P·v - vᵀG(x̂)v` over `v ≥ 0`, for
positive semidefinite forms, a wet anchor with `G(x̂)` positive definite and a wet state `x`. -/
theorem hplus_tangent {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) {xh : Coord}
    (hxh : xh ∈ wet terms) (hpd : (metric terms xh).PosDef) {x : Coord} (hx : x ∈ wet terms)
    (P : Coord) :
    (metric terms x).hplus P ≤ (metric terms xh).hplus P +
      dot (tangentSlope terms xh ((metric terms xh).maximizer P)) (x - xh) := by
  rw [Form.hplus_eq_eval hpd]
  exact hplus_le_tangent hS (fun i => (hxh i).ne') (Form.kkt_maximizer hpd P).dual hx

theorem metric_posDef {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    (hsum : (formSum terms).PosDef) {x : Coord} (hx : x ∈ wet terms) :
    (metric terms x).PosDef := by
  refine Form.posDef_of_eval_pos fun v hv => ?_
  have pos := hsum.eval_pos hv
  have e : (formSum terms).eval v = ∑ i, (terms i).form.eval v := by
    simp only [Form.eval, formSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [e] at pos
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (by simpa using pos)
  rw [metric_eval, integrand]
  refine lt_of_lt_of_le (div_pos hi (hx i)) ?_
  exact Finset.single_le_sum (f := fun j => (terms j).form.eval v / (terms j).mass x)
    (fun j _ => div_nonneg ((hS j).eval_nonneg v) (hx j).le) (Finset.mem_univ i)

/-- For positive semidefinite forms, `x ↦ H₊(G(x), P)` is concave on the positive-mass region when
`G` is positive definite throughout it. -/
theorem concaveOn_hplus {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef)
    (hpd : ∀ x ∈ wet terms, (metric terms x).PosDef) (P : Coord) :
    ConcaveOn ℝ (wet terms) fun x => (metric terms x).hplus P := by
  refine ⟨convex_wet terms, fun x hx y hy a b ha hb hab => ?_⟩
  set s := a • x + b • y
  have hs : s ∈ wet terms := convex_wet terms hx hy ha hb hab
  have tx := hplus_tangent hS hs (hpd s hs) hx P
  have ty := hplus_tangent hS hs (hpd s hs) hy P
  set g := tangentSlope terms s ((metric terms s).maximizer P)
  have e : a * dot g (x - s) + b * dot g (y - s) = 0 := by
    simp only [dot_sub, s, dot_add, dot_smul]
    linear_combination (-(a * dot g x) - b * dot g y) * hab
  have hx' := mul_le_mul_of_nonneg_left tx ha
  have hy' := mul_le_mul_of_nonneg_left ty hb
  rw [mul_add] at hx' hy'
  have hsum : a * (metric terms s).hplus P + b * (metric terms s).hplus P =
      (metric terms s).hplus P := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- For positive semidefinite forms, `f` is jointly convex on the positive-mass region times all
velocities. -/
theorem convexOn_integrand {terms : ι → Term} (hS : ∀ i, (terms i).form.PosSemidef) :
    ConvexOn ℝ (wet terms ×ˢ univ) fun p : Coord × Coord => integrand terms p.1 p.2 := by
  refine ⟨(convex_wet terms).prod convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
  set s := a • p + b • q
  have hs : s ∈ wet terms ×ˢ (univ : Set Coord) :=
    ((convex_wet terms).prod convex_univ) hp hq ha hb hab
  let z : ι → Coord := fun i => ((terms i).mass s.1)⁻¹ • s.2
  let A : Coord × Coord → ℝ := fun r => ∑ i,
    (2 * dot ((terms i).form.apply (z i)) r.2 - (terms i).mass r.1 * (terms i).form.eval (z i))
  have below (r : Coord × Coord) (hr : r ∈ wet terms ×ˢ (univ : Set Coord)) :
      A r ≤ integrand terms r.1 r.2 := integrand_ge hS hr.1 z r.2
  have touch : A s = integrand terms s.1 s.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := (hs.1 i).ne'
    have e : dot ((terms i).form.apply (z i)) s.2 =
        ((terms i).mass s.1)⁻¹ * (terms i).form.eval s.2 := by
      simp only [z, Form.apply, dot, Form.eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, Form.eval_smul]
    field_simp
    ring
  have combo : A s = a * A p + b * A q := by
    simp only [A, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Term.mass_combo _ _ _ hab, dot_add, dot_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [smul_eq_mul]
  rw [← touch, combo]
  nlinarith [mul_le_mul_of_nonneg_left (below p hp) ha, mul_le_mul_of_nonneg_left (below q hq) hb]

/-! ## Landed cells -/

theorem Form.posSemidef_of_eval_nonneg {G : Form} (h : ∀ v, 0 ≤ G.eval v) : G.PosSemidef := by
  have h₁ : 0 ≤ G.g₁₁ := by simpa [Form.eval] using h (1, 0)
  have h₂ : 0 ≤ G.g₂₂ := by simpa [Form.eval] using h (0, 1)
  refine ⟨h₁, h₂, ?_⟩
  rcases h₁.eq_or_lt with h0 | h0
  · by_contra hc
    have hne : G.g₁₂ ≠ 0 := by
      intro e
      rw [e, ← h0] at hc
      norm_num at hc
    have := h (-(G.g₂₂ + 1) / (2 * G.g₁₂), 1)
    have e : G.eval (-(G.g₂₂ + 1) / (2 * G.g₁₂), 1) = -1 := by
      simp only [Form.eval, ← h0]
      field_simp
      ring
    linarith
  · have := h (-G.g₁₂, G.g₁₁)
    have e : G.eval (-G.g₁₂, G.g₁₁) = G.g₁₁ * (G.g₁₁ * G.g₂₂ - G.g₁₂ ^ 2) := by
      simp only [Form.eval]
      ring
    rw [e] at this
    nlinarith [(mul_nonneg_iff_of_pos_left h0).1 this]

/-- The perspective term displayed by a landed cell: its form and its affine mass. -/
def cellTerm (K : Cell) : Term :=
  ⟨⟨K.quadratic (1, 0), (K.quadratic (1, 1) - K.quadratic (1, 0) - K.quadratic (0, 1)) / 2,
    K.quadratic (0, 1)⟩, K.initial,
    (-(K.square.side * K.first.net), -(K.square.side * K.second.net))⟩

theorem cellTerm_mass (K : Cell) (x : Coord) : (cellTerm K).mass x = K.mass x := by
  simp only [cellTerm, Term.mass, Cell.mass, Cell.faces, dot,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
  ring

theorem cellTerm_eval (K : Cell) (v : Coord) : (cellTerm K).form.eval v = K.quadratic v := by
  simp only [cellTerm, Form.eval, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

theorem cellTerm_posSemidef (K : Cell) : (cellTerm K).form.PosSemidef :=
  Form.posSemidef_of_eval_nonneg fun v => (cellTerm_eval K v).symm ▸ K.quadratic_nonneg v

/-- The landed action of a cell family is the perspective integrand of its terms. -/
theorem action_eq_integrand (cells : ι → Cell) (x v : Coord) :
    action cells x v = integrand (fun i => cellTerm (cells i)) x v := by
  simp only [action, integrand, cellTerm_eval, cellTerm_mass]

omit [Fintype ι] in
theorem cellTerm_wet (cells : ι → Cell) {x : Coord} :
    x ∈ wet (fun i => cellTerm (cells i)) ↔ ∀ i, 0 < (cells i).mass x := by
  simp only [wet, mem_setOf_eq, cellTerm_mass]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc
