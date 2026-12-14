import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

/-! # The rate-constrained Hamiltonian of a `2 × 2` form

For a symmetric form `G = [[g₁₁, g₁₂], [g₁₂, g₂₂]]` and a covector `P`,
`H₊(G, P) = sup_{v ≥ 0} (P·v - vᵀGv)` and `H(G, P) = sup_v (P·v - vᵀGv)`, both as `sSup`, which
are the suprema when the value sets are bounded above, as for positive definite `G`.

One identity carries every bound: with `w = P - 2Gv̂`,
`P·v - vᵀGv = (P·v̂ - v̂ᵀGv̂) - (v - v̂)ᵀG(v - v̂) + w·(v - v̂)`.
So `v̂ ≥ 0` with `w ≤ 0` and `w·v̂ = 0` maximizes over the cone for positive semidefinite `G`.
For positive definite `G` the four branches zero, axis 1, axis 2 and interior are exhaustive,
each gives such a `v̂` on its closed sign region, and the maximizing velocity is unique; so the
branch values and velocities agree on overlaps.
-/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc

open PotentialLower (Coord dot)

noncomputable section

/-- The symmetric form `[[g₁₁, g₁₂], [g₁₂, g₂₂]]`. -/
structure Form where
  g₁₁ : ℝ
  g₁₂ : ℝ
  g₂₂ : ℝ

/-- Nonnegative rates. -/
def forward : Set Coord := {v | 0 ≤ v.1 ∧ 0 ≤ v.2}

theorem dot_sub (p x y : Coord) : dot p (x - y) = dot p x - dot p y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_comm (p x : Coord) : dot p x = dot x p := by
  simp only [dot]
  ring

theorem dot_nonpos {w v : Coord} (hw : w.1 ≤ 0 ∧ w.2 ≤ 0) (hv : v ∈ forward) : dot w v ≤ 0 := by
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hw.1 hv.1
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hw.2 hv.2
  simp only [dot]
  linarith

namespace Form

/-- `vᵀ G v`. -/
def eval (G : Form) (v : Coord) : ℝ :=
  G.g₁₁ * v.1 ^ 2 + 2 * G.g₁₂ * v.1 * v.2 + G.g₂₂ * v.2 ^ 2

/-- `G v`. -/
def apply (G : Form) (v : Coord) : Coord :=
  (G.g₁₁ * v.1 + G.g₁₂ * v.2, G.g₁₂ * v.1 + G.g₂₂ * v.2)

def det (G : Form) : ℝ := G.g₁₁ * G.g₂₂ - G.g₁₂ ^ 2

/-- Positive definite, by leading principal minors. -/
def PosDef (G : Form) : Prop := 0 < G.g₁₁ ∧ 0 < G.det

/-- Positive semidefinite, by all principal minors. -/
def PosSemidef (G : Form) : Prop := 0 ≤ G.g₁₁ ∧ 0 ≤ G.g₂₂ ∧ G.g₁₂ ^ 2 ≤ G.g₁₁ * G.g₂₂

/-- The dual residual `P - 2Gv` of a candidate velocity. -/
def residual (G : Form) (P v : Coord) : Coord := P - (2 : ℝ) • G.apply v

theorem dot_apply (G : Form) (v : Coord) : dot (G.apply v) v = G.eval v := by
  simp only [dot, apply, eval]
  ring

theorem apply_dot_comm (G : Form) (u v : Coord) : dot (G.apply u) v = dot (G.apply v) u := by
  simp only [dot, apply]
  ring

theorem eval_sub (G : Form) (u v : Coord) :
    G.eval (u - v) = G.eval u - 2 * dot (G.apply v) u + G.eval v := by
  simp only [eval, dot, apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The identity behind every bound in this file. -/
theorem split (G : Form) (P v w : Coord) :
    dot P v - G.eval v =
      (dot P w - G.eval w) - G.eval (v - w) + dot (G.residual P w) (v - w) := by
  simp only [residual, eval, dot, apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem PosDef.g₂₂_pos {G : Form} (h : G.PosDef) : 0 < G.g₂₂ := by
  have h₁ := h.1
  have h₂ := h.2
  unfold det at h₂
  by_contra hc
  nlinarith [sq_nonneg G.g₁₂]

theorem PosDef.posSemidef {G : Form} (h : G.PosDef) : G.PosSemidef := by
  have h₂ := h.2
  unfold det at h₂
  exact ⟨h.1.le, h.g₂₂_pos.le, by linarith⟩

theorem PosSemidef.eval_nonneg {G : Form} (h : G.PosSemidef) (v : Coord) : 0 ≤ G.eval v := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases h₁.eq_or_lt with h₀ | h₀
  · have : G.g₁₂ = 0 := by nlinarith [sq_nonneg G.g₁₂]
    simp only [eval, ← h₀, this]
    nlinarith [sq_nonneg v.2]
  · have e : G.g₁₁ * G.eval v =
        (G.g₁₁ * v.1 + G.g₁₂ * v.2) ^ 2 + (G.g₁₁ * G.g₂₂ - G.g₁₂ ^ 2) * v.2 ^ 2 := by
      simp only [eval]
      ring
    have : 0 ≤ G.g₁₁ * G.eval v := by
      rw [e]
      nlinarith [sq_nonneg (G.g₁₁ * v.1 + G.g₁₂ * v.2), sq_nonneg v.2]
    exact (mul_nonneg_iff_of_pos_left h₀).1 this

theorem PosDef.eval_pos {G : Form} (h : G.PosDef) {v : Coord} (hv : v ≠ 0) : 0 < G.eval v := by
  have h₁ := h.1
  have h₂ := h.2
  unfold det at h₂
  have e : G.g₁₁ * G.eval v =
      (G.g₁₁ * v.1 + G.g₁₂ * v.2) ^ 2 + (G.g₁₁ * G.g₂₂ - G.g₁₂ ^ 2) * v.2 ^ 2 := by
    simp only [eval]
    ring
  have key : 0 < G.g₁₁ * G.eval v := by
    rw [e]
    rcases eq_or_ne v.2 0 with h0 | h0
    · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h0)
      rw [h0]
      have : 0 < (G.g₁₁ * v.1) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (mul_ne_zero h₁.ne' h1)).symm
      nlinarith
    · have : 0 < v.2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h0).symm
      nlinarith [sq_nonneg (G.g₁₁ * v.1 + G.g₁₂ * v.2)]
  exact (mul_pos_iff_of_pos_left h₁).1 key

/-- A form positive away from zero is positive definite. -/
theorem posDef_of_eval_pos {G : Form} (h : ∀ v : Coord, v ≠ 0 → 0 < G.eval v) : G.PosDef := by
  have h₁ : 0 < G.g₁₁ := by
    have := h (1, 0) (by simp)
    simpa [eval] using this
  refine ⟨h₁, ?_⟩
  have hv : ((-G.g₁₂, G.g₁₁) : Coord) ≠ 0 := fun e => h₁.ne' (congrArg Prod.snd e)
  have := h _ hv
  have e : G.eval (-G.g₁₂, G.g₁₁) = G.g₁₁ * G.det := by
    simp only [eval, det]
    ring
  rw [e] at this
  exact (mul_pos_iff_of_pos_left h₁).1 this

/-! ## Values -/

/-- The cone value set `{P·v - vᵀGv | v ≥ 0}`. -/
def values (G : Form) (P : Coord) : Set ℝ := (fun v => dot P v - G.eval v) '' forward

/-- `H₊(G, P) = sup_{v ≥ 0} (P·v - vᵀGv)`, as `sSup`; meaningful when the values are bounded
above, as for positive definite `G`. -/
def hplus (G : Form) (P : Coord) : ℝ := sSup (G.values P)

/-- `H(G, P) = sup_v (P·v - vᵀGv)`, as `sSup`; meaningful for positive definite `G`. -/
def hfull (G : Form) (P : Coord) : ℝ := sSup (range fun v => dot P v - G.eval v)

/-- Karush, Kuhn and Tucker on the cone: `v̂ ≥ 0`, `P - 2Gv̂ ≤ 0`, `(P - 2Gv̂)·v̂ = 0`. -/
structure KKT (G : Form) (P v : Coord) : Prop where
  primal : v ∈ forward
  dual : (G.residual P v).1 ≤ 0 ∧ (G.residual P v).2 ≤ 0
  slack : dot (G.residual P v) v = 0

theorem KKT.isGreatest {G : Form} (hG : G.PosSemidef) {P v : Coord} (h : G.KKT P v) :
    IsGreatest (G.values P) (dot P v - G.eval v) := by
  refine ⟨⟨v, h.primal, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change dot P u - G.eval u ≤ _
  rw [G.split P u v, dot_sub, h.slack]
  have := dot_nonpos h.dual hu
  have := hG.eval_nonneg (u - v)
  linarith

/-- At a KKT point the value is `v̂ᵀGv̂`. -/
theorem KKT.value_eq {G : Form} {P v : Coord} (h : G.KKT P v) :
    dot P v - G.eval v = G.eval v := by
  have s := h.slack
  simp only [residual, dot, apply, eval, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at s ⊢
  linarith

/-! ## The four branches -/

def Zero (P : Coord) : Prop := P.1 ≤ 0 ∧ P.2 ≤ 0
def Axis₁ (G : Form) (P : Coord) : Prop := 0 ≤ P.1 ∧ G.g₁₁ * P.2 - G.g₁₂ * P.1 ≤ 0
def Axis₂ (G : Form) (P : Coord) : Prop := 0 ≤ P.2 ∧ G.g₂₂ * P.1 - G.g₁₂ * P.2 ≤ 0
def Interior (G : Form) (P : Coord) : Prop :=
  0 ≤ G.g₂₂ * P.1 - G.g₁₂ * P.2 ∧ 0 ≤ G.g₁₁ * P.2 - G.g₁₂ * P.1

def axis₁Vel (G : Form) (P : Coord) : Coord := (P.1 / (2 * G.g₁₁), 0)
def axis₂Vel (G : Form) (P : Coord) : Coord := (0, P.2 / (2 * G.g₂₂))

/-- `G⁻¹P/2`. -/
def interiorVel (G : Form) (P : Coord) : Coord :=
  ((G.g₂₂ * P.1 - G.g₁₂ * P.2) / (2 * G.det), (G.g₁₁ * P.2 - G.g₁₂ * P.1) / (2 * G.det))

/-- `Pᵀ G⁻¹ P / 4`. -/
def interiorValue (G : Form) (P : Coord) : ℝ :=
  (G.g₂₂ * P.1 ^ 2 - 2 * G.g₁₂ * P.1 * P.2 + G.g₁₁ * P.2 ^ 2) / (4 * G.det)

theorem residual_zero (G : Form) (P : Coord) : G.residual P 0 = P := by
  ext <;> simp [residual, apply]

theorem kkt_zero {G : Form} {P : Coord} (h : Zero P) : G.KKT P 0 := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_⟩ <;> rw [residual_zero]
  · exact h
  · simp [dot]

theorem kkt_axis₁ {G : Form} (hG : G.PosDef) {P : Coord} (h : Axis₁ G P) :
    G.KKT P (axis₁Vel G P) := by
  have h₁ := hG.1
  refine ⟨⟨div_nonneg h.1 (by positivity), le_rfl⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [residual, apply, dot, axis₁Vel, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · field_simp
    linarith
  · have e : P.2 - 2 * (G.g₁₂ * (P.1 / (2 * G.g₁₁)) + G.g₂₂ * 0) =
        (G.g₁₁ * P.2 - G.g₁₂ * P.1) / G.g₁₁ := by
      field_simp
      ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg h.2 h₁.le
  · field_simp
    ring

theorem kkt_axis₂ {G : Form} (hG : G.PosDef) {P : Coord} (h : Axis₂ G P) :
    G.KKT P (axis₂Vel G P) := by
  have h₂ := hG.g₂₂_pos
  refine ⟨⟨le_rfl, div_nonneg h.1 (by positivity)⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [residual, apply, dot, axis₂Vel, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · have e : P.1 - 2 * (G.g₁₁ * 0 + G.g₁₂ * (P.2 / (2 * G.g₂₂))) =
        (G.g₂₂ * P.1 - G.g₁₂ * P.2) / G.g₂₂ := by
      field_simp
      ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg h.2 h₂.le
  · field_simp
    linarith
  · field_simp
    ring

/-- For positive definite `G` the interior velocity leaves zero residual whatever the signs of
`P`. -/
theorem residual_interiorVel {G : Form} (hG : G.PosDef) (P : Coord) :
    G.residual P (interiorVel G P) = 0 := by
  set D := G.det with hD
  have hd : D ≠ 0 := hG.2.ne'
  simp only [residual, apply, interiorVel, ← hD]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] <;> field_simp <;> simp only [hD, det] <;> ring

theorem kkt_interior {G : Form} (hG : G.PosDef) {P : Coord} (h : Interior G P) :
    G.KKT P (interiorVel G P) := by
  have hd := hG.2
  rw [show G.KKT P (interiorVel G P) ↔ _ from Iff.rfl]
  refine ⟨⟨div_nonneg h.1 (by positivity), div_nonneg h.2 (by positivity)⟩, ?_, ?_⟩ <;>
    rw [residual_interiorVel hG]
  · exact ⟨le_rfl, le_rfl⟩
  · simp [dot]

theorem value_axis₁ {G : Form} (hG : G.PosDef) (P : Coord) :
    dot P (axis₁Vel G P) - G.eval (axis₁Vel G P) = P.1 ^ 2 / (4 * G.g₁₁) := by
  have := hG.1.ne'
  simp only [dot, eval, axis₁Vel]
  field_simp
  ring

theorem value_axis₂ {G : Form} (hG : G.PosDef) (P : Coord) :
    dot P (axis₂Vel G P) - G.eval (axis₂Vel G P) = P.2 ^ 2 / (4 * G.g₂₂) := by
  have := hG.g₂₂_pos.ne'
  simp only [dot, eval, axis₂Vel]
  field_simp
  ring

theorem value_interior {G : Form} (hG : G.PosDef) (P : Coord) :
    dot P (interiorVel G P) - G.eval (interiorVel G P) = interiorValue G P := by
  set D := G.det with hD
  have hd : D ≠ 0 := hG.2.ne'
  simp only [dot, eval, interiorVel, interiorValue, ← hD]
  field_simp
  simp only [hD, det]
  ring

/-- For positive definite `G` the branch table is exhaustive. -/
theorem branch_cases {G : Form} (hG : G.PosDef) (P : Coord) :
    Zero P ∨ Axis₁ G P ∨ Axis₂ G P ∨ Interior G P := by
  have hd := hG.2
  unfold det at hd
  by_cases hI : Interior G P
  · exact Or.inr (Or.inr (Or.inr hI))
  by_cases hX : Axis₁ G P
  · exact Or.inr (Or.inl hX)
  by_cases hY : Axis₂ G P
  · exact Or.inr (Or.inr (Or.inl hY))
  left
  simp only [Interior, Axis₁, Axis₂, not_and_or, not_le] at hI hX hY
  constructor
  · -- `P₁ > 0` forces `A > 0`, `B < 0` and `P₂ < 0`, hence `g₁₂² > g₁₁ g₂₂`.
    by_contra hp
    rw [not_le] at hp
    have hA := hX.resolve_left (not_lt.2 hp.le)
    have hB := hI.resolve_right (not_lt.2 hA.le)
    have hq := hY.resolve_right (not_lt.2 hB.le)
    have x₁ : 0 < G.g₁₁ * -P.2 := mul_pos hG.1 (neg_pos.2 hq)
    have x₂ : 0 < G.g₂₂ * P.1 := mul_pos hG.g₂₂_pos hp
    have y₁ : G.g₁₁ * -P.2 < -G.g₁₂ * P.1 := by linarith
    have y₂ : G.g₂₂ * P.1 < -G.g₁₂ * -P.2 := by linarith
    nlinarith [mul_lt_mul'' y₁ y₂ x₁.le x₂.le, mul_pos hp (neg_pos.2 hq)]
  · by_contra hp
    rw [not_le] at hp
    have hB := hY.resolve_left (not_lt.2 hp.le)
    have hA := hI.resolve_left (not_lt.2 hB.le)
    have hq := hX.resolve_right (not_lt.2 hA.le)
    have x₁ : 0 < G.g₂₂ * -P.1 := mul_pos hG.g₂₂_pos (neg_pos.2 hq)
    have x₂ : 0 < G.g₁₁ * P.2 := mul_pos hG.1 hp
    have y₁ : G.g₂₂ * -P.1 < -G.g₁₂ * P.2 := by linarith
    have y₂ : G.g₁₁ * P.2 < -G.g₁₂ * -P.1 := by linarith
    nlinarith [mul_lt_mul'' y₁ y₂ x₁.le x₂.le, mul_pos hp (neg_pos.2 hq)]

/-- The branch velocity, chosen through the branch table; for positive definite `G` it is the
maximizing velocity (`kkt_maximizer`, `maximizer_unique`). -/
def maximizer (G : Form) (P : Coord) : Coord := by
  classical
  exact if Zero P then 0 else if Axis₁ G P then axis₁Vel G P
    else if Axis₂ G P then axis₂Vel G P else interiorVel G P

theorem kkt_maximizer {G : Form} (hG : G.PosDef) (P : Coord) : G.KKT P (G.maximizer P) := by
  classical
  unfold maximizer
  split_ifs with h₀ h₁ h₂
  · exact kkt_zero h₀
  · exact kkt_axis₁ hG h₁
  · exact kkt_axis₂ hG h₂
  · have := branch_cases hG P
    exact kkt_interior hG (by tauto)

theorem isGreatest_maximizer {G : Form} (hG : G.PosDef) (P : Coord) :
    IsGreatest (G.values P) (dot P (G.maximizer P) - G.eval (G.maximizer P)) :=
  (kkt_maximizer hG P).isGreatest hG.posSemidef

theorem hplus_eq {G : Form} (hG : G.PosDef) (P : Coord) :
    G.hplus P = dot P (G.maximizer P) - G.eval (G.maximizer P) :=
  (isGreatest_maximizer hG P).csSup_eq

/-- For positive definite `G`, `H₊ = v̂ᵀGv̂` at the branch velocity. -/
theorem hplus_eq_eval {G : Form} (hG : G.PosDef) (P : Coord) :
    G.hplus P = G.eval (G.maximizer P) := by
  rw [hplus_eq hG, (kkt_maximizer hG P).value_eq]

theorem hplus_of_kkt {G : Form} (hG : G.PosSemidef) {P v : Coord} (h : G.KKT P v) :
    G.hplus P = dot P v - G.eval v :=
  (h.isGreatest hG).csSup_eq

theorem hplus_zero {G : Form} (hG : G.PosDef) {P : Coord} (h : Zero P) : G.hplus P = 0 := by
  rw [hplus_of_kkt hG.posSemidef (kkt_zero h)]
  simp [dot, eval]

theorem hplus_axis₁ {G : Form} (hG : G.PosDef) {P : Coord} (h : Axis₁ G P) :
    G.hplus P = P.1 ^ 2 / (4 * G.g₁₁) := by
  rw [hplus_of_kkt hG.posSemidef (kkt_axis₁ hG h), value_axis₁ hG]

theorem hplus_axis₂ {G : Form} (hG : G.PosDef) {P : Coord} (h : Axis₂ G P) :
    G.hplus P = P.2 ^ 2 / (4 * G.g₂₂) := by
  rw [hplus_of_kkt hG.posSemidef (kkt_axis₂ hG h), value_axis₂ hG]

theorem hplus_interior {G : Form} (hG : G.PosDef) {P : Coord} (h : Interior G P) :
    G.hplus P = interiorValue G P := by
  rw [hplus_of_kkt hG.posSemidef (kkt_interior hG h), value_interior hG]

/-- For positive definite `G`, a velocity `v ≥ 0` attaining `H₊` is the branch velocity. -/
theorem maximizer_unique {G : Form} (hG : G.PosDef) {P v : Coord} (hv : v ∈ forward)
    (hmax : dot P v - G.eval v = G.hplus P) : v = G.maximizer P := by
  have k := kkt_maximizer hG P
  have e := G.split P v (G.maximizer P)
  rw [dot_sub, k.slack, hmax, hplus_eq hG] at e
  have hn := dot_nonpos k.dual hv
  by_contra hne
  have := hG.eval_pos (sub_ne_zero.2 hne)
  linarith

/-- For positive definite `G`, two velocities satisfying the cone conditions coincide and give one
value; in particular overlapping branches agree. -/
theorem branch_agree {G : Form} (hG : G.PosDef) {P v w : Coord} (hv : G.KKT P v)
    (hw : G.KKT P w) : v = w ∧ dot P v - G.eval v = dot P w - G.eval w := by
  have ev := hplus_of_kkt hG.posSemidef hv
  have ew := hplus_of_kkt hG.posSemidef hw
  have uv := maximizer_unique hG hv.primal ev.symm
  have uw := maximizer_unique hG hw.primal ew.symm
  exact ⟨uv.trans uw.symm, ev.symm.trans ew⟩

theorem bddAbove_values {G : Form} (hG : G.PosDef) (P : Coord) : BddAbove (G.values P) :=
  ⟨_, (isGreatest_maximizer hG P).2⟩

/-- Fenchel inequality on the cone, for positive definite `G`. -/
theorem fenchel {G : Form} (hG : G.PosDef) (P : Coord) {v : Coord} (hv : v ∈ forward) :
    dot P v - G.eval v ≤ G.hplus P :=
  le_csSup (bddAbove_values hG P) ⟨v, hv, rfl⟩

/-- For positive definite `G`, `H = PᵀG⁻¹P/4`, attained at `G⁻¹P/2` over all velocities. -/
theorem isGreatest_full {G : Form} (hG : G.PosDef) (P : Coord) :
    IsGreatest (range fun v => dot P v - G.eval v) (interiorValue G P) := by
  refine ⟨⟨interiorVel G P, value_interior hG P⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  change dot P u - G.eval u ≤ _
  rw [G.split P u (interiorVel G P), residual_interiorVel hG, value_interior hG]
  have := hG.posSemidef.eval_nonneg (u - interiorVel G P)
  simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  linarith

theorem hfull_eq {G : Form} (hG : G.PosDef) (P : Coord) : G.hfull P = interiorValue G P :=
  (isGreatest_full hG P).csSup_eq

/-- `H₊ ≤ H` for positive definite `G`. -/
theorem hplus_le_hfull {G : Form} (hG : G.PosDef) (P : Coord) : G.hplus P ≤ G.hfull P := by
  rw [hplus_eq hG, hfull_eq hG]
  exact (isGreatest_full hG P).2 ⟨_, rfl⟩

end Form

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc
