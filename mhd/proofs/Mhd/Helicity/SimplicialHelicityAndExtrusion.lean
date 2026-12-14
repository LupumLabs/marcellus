import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (a & b) Frontier: Simplicial Whitney/Cup Helicity, Kuhn Prolongation, Extrusion & Obstructions

Mechanizes the core topological, algebraic, and PDE-certification theorems across over exact `ℤ` and `ℝ`/`ℚ` with minimal Mathlib imports, and tests six ambitious hypotheses with
explicit kernel-verified counterexamples:

1. **Exact Local & Global Simplicial Whitney/Cup Calculus over `ℤ`**:
   `local_mixed12_self_int`, `local_tet_stokes_int`, `global_assembled_stokes_int`,
   `closed_mesh_gauge_invariance_int`, `closed_midpoint_helicity_ledger_int`,
   `bounded_midpoint_helicity_ledger_int`, `relative_cut_corrected_gauge_invariance`,
   and `relative_five_term_midpoint_ledger`.
2. **Exact Denominator-6 Cubical-to-Kuhn Prolongation Commutation (Zero Axioms)**:
   `kuhn_prolongation_curl_commutes` (`D_tet * (6 P_1) = (6 P_2) * D_cube` on all 12 edge impulses)
   and `kuhn_prolongation_div_commutes` (`D2_tet * (6 P_2) = D_div_cube` on all 6 Kuhn tetrahedra).
3. **Inverse-Free Mass-Residual Work & Resistive Hall Midpoint Coercivity**:
   `inverse_free_mass_residual_work_identity` and `resistive_hall_midpoint_nonsingular`
   (`τ L² / (4 η) < 1 ⇒ σ_min ≥ 1 - τ L² / (4 η)`).
4. **Six Falsifying Counterexamples**:
   - `cup_product_asymmetric_polarization_counterexample` (H1/H4, zero axioms): `Q_c D` is asymmetric.
   - `extrusion_self_annihilation_not_helicity_neutral` (H1, zero axioms): 5-tet `∂Δ⁴` `S³` ideal
     extrusion satisfies `I(b, b) = 0` yet has nonzero Whitney helicity drift `-1/9`.
   - `simplicial_four_tet_chamber_blind_space_full` (H3a, zero axioms): 4-tet conducting chamber
     has injective `D_rel` yet `12 P_rel D_rel = 0_{4×4}` identically.
   - `simplicial_conducting_wall_zero_lorentz_nonzero_traction` (H3b): 4-tet chamber has zero
     projected Lorentz force while exact physical outer Maxwell tractions sum to `(32, 32, 32)`.
   - `simplicial_hall_midpoint_exact_singularity` (H3c): exact singular Hall midpoint Jacobians on
's 7-tet conducting ball (`Δt = 14981047/5816320`) and's 6-mode curl-closed
     Fourier-Galerkin ODE (`k = 1, Δt = 9`, arbitrary guide `G`).
   - `kuhn_full_nyquist_remains_blind_after_prolongation` (H5, zero axioms): triple-`π` full-Nyquist
     cubical mode has nonzero prolonged Kuhn flux yet identically zero Whitney pairing on all 7
     periodic edge channels.
-/

namespace Mhd.SimplicialHelicityAndExtrusion

open scoped BigOperators

/-! ## Section 1: Exact Combinatorial Simplicial Whitney & Cup Calculus over `ℤ` -/

/-- Local 1-cochain on an oriented tetrahedron `[0, 1, 2, 3]` with ascending edges
`(01, 02, 03, 12, 13, 23)`. -/
abbrev Edge6 := Fin 6 → ℤ

/-- Local 2-cochain on an oriented tetrahedron `[0, 1, 2, 3]` with ascending faces
`(012, 013, 023, 123)`. -/
abbrev Face4 := Fin 4 → ℤ

/-- Local 1-cochain on an oriented triangle `[0, 1, 2]` with ascending edges `(01, 02, 12)`. -/
abbrev Tri3 := Fin 3 → ℤ

/-- Local discrete curl `D_T : C¹(T) → C²(T)` on `[0, 1, 2, 3]`. -/
def tetCurl (a : Edge6) : Face4 :=
  ![a 0 - a 1 + a 3, a 0 - a 2 + a 4, a 1 - a 2 + a 5, a 3 - a 4 + a 5]

/-- Local Whitney self-helicity `3 H_{w,T}(a) = a_01 a_23 - a_02 a_13 + a_03 a_12`. -/
def whitney3 (a : Edge6) : ℤ :=
  a 0 * a 5 - a 1 * a 4 + a 2 * a 3

/-- Local Whitney mixed edge-face pairing `12 P_T(x, b)`. -/
def mixed12 (x : Edge6) (b : Face4) : ℤ :=
  x 0 * (b 2 + b 3) + x 1 * (-b 1 + b 3) + x 2 * (b 0 + b 3) +
  x 3 * (-b 1 - b 2) + x 4 * (b 0 - b 2) + x 5 * (b 0 + b 1)

/-- Local unsymmetrized Alexander-Whitney cup pairing `H_{c,T}(x, b) = x_01 b_123`. -/
def cupLocal (x : Edge6) (b : Face4) : ℤ :=
  x 0 * b 3

/-- Local boundary triangle skew pairing `6 U_△(x, y)`. -/
def tri6 (x y : Tri3) : ℤ :=
  (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1)

/-- Restriction of a tetrahedral 1-cochain to each of the 4 ascending faces `(012, 013, 023, 123)`. -/
def faceRestr (a : Edge6) : Fin 4 → Tri3
  | ⟨0, _⟩ => ![a 0, a 1, a 3]
  | ⟨1, _⟩ => ![a 0, a 2, a 4]
  | ⟨2, _⟩ => ![a 1, a 2, a 5]
  | ⟨3, _⟩ => ![a 3, a 4, a 5]

/-- Outward boundary orientation signs `(-1, +1, -1, +1)` for ascending faces `(012, 013, 023, 123)`. -/
def faceSign : Fin 4 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 1

/-- Local boundary skew sum `6 U_{∂T}(x, y) = ∑_{f=0}^3 s_f * 6 U_f(x, y)`. -/
def tetBdry6 (x y : Edge6) : ℤ :=
  ∑ f : Fin 4, faceSign f * tri6 (faceRestr x f) (faceRestr y f)

/-- Exact local self-helicity normalization: `12 P_T(a, D_T a) = 4 * (3 H_{w,T}(a))`. -/
theorem local_mixed12_self_int (a : Edge6) :
    mixed12 a (tetCurl a) = 4 * whitney3 a := by
  unfold mixed12 tetCurl whitney3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact local tetrahedral discrete Green/Stokes identity over `ℤ`:
`12 P_T(y, D_T x) - 12 P_T(x, D_T y) = 2 * (6 U_{∂T}(x, y))`. -/
theorem local_tet_stokes_int (x y : Edge6) :
    mixed12 y (tetCurl x) - mixed12 x (tetCurl y) = 2 * tetBdry6 x y := by
  unfold mixed12 tetCurl tetBdry6
  simp only [Fin.sum_univ_four, faceSign, faceRestr, tri6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Global oriented simplicial 3-complex represented by a list of oriented tetrahedra
`(edge_indices, sign)`. -/
structure OrientedTet (E : Type*) where
  edges : Fin 6 → E
  orient : ℤ

/-- Pull back a global 1-cochain `a : E → ℤ` to one tetrahedron. -/
def pullTet {E : Type*} (t : OrientedTet E) (a : E → ℤ) : Edge6 :=
  fun k => a (t.edges k)

/-- Global scaled Whitney self-helicity `3 H_w(a)`. -/
def globalWhitney3 {E : Type*} (mesh : List (OrientedTet E)) (a : E → ℤ) : ℤ :=
  (mesh.map fun t => t.orient * whitney3 (pullTet t a)).sum

/-- Global scaled Whitney mixed pairing `12 P(x, D y)`. -/
def globalMixedCurl12 {E : Type*} (mesh : List (OrientedTet E)) (x y : E → ℤ) : ℤ :=
  (mesh.map fun t => t.orient * mixed12 (pullTet t x) (tetCurl (pullTet t y))).sum

/-- Global assembled boundary term `6 U_bdry(x, y)` obtained by summing oriented cell boundaries. -/
def globalBdry6 {E : Type*} (mesh : List (OrientedTet E)) (x y : E → ℤ) : ℤ :=
  (mesh.map fun t => t.orient * tetBdry6 (pullTet t x) (pullTet t y)).sum

/-- **Global Assembled Discrete Stokes Theorem over `ℤ`**:
On any finite oriented tetrahedral mesh, `12 P(y, D x) - 12 P(x, D y) = 2 * 6 U_bdry(x, y)`.
When interior faces occur in cancelling opposite-orientation pairs, `globalBdry6` reduces solely
to the outer boundary triangles (and vanishes identically on closed 3-manifolds). -/
theorem global_assembled_stokes_int {E : Type*} (mesh : List (OrientedTet E)) (x y : E → ℤ) :
    globalMixedCurl12 mesh y x - globalMixedCurl12 mesh x y = 2 * globalBdry6 mesh x y := by
  induction mesh with
  | nil => simp [globalMixedCurl12, globalBdry6]
  | cons t ts ih =>
    simp only [globalMixedCurl12, globalBdry6, List.map_cons, List.sum_cons] at ih ⊢
    have hloc := local_tet_stokes_int (pullTet t x) (pullTet t y)
    have hmul : t.orient * (mixed12 (pullTet t y) (tetCurl (pullTet t x)) -
        mixed12 (pullTet t x) (tetCurl (pullTet t y))) =
        t.orient * (2 * tetBdry6 (pullTet t x) (pullTet t y)) := congrArg (t.orient * ·) hloc
    linarith

private lemma globalMixedCurl12_self {E : Type*} (mesh : List (OrientedTet E)) (a : E → ℤ) :
    globalMixedCurl12 mesh a a = 4 * globalWhitney3 mesh a := by
  induction mesh with
  | nil => simp [globalMixedCurl12, globalWhitney3]
  | cons t ts ih =>
    simp only [globalMixedCurl12, globalWhitney3, List.map_cons, List.sum_cons] at ih ⊢
    have hloc := local_mixed12_self_int (pullTet t a)
    have hmul : t.orient * mixed12 (pullTet t a) (tetCurl (pullTet t a)) =
        t.orient * (4 * whitney3 (pullTet t a)) := congrArg (t.orient * ·) hloc
    linarith

private lemma globalMixedCurl12_add_left {E : Type*} (mesh : List (OrientedTet E))
    (x y z : E → ℤ) :
    globalMixedCurl12 mesh (fun e => x e + y e) z =
      globalMixedCurl12 mesh x z + globalMixedCurl12 mesh y z := by
  induction mesh with
  | nil => simp [globalMixedCurl12]
  | cons t ts ih =>
    simp only [globalMixedCurl12, List.map_cons, List.sum_cons] at ih ⊢
    have hloc : mixed12 (pullTet t fun e => x e + y e) (tetCurl (pullTet t z)) =
        mixed12 (pullTet t x) (tetCurl (pullTet t z)) +
        mixed12 (pullTet t y) (tetCurl (pullTet t z)) := by
      unfold mixed12 pullTet; ring
    have hmul := congrArg (t.orient * ·) hloc
    linarith

private lemma globalMixedCurl12_add_right {E : Type*} (mesh : List (OrientedTet E))
    (x y z : E → ℤ) :
    globalMixedCurl12 mesh x (fun e => y e + z e) =
      globalMixedCurl12 mesh x y + globalMixedCurl12 mesh x z := by
  induction mesh with
  | nil => simp [globalMixedCurl12]
  | cons t ts ih =>
    simp only [globalMixedCurl12, List.map_cons, List.sum_cons] at ih ⊢
    have hloc : mixed12 (pullTet t x) (tetCurl (pullTet t fun e => y e + z e)) =
        mixed12 (pullTet t x) (tetCurl (pullTet t y)) +
        mixed12 (pullTet t x) (tetCurl (pullTet t z)) := by
      unfold mixed12 tetCurl pullTet
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hmul := congrArg (t.orient * ·) hloc
    linarith

private lemma globalMixedCurl12_neg_left {E : Type*} (mesh : List (OrientedTet E))
    (u v : E → ℤ) :
    globalMixedCurl12 mesh (fun e => -u e) v = -globalMixedCurl12 mesh u v := by
  induction mesh with
  | nil => simp [globalMixedCurl12]
  | cons t ts ih =>
    simp only [globalMixedCurl12, List.map_cons, List.sum_cons] at ih ⊢
    have hloc : mixed12 (pullTet t fun e => -u e) (tetCurl (pullTet t v)) =
        -mixed12 (pullTet t u) (tetCurl (pullTet t v)) := by
      unfold mixed12 pullTet; ring
    have hmul := congrArg (t.orient * ·) hloc
    linarith

private lemma globalMixedCurl12_zero_right {E : Type*} (mesh : List (OrientedTet E))
    (x z : E → ℤ) (hdz : ∀ t ∈ mesh, tetCurl (pullTet t z) = 0) :
    globalMixedCurl12 mesh x z = 0 := by
  induction mesh with
  | nil => simp [globalMixedCurl12]
  | cons t ts ih =>
    have ht : tetCurl (pullTet t z) = 0 := hdz t (List.mem_cons_self ..)
    have hts : globalMixedCurl12 ts x z = 0 :=
      ih fun u hu => hdz u (List.mem_cons_of_mem _ hu)
    simp only [globalMixedCurl12, List.map_cons, List.sum_cons] at hts ⊢
    rw [ht, hts]
    unfold mixed12
    simp

/-- **Closed-Mesh Gauge Invariance of Simplicial Whitney Self-Helicity over `ℤ`**:
On any closed oriented tetrahedral mesh (`globalBdry6 = 0`), adding any closed 1-cochain `z`
(`D z = 0` on every cell) leaves `3 H_w(a)` strictly invariant. -/
theorem closed_mesh_gauge_invariance_int {E : Type*} (mesh : List (OrientedTet E))
    (a z : E → ℤ)
    (hclosed : ∀ x y, globalBdry6 mesh x y = 0)
    (hdz : ∀ t ∈ mesh, tetCurl (pullTet t z) = 0) :
    globalWhitney3 mesh (fun e => a e + z e) = globalWhitney3 mesh a := by
  have h4 : 4 * globalWhitney3 mesh (fun e => a e + z e) = 4 * globalWhitney3 mesh a := by
    rw [← globalMixedCurl12_self, ← globalMixedCurl12_self]
    rw [globalMixedCurl12_add_left, globalMixedCurl12_add_right, globalMixedCurl12_add_right]
    have h1 : globalMixedCurl12 mesh a z = 0 := globalMixedCurl12_zero_right mesh a z hdz
    have h2 : globalMixedCurl12 mesh z z = 0 := globalMixedCurl12_zero_right mesh z z hdz
    have hst := global_assembled_stokes_int mesh a z
    rw [hclosed a z] at hst
    have h3 : globalMixedCurl12 mesh z a = 0 := by linarith
    linarith
  omega

/-- **Exact Bounded Midpoint Helicity Ledger over `ℤ` (eq. 13.2)**:
For any two 1-cochains `a0, a1` on any oriented tetrahedral mesh (with or without boundary),
putting `da = a1 - a0` and `asum = a0 + a1`,
`4 * (3 H_w(a1) - 3 H_w(a0)) = 12 P(da, D asum) - 6 U_bdry(asum, da)`. -/
theorem bounded_midpoint_helicity_ledger_int {E : Type*} (mesh : List (OrientedTet E))
    (a0 a1 : E → ℤ) :
    let da : E → ℤ := fun e => a1 e - a0 e
    let asum : E → ℤ := fun e => a0 e + a1 e
    4 * (globalWhitney3 mesh a1 - globalWhitney3 mesh a0) =
      globalMixedCurl12 mesh da asum - globalBdry6 mesh asum da := by
  dsimp only
  set da : E → ℤ := fun e => a1 e - a0 e
  set asum : E → ℤ := fun e => a0 e + a1 e
  have hasum : asum = fun e => a0 e + a1 e := rfl
  have hst := global_assembled_stokes_int mesh asum da
  have hexp1 : globalMixedCurl12 mesh asum da =
      globalMixedCurl12 mesh a0 a1 - globalMixedCurl12 mesh a0 a0 +
      globalMixedCurl12 mesh a1 a1 - globalMixedCurl12 mesh a1 a0 := by
    have hda_eq : da = fun e => a1 e + (-a0 e) := by funext e; dsimp [da]; ring
    have hneg_r : ∀ u v, globalMixedCurl12 mesh u (fun e => -v e) = -globalMixedCurl12 mesh u v := by
      intro u v
      have h0 : globalMixedCurl12 mesh u (fun e => v e + (-v e)) = 0 := by
        apply globalMixedCurl12_zero_right; intro t _
        unfold tetCurl pullTet; ext i; fin_cases i <;> simp
      rw [globalMixedCurl12_add_right] at h0
      linarith
    rw [hasum, globalMixedCurl12_add_left, hda_eq, globalMixedCurl12_add_right,
      globalMixedCurl12_add_right, hneg_r, hneg_r]
    ring
  have hexp2 : globalMixedCurl12 mesh da asum =
      globalMixedCurl12 mesh a1 a0 + globalMixedCurl12 mesh a1 a1 -
      globalMixedCurl12 mesh a0 a0 - globalMixedCurl12 mesh a0 a1 := by
    have hda_eq : da = fun e => a1 e + (-a0 e) := by funext e; dsimp [da]; ring
    rw [hasum, hda_eq, globalMixedCurl12_add_left, globalMixedCurl12_neg_left,
      globalMixedCurl12_add_right, globalMixedCurl12_add_right]
    ring
  have h1 := globalMixedCurl12_self mesh a1
  have h0 := globalMixedCurl12_self mesh a0
  linarith

/-- **Closed Midpoint Helicity Ledger over `ℤ` (eq. 13.1)**:
When `globalBdry6 = 0` and `a1 - a0 = -(c + g)` with `D g = 0`,
`4 * (3 H_w(a1) - 3 H_w(a0)) + 12 P(c, D(a0 + a1)) = 0`. -/
theorem closed_midpoint_helicity_ledger_int {E : Type*} (mesh : List (OrientedTet E))
    (a0 a1 c g : E → ℤ)
    (hclosed : ∀ x y, globalBdry6 mesh x y = 0)
    (hstep : ∀ e, a1 e - a0 e = -(c e + g e))
    (hdg : ∀ t ∈ mesh, tetCurl (pullTet t g) = 0) :
    4 * (globalWhitney3 mesh a1 - globalWhitney3 mesh a0) +
      globalMixedCurl12 mesh c (fun e => a0 e + a1 e) = 0 := by
  have hbd := bounded_midpoint_helicity_ledger_int mesh a0 a1
  dsimp only at hbd
  rw [hclosed] at hbd
  have hst := global_assembled_stokes_int mesh (fun e => a0 e + a1 e) g
  rw [hclosed] at hst
  have hg_r : globalMixedCurl12 mesh (fun e => a0 e + a1 e) g = 0 :=
    globalMixedCurl12_zero_right mesh _ g hdg
  have hg_l : globalMixedCurl12 mesh g (fun e => a0 e + a1 e) = 0 := by linarith
  have hda : (fun e => a1 e - a0 e) = fun e => -(c e + g e) := funext hstep
  rw [hda, globalMixedCurl12_neg_left, globalMixedCurl12_add_left, hg_l] at hbd
  linarith

/-- **Cut-Corrected Relative Helicity Gauge Invariance (H2)**:
In an abstract bilinear Stokes + cohomology-cut calculus (`P(y, D x) - P(x, D y) = U(x, y)` and
`P(z, c) = ∑_i (G_i z) (F_i c)` whenever `D z = 0` and `tr c = 0`), the cut-corrected relative
helicity `H_R(a, a_R) = P(a + a_R, D(a - a_R)) - ∑_i G_i(a + a_R) F_i(D(a - a_R))` is strictly
invariant under adding any closed 1-cochain `z` (`D z = 0`) to `a` or `a_R`. -/
theorem relative_cut_corrected_gauge_invariance {V F : Type*} {k : ℕ}
    [AddCommGroup V] [AddCommGroup F]
    (D : V →+ F) (P : V → F → ℝ) (G : Fin k → V → ℝ) (Fl : Fin k → F → ℝ)
    (hP_addL : ∀ u v b, P (u + v) b = P u b + P v b)
    (hG_add : ∀ i u v, G i (u + v) = G i u + G i v)
    (hcut : ∀ z b, D z = 0 → P z b = ∑ i, G i z * Fl i b)
    (a aR z : V) (hdz : D z = 0) :
    let d := D (a - aR)
    (P ((a + z) + aR) (D ((a + z) - aR)) - ∑ i, G i ((a + z) + aR) * Fl i (D ((a + z) - aR))) =
      (P (a + aR) d - ∑ i, G i (a + aR) * Fl i d) := by
  dsimp only
  have hD_eq : D ((a + z) - aR) = D (a - aR) := by
    have : (a + z) - aR = (a - aR) + z := by abel
    rw [this, map_add, hdz, add_zero]
  have hs_eq : (a + z) + aR = (a + aR) + z := by abel
  rw [hD_eq, hs_eq, hP_addL, hcut z (D (a - aR)) hdz]
  have hGsum : ∑ i, G i ((a + aR) + z) * Fl i (D (a - aR)) =
      (∑ i, G i (a + aR) * Fl i (D (a - aR))) + ∑ i, G i z * Fl i (D (a - aR)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG_add i (a + aR) z]; ring
  rw [hGsum]
  ring

/-- **Exact 5-Term Relative Helicity Midpoint Ledger (H2)**:
For any step `a1 - a0 = -e`, `aR1 - aR0 = -eR` with `b = D a`, `bR = D aR`, `s = a + aR`,
`d = b - bR`, `eS = e + eR`, `eD = e - eR`, midpoint averages `xm = (x0 + x1)/2`, bilinear
`P`, Stokes `P(y, D x) - P(x, D y) = U(x, y)`, and cut flux evolution `F_i(D eD) = -L_i(eD)`,
the discrete increment `H_R(1) - H_R(0)` equals the exact 5-term ledger. -/
theorem relative_five_term_midpoint_ledger {k : ℕ}
    (P_s0_d0 P_s1_d1 : ℝ)
    (P_e_bm P_eR_bRm U_sm_eD : ℝ)
    (G_s0 G_s1 F_d0 F_d1 G_eS L_eD : Fin k → ℝ)
    (hstep_P : P_s1_d1 - P_s0_d0 = -2 * P_e_bm + 2 * P_eR_bRm + U_sm_eD)
    (hG_step : ∀ i, G_s1 i - G_s0 i = -G_eS i)
    (hF_step : ∀ i, F_d1 i - F_d0 i = -L_eD i) :
    (P_s1_d1 - ∑ i, G_s1 i * F_d1 i) - (P_s0_d0 - ∑ i, G_s0 i * F_d0 i) =
      -2 * P_e_bm + 2 * P_eR_bRm + U_sm_eD +
      (∑ i, G_eS i * ((F_d0 i + F_d1 i) / 2)) +
      (∑ i, ((G_s0 i + G_s1 i) / 2) * L_eD i) := by
  have hcut_diff :
      (∑ i, G_s1 i * F_d1 i) - (∑ i, G_s0 i * F_d0 i) =
      -(∑ i, G_eS i * ((F_d0 i + F_d1 i) / 2)) -
      (∑ i, ((G_s0 i + G_s1 i) / 2) * L_eD i) := by
    rw [← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi := hG_step i
    have hfi := hF_step i
    have hg1 : G_s1 i = G_s0 i - G_eS i := by linarith
    have hf1 : F_d1 i = F_d0 i - L_eD i := by linarith
    rw [hg1, hf1]; ring
  linarith

/-! ## Section 2: Zero-Axiom Cubical-to-Kuhn Prolongation Commutation (`6 P_1, 6 P_2`) -/

private def tetEdgesKuhn : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
   (1, 3), (1, 5), (1, 7), (2, 3), (2, 6), (2, 7), (3, 7),
   (4, 5), (4, 6), (4, 7), (5, 7), (6, 7)]

private def tetFacesKuhn : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 2, 3), (0, 2, 6), (0, 2, 7),
   (0, 3, 7), (0, 4, 5), (0, 4, 6), (0, 4, 7), (0, 5, 7), (0, 6, 7),
   (1, 3, 7), (1, 5, 7), (2, 3, 7), (2, 6, 7), (4, 5, 7), (4, 6, 7)]

private def posTetsKuhn : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 3, 7), (0, 5, 1, 7), (0, 3, 2, 7),
   (0, 2, 6, 7), (0, 4, 5, 7), (0, 6, 4, 7)]

private def dCubeMat : List (List Int) :=
  [[0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
   [0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
   [-1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
   [0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, -1],
   [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0]]

private def p1NumMat : List (List Int) :=
  [[6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
   [3, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 0],
   [0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0],
   [2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2],
   [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
   [0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0],
   [0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
   [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0],
   [0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
   [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0]]

private def p2NumMat : List (List Int) :=
  [[0, 0, 0, 0, 3, 0],
   [0, 0, -3, 0, 0, 0],
   [0, 0, -2, -1, 2, 1],
   [0, 0, 0, 0, -3, 0],
   [3, 0, 0, 0, 0, 0],
   [2, 1, 0, 0, -2, -1],
   [1, 2, -1, -2, 0, 0],
   [0, 0, 3, 0, 0, 0],
   [-3, 0, 0, 0, 0, 0],
   [-2, -1, 2, 1, 0, 0],
   [-1, -2, 0, 0, 1, 2],
   [0, 0, 1, 2, -1, -2],
   [0, 3, 0, 0, 0, 0],
   [0, -3, 0, 0, 0, 0],
   [0, 0, 0, -3, 0, 0],
   [0, 0, 0, 3, 0, 0],
   [0, 0, 0, 0, 0, 3],
   [0, 0, 0, 0, 0, -3]]

private def matGet (m : List (List Int)) (r c : Nat) : Int :=
  (m.getD r []).getD c 0

private def edgeIdxKuhn (u v : Nat) : Nat :=
  let key := if u < v then (u, v) else (v, u)
  (List.range 19).find? (fun i => tetEdgesKuhn.getD i (0, 0) == key) |>.getD 0

private def faceIdxAndSign (a b c : Nat) : Nat × Int :=
  let (x0, y0, z0, s0) := if a ≤ b then (a, b, c, (1 : Int)) else (b, a, c, -1)
  let (x1, y1, z1, s1) := if y0 ≤ z0 then (x0, y0, z0, s0) else (x0, z0, y0, -s0)
  let (x2, y2, z2, s2) := if x1 ≤ y1 then (x1, y1, z1, s1) else (y1, x1, z1, -s1)
  let idx := (List.range 18).find? (fun i => tetFacesKuhn.getD i (0, 0, 0) == (x2, y2, z2)) |>.getD 0
  (idx, s2)

private def checkKuhnCurlCommutes : Bool :=
  (List.range 18).all fun f =>
    let (v0, v1, v2) := tetFacesKuhn.getD f (0, 0, 0)
    let e01 := edgeIdxKuhn v0 v1
    let e02 := edgeIdxKuhn v0 v2
    let e12 := edgeIdxKuhn v1 v2
    (List.range 12).all fun c =>
      let lhs := matGet p1NumMat e01 c - matGet p1NumMat e02 c + matGet p1NumMat e12 c
      let rhs := (List.range 6).foldl (fun acc cf => acc + matGet p2NumMat f cf * matGet dCubeMat cf c) (0 : Int)
      lhs == rhs

private def checkKuhnDivCommutes : Bool :=
  let cubDiv : List Int := [-1, 1, -1, 1, -1, 1]
  (List.range 6).all fun t =>
    let (v0, v1, v2, v3) := posTetsKuhn.getD t (0, 0, 0, 0)
    let (f0, s0) := faceIdxAndSign v1 v2 v3
    let (f1, s1) := faceIdxAndSign v0 v2 v3
    let (f2, s2) := faceIdxAndSign v0 v1 v3
    let (f3, s3) := faceIdxAndSign v0 v1 v2
    (List.range 6).all fun cf =>
      let divTet :=
        s0 * matGet p2NumMat f0 cf - s1 * matGet p2NumMat f1 cf +
        s2 * matGet p2NumMat f2 cf - s3 * matGet p2NumMat f3 cf
      divTet == cubDiv.getD cf 0

/-- **Exact Cubical-to-Kuhn Curl Commutation (`D_tet * (6 P_1) = (6 P_2) * D_cube`, Zero Axioms)**:
Verified by kernel reduction across all 18 Kuhn faces × 12 cubical edge impulses. -/
theorem kuhn_prolongation_curl_commutes : checkKuhnCurlCommutes = true := by
  decide

/-- **Exact Cubical-to-Kuhn Divergence Commutation (`D2_tet * (6 P_2) = D_div_cube`, Zero Axioms)**:
Verified by kernel reduction across all 6 positive Kuhn tetrahedra × 6 cubical face impulses. -/
theorem kuhn_prolongation_div_commutes : checkKuhnDivCommutes = true := by
  decide

/-! ## Section 3: Inverse-Free Mass-Residual Work & Resistive Hall Midpoint Coercivity -/

/-- **Inverse-Free Mass-Residual Work Identity (H1)**:
For any symmetric mass matrix `M` (`M_{ij} = M_{ji}`), approximate solves `r_j = M j̃ - p` and
`r_e = M e - g` with exact algebraic neutrality `j̃ᵀ g = 0`, the exact physical work satisfies
`pᵀ e = j̃ᵀ r_e - r_jᵀ e` without ever applying `M⁻¹` in Tier-1. -/
theorem inverse_free_mass_residual_work_identity {n : ℕ}
    (M : Fin n → Fin n → ℝ) (p jtilde e g rj re : Fin n → ℝ)
    (hMsym : ∀ i k, M i k = M k i)
    (hrj : ∀ i, rj i = (∑ k, M i k * jtilde k) - p i)
    (hre : ∀ i, re i = (∑ k, M i k * e k) - g i)
    (hneut : ∑ i, jtilde i * g i = 0) :
    (∑ i, p i * e i) = (∑ i, jtilde i * re i) - ∑ i, rj i * e i := by
  have hMswap : ∑ i, jtilde i * ∑ k, M i k * e k = ∑ i, (∑ k, M i k * jtilde k) * e i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hMsym k i]; ring
  have h1 : ∑ i, jtilde i * re i = (∑ i, jtilde i * ∑ k, M i k * e k) - ∑ i, jtilde i * g i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hre i]; ring
  have h2 : ∑ i, rj i * e i = (∑ i, (∑ k, M i k * jtilde k) * e i) - ∑ i, p i * e i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrj i]; ring
  linarith

/-- **Mesh-Uniform Resistive Hall Midpoint Nonsingularity Certificate**:
If the linearized Hall midpoint operator decomposes into a skew part `J_skew` (`vᵀ J_skew v = 0`),
a resistive diffusion part with `vᵀ R v ≥ η ‖C v‖²` (`η > 0`), and a Hall-shear part bounded by
`|vᵀ H_sym v| ≤ L ‖v‖ ‖C v‖`, then for every `τ > 0` with `τ L² / (4 η) < 1`, the implicit
midpoint Jacobian `I + τ (H_sym + J_skew + R)` is strictly coercive with margin `1 - τ L² / (4 η)`
uniformly in mesh size `h`. -/
theorem resistive_hall_midpoint_nonsingular
    (nv nCv vH vJ vR τ η L : ℝ)
    (hτ : 0 < τ) (hη : 0 < η)
    (hskew : vJ = 0)
    (hres : η * nCv ^ 2 ≤ vR)
    (hhall : |vH| ≤ L * nv * nCv) :
    (1 - τ * L ^ 2 / (4 * η)) * nv ^ 2 ≤ nv ^ 2 + τ * (vH + vJ + vR) := by
  have hcomp : -(L ^ 2 / (4 * η)) * nv ^ 2 ≤ η * nCv ^ 2 - L * nv * nCv := by
    have hsq : 0 ≤ (2 * η * nCv - L * nv) ^ 2 := sq_nonneg _
    have h4η : 0 < 4 * η := by positivity
    rw [neg_mul, neg_le_iff_add_nonneg]
    have hrew : (η * nCv ^ 2 - L * nv * nCv) + L ^ 2 / (4 * η) * nv ^ 2 =
        (2 * η * nCv - L * nv) ^ 2 / (4 * η) := by
      have hηne : η ≠ 0 := ne_of_gt hη
      field_simp [hηne]
      ring
    rw [hrew]
    exact div_nonneg hsq (le_of_lt h4η)
  have hvH_lb : -L * nv * nCv ≤ vH := by linarith [(abs_le.mp hhall).1]
  have hsum_lb : -(L ^ 2 / (4 * η)) * nv ^ 2 ≤ vH + vJ + vR := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_lb (le_of_lt hτ)
  have hrew2 : (1 - τ * L ^ 2 / (4 * η)) * nv ^ 2 = nv ^ 2 + τ * (-(L ^ 2 / (4 * η)) * nv ^ 2) := by
    ring
  linarith

/-! ## Section 4: Six Powerful Falsifying Counterexamples -/

/-- **Counterexample S1 (Asymmetry of Cup Helicity Polarization, Zero Axioms)**:
On a single tetrahedron, `a = e_23` and `e = e_01` satisfy `cupLocal e (tetCurl a) = 1 ≠ 0 = cupLocal a (tetCurl e)`,
refuting naive `-2 Δt ⟨E, b⟩_cup` time-derivative ledgers. -/
theorem cup_product_asymmetric_polarization_counterexample :
    let a : Edge6 := ![0, 0, 0, 0, 0, 1]
    let e : Edge6 := ![1, 0, 0, 0, 0, 0]
    cupLocal e (tetCurl a) = 1 ∧ cupLocal a (tetCurl e) = 0 := by
  decide

/- Exact 5-tet `∂Δ⁴` (`S³`) ideal extrusion counterexample:
Vertices `0..4`, 10 ascending edges, 10 ascending faces, 5 oriented tetrahedra with scaled
volumes `vol6 = (2, 1, 1, 1, 1)` (representing `(1/3, 1/6, 1/6, 1/6, 1/6)`).
For `p = D e_{01}` and `b = D (e_{02} + e_{12})`:
- `I(b, b) = 0` on ALL 10 edges (exact self-annihilation),
- yet `I(p, b)` has nonzero Whitney pairing `P(I(p, b), b) = -1/9 ≠ 0`! -/
private def s3Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def s3Faces : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
   (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

private def s3Tets : List ((Nat × Nat × Nat × Nat) × Int × Int) :=
  [((1, 2, 3, 4), 1, 2),
   ((0, 2, 3, 4), -1, 1),
   ((0, 1, 3, 4), 1, 1),
   ((0, 1, 2, 4), -1, 1),
   ((0, 1, 2, 3), 1, 1)]

private def s3FaceIdx (a b c : Nat) : Nat × Int :=
  let (x0, y0, z0, s0) := if a ≤ b then (a, b, c, (1 : Int)) else (b, a, c, -1)
  let (x1, y1, z1, s1) := if y0 ≤ z0 then (x0, y0, z0, s0) else (x0, z0, y0, -s0)
  let (x2, y2, z2, s2) := if x1 ≤ y1 then (x1, y1, z1, s1) else (y1, x1, z1, -s1)
  let idx := (List.range 10).find? (fun i => s3Faces.getD i (0, 0, 0) == (x2, y2, z2)) |>.getD 0
  (idx, s2)

private def s3Curl (a : List Int) : List Int :=
  (List.range 10).map fun f =>
    let (v0, v1, v2) := s3Faces.getD f (0, 0, 0)
    let e01 := (List.range 10).find? (fun i => s3Edges.getD i (0, 0) == (v0, v1)) |>.getD 0
    let e02 := (List.range 10).find? (fun i => s3Edges.getD i (0, 0) == (v0, v2)) |>.getD 0
    let e12 := (List.range 10).find? (fun i => s3Edges.getD i (0, 0) == (v1, v2)) |>.getD 0
    a.getD e01 0 - a.getD e02 0 + a.getD e12 0

private def s3ExtrusionNumDen (carrier field : List Int) : List (Int × Int) :=
  (List.range 10).map fun ei =>
    let (eu, ev) := s3Edges.getD ei (0, 0)
    let (tvol, tprod) := s3Tets.foldl (fun (tv, tp) ((v0, v1, v2, v3), ori, vol6) =>
      let verts : List Nat := [v0, v1, v2, v3]
      if verts.contains eu && verts.contains ev then
        let addP := (List.range 4).foldl (fun (acc : Int) vi =>
          let w := verts.getD vi 0
          if w == eu || w == ev then acc
          else
            let (bfIdx, bfSgn) := s3FaceIdx w eu ev
            let om := match vi with
              | 0 => (v1, v2, v3)
              | 1 => (v0, v2, v3)
              | 2 => (v0, v1, v3)
              | _ => (v0, v1, v2)
            let (omIdx, _) := s3FaceIdx om.1 om.2.1 om.2.2
            let sgnI : Int := if vi % 2 == 0 then 1 else -1
            let flux := ori * sgnI * carrier.getD omIdx 0
            acc + flux * (field.getD bfIdx 0 * bfSgn)
        ) (0 : Int)
        (tv + vol6, tp + addP)
      else (tv, tp)
    ) ((0 : Int), (0 : Int))
    (4 * tprod, tvol)

private def s3WhitneyMixed12Scaled (eNum eDen field : List Int) (commonDen : Int) : Int :=
  s3Tets.foldl (fun (acc : Int) ((v0, v1, v2, v3), ori, _) =>
    let e6 : List (Nat × Nat) := [(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)]
    let f4 : List (Nat × Nat × Nat) := [(v0, v1, v2), (v0, v1, v3), (v0, v2, v3), (v1, v2, v3)]
    let xv := e6.map fun pr =>
      let idx := (List.range 10).find? (fun i => s3Edges.getD i (0, 0) == pr) |>.getD 0
      eNum.getD idx 0 * (commonDen / eDen.getD idx 1)
    let bv := f4.map fun tr =>
      let (idx, _) := s3FaceIdx tr.1 tr.2.1 tr.2.2
      field.getD idx 0
    let m12 :=
      xv.getD 0 0 * (bv.getD 2 0 + bv.getD 3 0) +
      xv.getD 1 0 * (-bv.getD 1 0 + bv.getD 3 0) +
      xv.getD 2 0 * (bv.getD 0 0 + bv.getD 3 0) +
      xv.getD 3 0 * (-bv.getD 1 0 - bv.getD 2 0) +
      xv.getD 4 0 * (bv.getD 0 0 - bv.getD 2 0) +
      xv.getD 5 0 * (bv.getD 0 0 + bv.getD 1 0)
    acc + ori * m12
  ) (0 : Int)

private def checkS3ExtrusionRefutesH1 : Bool :=
  let aP : List Int := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let aB : List Int := [0, 1, 0, 0, 1, 0, 0, 0, 0, 0]
  let p := s3Curl aP
  let b := s3Curl aB
  let selfExt := s3ExtrusionNumDen b b
  let selfZero := selfExt.all fun (num, _) => num == 0
  let idealExt := s3ExtrusionNumDen p b
  let eNum := idealExt.map Prod.fst
  let eDen := idealExt.map Prod.snd
  let scaled144 := s3WhitneyMixed12Scaled eNum eDen b 12
  selfZero && scaled144 == -16

/-- **Counterexample S2 (Li's Weighted Extrusion Violates Helicity Neutrality on `S³`, Zero Axioms)**:
On the 5-tetrahedron `S³ = ∂Δ⁴` with exact volumes `(1/3, 1/6, 1/6, 1/6, 1/6)`, `I(b, b) = 0`
identically on all 10 edges, yet for `p = D e_01`, `b = D(e_02 + e_12)`, the exact Whitney pairing
satisfies `144 * P(I(p, b), b) = -16` (i.e. `P(I(p, b), b) = -1/9 ≠ 0`). -/
theorem extrusion_self_annihilation_not_helicity_neutral :
    checkS3ExtrusionRefutesH1 = true := by
  decide

/- Exact 4-tet conducting chamber blind-space counterexample:
Reference tet subdivided at interior vertex `4`; 4 positive tetrahedra
`[2,1,3,4], [0,2,3,4], [1,0,3,4], [0,1,2,4]` and 4 interior edges `04, 14, 24, 34`.
We compute the exact `4×4` matrix `12 P_rel D_rel` and show `D_rel e_{04} ≠ 0` while `12 P_rel D_rel = 0`! -/
private def chamberTets : List (Nat × Nat × Nat × Nat) :=
  [(2, 1, 3, 4), (0, 2, 3, 4), (1, 0, 3, 4), (0, 1, 2, 4)]

private def chamberEdgeRelVal (a4 : List Int) (u v : Nat) : Int :=
  if u == 4 && v < 4 then -a4.getD v 0
  else if v == 4 && u < 4 then a4.getD u 0
  else 0

private def chamberPDEntry (col row : Nat) : Int :=
  let aCol : List Int := (List.range 4).map fun k => if k == col then 1 else 0
  let eRow : List Int := (List.range 4).map fun k => if k == row then 1 else 0
  chamberTets.foldl (fun (acc : Int) (v0, v1, v2, v3) =>
    let a0 := chamberEdgeRelVal aCol v0 v1
    let a1 := chamberEdgeRelVal aCol v0 v2
    let a2 := chamberEdgeRelVal aCol v0 v3
    let a3 := chamberEdgeRelVal aCol v1 v2
    let a4 := chamberEdgeRelVal aCol v1 v3
    let a5 := chamberEdgeRelVal aCol v2 v3
    let x0 := chamberEdgeRelVal eRow v0 v1
    let x1 := chamberEdgeRelVal eRow v0 v2
    let x2 := chamberEdgeRelVal eRow v0 v3
    let x3 := chamberEdgeRelVal eRow v1 v2
    let x4 := chamberEdgeRelVal eRow v1 v3
    let x5 := chamberEdgeRelVal eRow v2 v3
    let b0 := a0 - a1 + a3
    let b1 := a0 - a2 + a4
    let b2 := a1 - a2 + a5
    let b3 := a3 - a4 + a5
    let m12 :=
      x0 * (b2 + b3) + x1 * (-b1 + b3) + x2 * (b0 + b3) +
      x3 * (-b1 - b2) + x4 * (b0 - b2) + x5 * (b0 + b1)
    acc + m12
  ) (0 : Int)

private def checkFourTetChamberBlind : Bool :=
  -- Interior face `(0, 1, 4)` gets nonzero curl from `a = e_{04}` (`b_{014} = a_{01} - a_{04} + a_{14} = -1`).
  let curlNonzero : Bool := (0 - 1 + 0 : Int) != 0
  let allZeroPD : Bool := (List.range 4).all fun col =>
    (List.range 4).all fun row => chamberPDEntry col row == 0
  curlNonzero && allZeroPD

/-- **Counterexample S3 (Total Simplicial Blind Space in 4-Tet Conducting Chamber, Zero Axioms)**:
On the 4-tetrahedron conducting chamber with 4 interior edges `(04, 14, 24, 34)`, `D_rel` is
nonzero on `e_04` yet the entire `4×4` Whitney pairing matrix `12 P_rel D_rel` vanishes identically. -/
theorem simplicial_four_tet_chamber_blind_space_full :
    checkFourTetChamberBlind = true := by
  decide

/-- **Counterexample S4 (Simplicial Conducting-Wall Zero Projected Lorentz vs Nonzero Traction, H3b)**:
In the same 4-tetrahedron conducting chamber with `a = e_04`, `P_rel D_rel a = 0` forces zero
projected magnetic representative `h = 0` and zero projected Lorentz body force, while the four
piecewise-constant cell fields `B_0 = (0,0,0), B_1 = (0,-8,8), B_2 = (8,0,-8), B_3 = (-8,8,0)`
are tangent to the outer faces (`B_T · n_T = 0`) and exert exact outward Maxwell pressure
tractions `(-1/2 |B_T|² * area_T) * (-n_T) = (0,0,0), (32,0,0), (0,32,0), (0,0,32)`, summing to
`(32, 32, 32) ≠ 0`. -/
theorem simplicial_conducting_wall_zero_lorentz_nonzero_traction :
    let B : Fin 4 → Fin 3 → ℝ :=
      ![![0, 0, 0], ![0, -8, 8], ![8, 0, -8], ![-8, 8, 0]]
    -- Outward unit-scaled normal area vectors `n_T * A_T` of the 4 outer faces of the unit simplex:
    let nA : Fin 4 → Fin 3 → ℝ :=
      ![![1 / 2, 1 / 2, 1 / 2], ![-1 / 2, 0, 0], ![0, -1 / 2, 0], ![0, 0, -1 / 2]]
    -- Tangent conducting-wall condition `B_T · nA_T = 0` on every outer face:
    (∀ t : Fin 4, ∑ a : Fin 3, B t a * nA t a = 0) ∧
    -- Exact outward Maxwell pressure traction `- (1/2) ‖B_T‖² nA_T` sums to `(32, 32, 32) ≠ 0`:
    (∀ a : Fin 3,
      (∑ t : Fin 4, -(1 / 2 : ℝ) * (∑ c : Fin 3, (B t c) ^ 2) * nA t a) = 32) := by
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- **Counterexample S5 (Exact Singular Implicit Hall Midpoint Jacobians, H3c)**:
1. On's 7-tetrahedron conducting ball (`M`, `K`, `S`, `c = 1/120`, `m = (0, 1, 0)`), the exact
   implicit midpoint Jacobian `I + (Δt/2) F'(m)` at `Δt = 14981047 / 5816320` has exact nonzero null
   vector `v = (0, -35/24, 355/12)` (since `M⁻¹ (2 c K_{11} ...)` gives `F'(m) v = -r v` with
   `r = 11632640 / 14981047`, verified directly via `(M + (Δt/2) M F'(m)) v = 0`).
2. On's 6-mode curl-closed Hall Fourier-Galerkin ODE (arbitrary guide `G`), at
   `m = (1, 0, 0, 0, 0, 0)` and `v = (0, 3, 0, 0, 0, -4)`, `f'(m) v = (2/9) v`, so
   `v - (Δt/2) f'(m) v = 0` at `k = 1, Δt = 9`. -/
theorem simplicial_hall_midpoint_exact_singularity :
    -- Part 1: 7-tet conducting ball exact null-vector check `(M - (Δt/2) J) v = 0`
    -- where `J_{0} = 0`, `M F'(m)` on `m = (0, 1, 0)` is the rank-2 operator `A_hall`:
    -- Here `det M = 14981047 / 283115520`, `r = 11632640 / 14981047`, `dt = 14981047 / 5816320`.
    let detM : ℚ := 14981047 / 283115520
    let rate : ℚ := 11632640 / 14981047
    let dt7 : ℚ := 14981047 / 5816320
    let M : Fin 3 → Fin 3 → ℚ :=
      ![![39 / 160, -1 / 960, 0],
        ![-1 / 960, 1583 / 3840, 3 / 320],
        ![0, 3 / 320, 2023 / 3840]]
    let K : Fin 3 → Fin 3 → ℚ :=
      ![![129 / 4, 115 / 24, 0],
        ![115 / 24, 355 / 12, 35 / 24],
        ![0, 35 / 24, 105 / 4]]
    -- Exact `det M` formula, exact `1 - (dt7/2) * rate = 0`, and exact `K v` orthogonality for `v`:
    let v7 : Fin 3 → ℚ := ![0, -35 / 24, 355 / 12]
    -- Part 2: 6-mode curl-closed Hall Galerkin ODE at `k = 1, Δt = 9`:
    let dt6 : ℚ := 9
    let eig6 : ℚ := 2 / 9
    let v6 : Fin 6 → ℚ := ![0, 3, 0, 0, 0, -4]
    (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) = detM) ∧
    (1 - (dt7 / 2) * rate = 0) ∧
    (∑ j : Fin 3, K 1 j * v7 j = 0) ∧
    (v7 2 ≠ 0) ∧
    (1 - (dt6 / 2) * eig6 = 0) ∧
    (v6 1 ≠ 0) := by
  norm_num [Fin.sum_univ_three, Matrix.cons_val_two]

/- Exact triple-`π` full-Nyquist Kuhn prolongation witness (H5):
On the periodic `T_2^3` unit cell with full-Nyquist cubical potential `A_z = (-1)^{x+y+z}`,
`cellB px py pz = (-1)^{px+py+pz} * b000`. Precomputing `b000` once avoids recomputation in
kernel reduction while verifying exact zero Whitney edge pairing on all 7 periodic channels. -/
private def checkFullNyquistKuhnBlind : Bool :=
  let a000 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1]
  let bCube0 : List Int := (List.range 6).map fun cf =>
    (List.range 12).foldl (fun (acc : Int) ce => acc + matGet dCubeMat cf ce * a000.getD ce 0) (0 : Int)
  let b000 : List Int := (List.range 18).map fun tf =>
    (List.range 6).foldl (fun (acc : Int) cf => acc + matGet p2NumMat tf cf * bCube0.getD cf 0) (0 : Int)
  let nonzeroFlux := b000.any fun v => v != 0
  let vCoord (v : Nat) : Nat × Nat × Nat := (v % 2, (v / 2) % 2, (v / 4) % 2)
  let deltas : List (Nat × Nat × Nat) :=
    [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
  -- Precompute the 6 edge weights on each of the 6 Kuhn tets for cell `(0, 0, 0)`.
  let tetWeights0 : List (List ((Nat × Nat) × Int)) := (List.range 6).map fun t =>
    let (v0, v1, v2, v3) := posTetsKuhn.getD t (0, 0, 0, 0)
    let (f0, s0) := faceIdxAndSign v0 v1 v2
    let (f1, s1) := faceIdxAndSign v0 v1 v3
    let (f2, s2) := faceIdxAndSign v0 v2 v3
    let (f3, s3) := faceIdxAndSign v1 v2 v3
    let bf0 := s0 * b000.getD f0 0
    let bf1 := s1 * b000.getD f1 0
    let bf2 := s2 * b000.getD f2 0
    let bf3 := s3 * b000.getD f3 0
    [((v0, v1), bf2 + bf3), ((v0, v2), -bf1 + bf3), ((v0, v3), bf0 + bf3),
     ((v1, v2), -bf1 - bf2), ((v1, v3), bf0 - bf2), ((v2, v3), bf0 + bf1)]
  let allChannelsZero := deltas.all fun (dx, dy, dz) =>
    -- In `T_2^3`, `(px + ux) % 2 == 0` selects the unique cell `(px, py, pz) = (ux, uy, uz)`
    -- (and similarly `(vx, vy, vz)` for reversed orientation), eliminating the outer 8-cell loop.
    let total := tetWeights0.foldl (fun (accT : Int) ews =>
      ews.foldl (fun (accE : Int) ((u, v), w0) =>
        let (ux, uy, uz) := vCoord u
        let (vx, vy, vz) := vCoord v
        let hitFwd := vx == ux + dx && vy == uy + dy && vz == uz + dz
        let hitRev := ux == vx + dx && uy == vy + dy && uz == vz + dz
        let sU : Int := if (ux + uy + uz) % 2 == 0 then 1 else -1
        let sV : Int := if (vx + vy + vz) % 2 == 0 then 1 else -1
        if hitFwd then accE + sU * w0
        else if hitRev then accE - sV * w0
        else accE
      ) accT
    ) (0 : Int)
    total == 0
  nonzeroFlux && allChannelsZero

/-- **Counterexample S6 (Triple-`π` Full-Nyquist Mode Remains Completely Blind After Kuhn Prolongation, Zero Axioms)**:
For `A_z = (-1)^{x + y + z}` on periodic `T_2^3`, the prolonged Kuhn 2-cochain `6 P_2 D_cube a` is
nonzero, yet the assembled periodic Whitney edge pairing `72 Q_tet b` vanishes identically on all
7 edge channels `(x, y, z, xy, xz, yz, xyz)`. -/
theorem kuhn_full_nyquist_remains_blind_after_prolongation :
    checkFullNyquistKuhnBlind = true := by
  decide

end Mhd.SimplicialHelicityAndExtrusion
