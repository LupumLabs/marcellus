import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Competing-Hypotheses Formalization for Solenoidal Periodic Fourier-Hilbert Constants,
# Strain/Hessian Contractions, and Codimension-1 Pressure Traces (Lean 4)

Formalizes and refutes six sharp competing hypotheses underlying elementary,
proof-assistant-mechanizable 3D periodic Navier-Stokes functional constants on
`T_1^3`, paired with the positive algebraic and spectral soundness bridges:

1. **H1 (Solenoidal Wiener Non-Reduction & Non-Cubic Shell Obstruction vs. Cubic-Orbit `2/3`):**
   - Refutation 1 (`solenoidal_wiener_nonreduction`): 6-mode real solenoidal field on
     `{+-e1, +-e2, +-e3}` attains the exact unrestricted Wiener ratio `36 / 6 = 6 > 4`.
   - Refutation 2 (`noncubic_shell_refutes_two_thirds`): 4-mode non-cubic set `{+-e1, +-e2}`
     with direction `e3` attains squared projection sum `4 > 8 / 3`.
   - Positive bridges (`cubic_orbit_solenoidal_two_thirds`,
     `cubic_distinct_orbit_solenoidal_two_thirds`): on the 48-element signed-permutation
     group action `O_h` on `(a, b, c)` (counting each distinct orbit vector with uniform
     stabilizer multiplicity `48 / |O|`) and on the deduplicated distinct orbit `O`,
     `sum_{k in O} (|e|^2 |k|^2 - (e . k)^2) = (2/3) * |O| * |k|^2 * |e|^2` for every
     direction `e in R^3` (yielding `4` on the 6-mode shell of `(1, 0, 0)`).

2. **H2 (Refutation of `C_2^2 / 2` Pressure Conflation vs. Exact Strain Determinant & `Y`-Tensor):**
   - Refutation (`c2_sq_half_pressure_conflation_refuted`): explicit 4-mode real solenoidal
     full-plane witness achieves `|J_p| / r_2^2 = 1 / (3 (2 pi)^4) > (1/2) (20784 / 2^20)^2`,
     refuting reuse of strain-tightened `C_2` inside quadratic pressure bounds.
   - Positive bridge 1 (`traceless_strain_det_and_cube_sharp`): exact 3x3 traceless symmetric
     identity `|S^2 - (1/3)|S|_F^2 I|_F^2 = (1/6)|S|_F^4`, `tr(S^3) = 3 det(S)`, and sharp
     `(tr(S^3))^2 <= (1/6)|S|_F^6` attained at `diag(2, -1, -1)`.
   - Positive bridge 2 (`hessian_y_tensor_isometry`): exact 27-component pointwise `Y`-tensor
     identity `|Y|_F^2 = 4 |H|_F^2 - |d|^2` and `(d otimes S) : Y = d^T S d + 2 (d otimes S) : H`
     for every solenoidal symmetric Hessian `H` and traceless symmetric `S`.

3. **H3 (Cubic-Lattice 5D Strain Anisotropy vs. `SO(3)`-Isotropic `1/5` Fallacy):**
   - Refutation (`fundamental_shell_strain_anisotropy`): on `{+-e1, +-e2, +-e3}` (`S_4 = 6`),
     off-diagonal unit strain attains Gram value `2 = S_4 / 3` (`5/3`x larger than `6/5`),
     while diagonal unit strain attains `0`.
   - Positive bridges (`cubic_orbit_5d_strain_gram_decomposition`,
     `cubic_distinct_orbit_5d_strain_gram_decomposition`): exact orthogonal decomposition
     over both the 48-element `O_h` group-action sum (with uniform stabilizer multiplicity
     `48 / |O|`) and the deduplicated distinct orbit `O`:
     `sum_{k in O} (|k|^2 |E k|^2 - (k^T E k)^2) = |O| * (q4 * |E_diag|_F^2 + (p4 / 3) * |E_off|_F^2)`.

4. **H4 (Cubical Trapezoid `2/9` Corner Deficit & Asymmetric Triad Truncation vs. Exact Bridges):**
   - Refutation 1 (`cubical_trapezoid_corner_deficit`): at `n = 1`, exact shell sum `89/9`
     exceeds the 6-face trapezoid `87/9` by exactly `2/9`.
   - Positive bridge (`discrete_fourier_triad_skew_symmetry`): exact finite-sum Fourier triad
     skew-symmetry `b(a, b, c) = -b(a, c, b)` for every finite solenoidal `a` (`h . a_h = 0`),
     with zero physical-space integration by parts.

5. **H5 (Pressure Sign/Gauge Slip & Subcritical `s < 1/2` Blowup vs. Secular Eigenvalue Theorem):**
   - Refutation (`pressure_sign_gauge_and_subcritical_blowup`): explicit 4-mode solenoidal
     Hermitian witness `h5SignWitness4` with derived Fourier pressure trace
     `J_p = bulk_mean - plane_avg = 1 - 2 = -1`, paired with the explicit `2 N`-mode solenoidal
     Hermitian Fourier packet `h5Packet` whose derived Fourier pressure trace satisfies
     `J_p = -(N - 1)/2` while `||w_N||_{H^s}^2` grows at most as `O(N^{2s})`, refuting any
     uniform `|J_p| <= C ||w||_{H^s}^2` bound for EVERY real Sobolev exponent `s < 1/2`.
   - Positive bridge (`transverse_fiber_secular_eigenvalue_bound`): exact finite secular bound
     `(sum sqrt(b_i) x_i)^2 - sum b_i x_i^2 <= lambda * sum x_i^2` whenever
     `sum b_i / (lambda + b_i) <= 1`, with exact attainment.

6. **H6 (Positive Symmetric Schur-Test & `2 x 2` Block-Operator Majorant):**
   - Positive bridge 1 (`symmetric_schur_test_bound`): exact weighted AM-GM proof of the
     signless symmetric Schur test `sum_{i,j} K_{ij} x_i x_j <= lambda * sum_i x_i^2`.
   - Positive bridge 2 (`two_by_two_block_operator_majorant`): exact top-eigenvalue majorant
     `a u^2 + 2 c u v + d v^2 <= ((a + d + sqrt((a - d)^2 + 4 c^2)) / 2) * (u^2 + v^2)`.
-/

namespace Navier.FourierHilbertHypotheses

/-! ## H1: Solenoidal Wiener Non-Reduction & Non-Cubic Obstruction vs. Cubic-Orbit `2/3` -/

/-- Refutation 1 of H1a: explicit 6-mode real solenoidal Hermitian field on `{+-e1, +-e2, +-e3}`
with amplitudes `e2` on `+-e1`, `e3` on `+-e2`, and `e1` on `+-e3` satisfies solenoidality
`k_i . w_i = 0` and conjugate symmetry `w(-k_i) = w(k_i)`, yet attains
`(sum |w_i|)^2 / (sum |w_i|^2) = 36 / 6 = 6 > 4 = (2/3) * 6` (zero Wiener reduction). -/
theorem solenoidal_wiener_nonreduction :
    let k : Fin 6 → ℝ × ℝ × ℝ :=
      ![(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    let w : Fin 6 → ℝ × ℝ × ℝ :=
      ![(0, 1, 0), (0, 1, 0), (0, 0, 1), (0, 0, 1), (1, 0, 0), (1, 0, 0)]
    let pair : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
    let normSq : ℝ × ℝ × ℝ → ℝ := fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
    let wiener_sq : ℝ := (∑ i : Fin 6, Real.sqrt (normSq (w i))) ^ 2
    let l2_sq : ℝ := ∑ i : Fin 6, normSq (w i)
    (∀ i : Fin 6, (k i).1 * (w i).1 + (k i).2.1 * (w i).2.1 + (k i).2.2 * (w i).2.2 = 0) ∧
    (∀ i : Fin 6, k (pair i) = (-(k i).1, -(k i).2.1, -(k i).2.2) ∧ w (pair i) = w i) ∧
    wiener_sq / l2_sq = 6 ∧ (2 / 3 : ℝ) * 6 < wiener_sq / l2_sq := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_six]
    norm_num
  · simp [Fin.sum_univ_six]
    norm_num

/-- Refutation 2 of H1a: on the 4-mode non-cubic set `{+-e1, +-e2}`, unit direction `e3`
is orthogonal to all four wavevectors, so `sum |P_k e3|^2 = 4 > 8/3 = (2/3) * 4`. -/
theorem noncubic_shell_refutes_two_thirds :
    let modes : Fin 4 → ℝ × ℝ × ℝ :=
      ![(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)]
    let projSq : ℝ × ℝ × ℝ → ℝ := fun k => 1 - (0 * k.1 + 0 * k.2.1 + 1 * k.2.2) ^ 2
    (∑ i : Fin 4, projSq (modes i)) = 4 ∧ (2 / 3 : ℝ) * 4 < ∑ i : Fin 4, projSq (modes i) := by
  simp [Fin.sum_univ_four]
  norm_num

/-- Sum of `f(k1, k2, k3)` over all 8 sign flips of `(x, y, z)`. -/
def sumSignFlips (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f x y z + f x y (-z) + f x (-y) z + f x (-y) (-z)
    + f (-x) y z + f (-x) y (-z) + f (-x) (-y) z + f (-x) (-y) (-z)

/-- Group-action sum of `f(k1, k2, k3)` over all 48 signed permutations in the octahedral
group `O_h` acting on `(a, b, c)`. For degenerate triples `(a, b, c)` whose deduplicated
orbit `O = distinctCubicOrbit a b c` has cardinality `|O| < 48` (e.g., `|O| = 6` for
`(1, 0, 0)`), every distinct mode `k in O` is counted with uniform stabilizer multiplicity
`48 / |O|`. See `sumCubicOrbit_eq_multiplicity_mul_distinct` and the `distinct_orbit`
corollaries below for deduplicated sums over distinct lattice modes. -/
def sumCubicOrbit (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  sumSignFlips f a b c + sumSignFlips f a c b + sumSignFlips f b a c
    + sumSignFlips f b c a + sumSignFlips f c a b + sumSignFlips f c b a

section OctahedralDistinctOrbit

/-- The 6 coordinate permutations of `S_3`. -/
inductive Perm3 : Type
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq

instance : Fintype Perm3 where
  elems := {.abc, .acb, .bac, .bca, .cab, .cba}
  complete x := by cases x <;> simp

/-- Action of a coordinate permutation on a triple `(x, y, z)`. -/
def perm3Act (p : Perm3) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  match p with
  | .abc => (v.1, v.2.1, v.2.2)
  | .acb => (v.1, v.2.2, v.2.1)
  | .bac => (v.2.1, v.1, v.2.2)
  | .bca => (v.2.1, v.2.2, v.1)
  | .cab => (v.2.2, v.1, v.2.1)
  | .cba => (v.2.2, v.2.1, v.1)

/-- Group composition on `S_3` matching `perm3Act (perm3Mul p q) v = perm3Act p (perm3Act q v)`. -/
def perm3Mul (p q : Perm3) : Perm3 :=
  match p, q with
  | .abc, q => q
  | p, .abc => p
  | .acb, .acb => .abc | .acb, .bac => .bca | .acb, .bca => .bac | .acb, .cab => .cba | .acb, .cba => .cab
  | .bac, .acb => .cab | .bac, .bac => .abc | .bac, .bca => .cba | .bac, .cab => .acb | .bac, .cba => .bca
  | .bca, .acb => .cba | .bca, .bac => .acb | .bca, .bca => .cab | .bca, .cab => .abc | .bca, .cba => .bac
  | .cab, .acb => .bac | .cab, .bac => .cba | .cab, .bca => .abc | .cab, .cab => .bca | .cab, .cba => .acb
  | .cba, .acb => .bca | .cba, .bac => .cab | .cba, .bca => .acb | .cba, .cab => .bac | .cba, .cba => .abc

def perm3Inv (p : Perm3) : Perm3 :=
  match p with
  | .abc => .abc | .acb => .acb | .bac => .bac | .bca => .cab | .cab => .bca | .cba => .cba

def perm3ActBool (p : Perm3) (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  match p with
  | .abc => (s.1, s.2.1, s.2.2)
  | .acb => (s.1, s.2.2, s.2.1)
  | .bac => (s.2.1, s.1, s.2.2)
  | .bca => (s.2.1, s.2.2, s.1)
  | .cab => (s.2.2, s.1, s.2.1)
  | .cba => (s.2.2, s.2.1, s.1)

/-- The 48-element octahedral group `O_h = S_3 \ltimes (\Z/2\Z)^3`: first apply coordinate
permutation `p`, then apply componentwise sign flips `s`. -/
abbrev OhElem := Perm3 × (Bool × Bool × Bool)

def ohSign (b : Bool) (x : ℝ) : ℝ := if b then -x else x

def ohAct (g : OhElem) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := perm3Act g.1 v
  (ohSign g.2.1 w.1, ohSign g.2.2.1 w.2.1, ohSign g.2.2.2 w.2.2)

def xor3 (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (Bool.xor a.1 b.1, Bool.xor a.2.1 b.2.1, Bool.xor a.2.2 b.2.2)

def ohMul (g h : OhElem) : OhElem :=
  (perm3Mul g.1 h.1, xor3 g.2 (perm3ActBool g.1 h.2))

def ohInv (g : OhElem) : OhElem :=
  (perm3Inv g.1, perm3ActBool (perm3Inv g.1) g.2)

def ohId : OhElem := (.abc, (false, false, false))

private theorem ohSign_xor (b1 b2 : Bool) (x : ℝ) :
    ohSign b1 (ohSign b2 x) = ohSign (Bool.xor b1 b2) x := by
  cases b1 <;> cases b2 <;> simp [ohSign]

private theorem ohAct_mul (g h : OhElem) (v : ℝ × ℝ × ℝ) :
    ohAct (ohMul g h) v = ohAct g (ohAct h v) := by
  rcases g with ⟨p, ⟨sx, sy, sz⟩⟩
  rcases h with ⟨q, ⟨tx, ty, tz⟩⟩
  rcases v with ⟨a, b, c⟩
  cases p <;> cases q <;>
    simp [ohMul, ohAct, perm3Mul, perm3Act, perm3ActBool, xor3, ohSign_xor]

private theorem ohAct_id (v : ℝ × ℝ × ℝ) : ohAct ohId v = v := by
  rcases v with ⟨a, b, c⟩
  simp [ohId, ohAct, perm3Act, ohSign]

private theorem ohMul_inv_left (g h : OhElem) : ohMul (ohInv g) (ohMul g h) = h := by
  rcases g with ⟨p, ⟨sx, sy, sz⟩⟩
  rcases h with ⟨q, ⟨tx, ty, tz⟩⟩
  cases p <;> cases q <;> cases sx <;> cases sy <;> cases sz <;>
    cases tx <;> cases ty <;> cases tz <;> decide

private theorem ohMul_inv_right (g h : OhElem) : ohMul g (ohMul (ohInv g) h) = h := by
  rcases g with ⟨p, ⟨sx, sy, sz⟩⟩
  rcases h with ⟨q, ⟨tx, ty, tz⟩⟩
  cases p <;> cases q <;> cases sx <;> cases sy <;> cases sz <;>
    cases tx <;> cases ty <;> cases tz <;> decide

private theorem ohElem_card : Fintype.card OhElem = 48 := by decide

/-- Deduplicated finite set of distinct modes in the `O_h`-orbit of `(a, b, c)`. -/
noncomputable def distinctCubicOrbit (a b c : ℝ) : Finset (ℝ × ℝ × ℝ) := by
  classical
  exact Finset.univ.image (fun g : OhElem => ohAct g (a, b, c))

private theorem sum_ohAct_eq_sumCubicOrbit (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    (∑ g : OhElem, let k := ohAct g (a, b, c); f k.1 k.2.1 k.2.2) =
      sumCubicOrbit f a b c := by
  have hperm : (Finset.univ : Finset Perm3) = {.abc, .acb, .bac, .bca, .cab, .cba} := rfl
  simp only [Fintype.sum_prod_type, hperm, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton,
    Fintype.sum_bool, ohAct, perm3Act, ohSign, Bool.false_eq_true, ↓reduceIte,
    sumCubicOrbit, sumSignFlips]
  ring

/-- Orbit-stabilizer uniform multiplicity identity: for EVERY triple `(a, b, c)` and EVERY
observable `f`, the 48-element `O_h` group-action sum `sumCubicOrbit f a b c` equals
`(48 / |O|) * sum_{k in O} f(k)` over the deduplicated orbit `O = distinctCubicOrbit a b c`. -/
theorem sumCubicOrbit_eq_multiplicity_mul_distinct (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    ((distinctCubicOrbit a b c).card : ℝ) * sumCubicOrbit f a b c =
      48 * ∑ k ∈ distinctCubicOrbit a b c, f k.1 k.2.1 k.2.2 := by
  classical
  let v : ℝ × ℝ × ℝ := (a, b, c)
  let O : Finset (ℝ × ℝ × ℝ) := distinctCubicOrbit a b c
  let stab : Finset OhElem := Finset.univ.filter (fun g => ohAct g v = v)
  have hfiber_card : ∀ k ∈ O,
      (Finset.univ.filter (fun g : OhElem => ohAct g v = k)).card = stab.card := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨g0, _, hg0⟩
    refine Finset.card_bij (fun g _ => ohMul (ohInv g0) g) ?_ ?_ ?_
    · intro g hg
      have hgv : ohAct g v = k := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ohAct_mul, hgv, ← hg0, ← ohAct_mul]
      have hid := ohMul_inv_left g0 ohId
      have hmul_id : ohMul g0 ohId = g0 := by
        rcases g0 with ⟨p, ⟨sx, sy, sz⟩⟩
        cases p <;> cases sx <;> cases sy <;> cases sz <;> decide
      rw [hmul_id] at hid
      rw [hid, ohAct_id]
    · intro g1 _ g2 _ heq
      have := congrArg (ohMul g0) heq
      simpa [ohMul_inv_right] using this
    · intro g hg
      have hgv : ohAct g v = v := (Finset.mem_filter.mp hg).2
      refine ⟨ohMul g0 g, ?_, ohMul_inv_left g0 g⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ohAct_mul, hgv, hg0]
  have hsum_gen : ∀ F : (ℝ × ℝ × ℝ) → ℝ,
      (∑ g : OhElem, F (ohAct g v)) = (stab.card : ℝ) * ∑ k ∈ O, F k := by
    intro F
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset OhElem)) (t := O)
      (g := fun x : OhElem => ohAct x v)
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      (f := fun x : OhElem => F (ohAct x v))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hcongr :
        (∑ x ∈ Finset.univ.filter (fun x : OhElem => ohAct x v = k), F (ohAct x v)) =
          ∑ _x ∈ Finset.univ.filter (fun x : OhElem => ohAct x v = k), F k := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card k hk]
  have hcard48 : (48 : ℝ) = (stab.card : ℝ) * (O.card : ℝ) := by
    have h1 := hsum_gen (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, ohElem_card, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hf := hsum_gen (fun k => f k.1 k.2.1 k.2.2)
  rw [sum_ohAct_eq_sumCubicOrbit f a b c] at hf
  calc
    (O.card : ℝ) * sumCubicOrbit f a b c
      = (O.card : ℝ) * ((stab.card : ℝ) * ∑ k ∈ O, f k.1 k.2.1 k.2.2) := by rw [hf]
    _ = ((stab.card : ℝ) * (O.card : ℝ)) * ∑ k ∈ O, f k.1 k.2.1 k.2.2 := by ring
    _ = 48 * ∑ k ∈ O, f k.1 k.2.1 k.2.2 := by rw [← hcard48]

end OctahedralDistinctOrbit

/-- Positive bridge for H1 (group-action form, counting each distinct orbit vector with uniform
stabilizer multiplicity `48 / |O|`): for EVERY triple `(a, b, c)` and EVERY direction
`e = (e1, e2, e3)` (including non-axis unit vectors), summing the `|k|^2`-scaled squared
Leray projection `|e|^2 |k|^2 - (e . k)^2 = |k|^2 |P_k e|^2` over the 48 elements of `O_h`
yields identically `(2/3) * 48 * (a^2 + b^2 + c^2) * (e1^2 + e2^2 + e3^2) = 32 * |k|^2 * |e|^2`. -/
theorem cubic_orbit_solenoidal_two_thirds (a b c e1 e2 e3 : ℝ) :
    sumCubicOrbit
        (fun k1 k2 k3 =>
          (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
            - (e1 * k1 + e2 * k2 + e3 * k3) ^ 2)
        a b c =
      (2 / 3 : ℝ) * 48 * (a ^ 2 + b ^ 2 + c ^ 2) * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) := by
  simp only [sumCubicOrbit, sumSignFlips]
  ring

/-- Positive bridge for H1 (distinct-mode form): summing the `|k|^2`-scaled squared Leray
projection `|e|^2 |k|^2 - (e . k)^2 = |k|^2 |P_k e|^2` over the deduplicated `O_h`-orbit
`O = distinctCubicOrbit a b c` yields identically `(2/3) * |O| * (a^2 + b^2 + c^2) * |e|^2`
(for `(1, 0, 0)` and `e = e_3`, `|O| = 6`, giving `4`). -/
theorem cubic_distinct_orbit_solenoidal_two_thirds (a b c e1 e2 e3 : ℝ) :
    ∑ k ∈ distinctCubicOrbit a b c,
        ((e1 ^ 2 + e2 ^ 2 + e3 ^ 2) * (k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2)
          - (e1 * k.1 + e2 * k.2.1 + e3 * k.2.2) ^ 2) =
      (2 / 3 : ℝ) * ((distinctCubicOrbit a b c).card : ℝ) *
        (a ^ 2 + b ^ 2 + c ^ 2) * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) := by
  have hmult := sumCubicOrbit_eq_multiplicity_mul_distinct
    (fun k1 k2 k3 =>
      (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
        - (e1 * k1 + e2 * k2 + e3 * k3) ^ 2)
    a b c
  rw [cubic_orbit_solenoidal_two_thirds] at hmult
  linarith

/-! ## H2: Refutation of `C_2^2 / 2` Pressure Conflation vs. Strain Determinant & `Y`-Tensor -/

section FourModePressureWitness

/-- Explicit 4-mode real solenoidal velocity field on `T_1^3`, scaled by `8`:
`w(x) = (cos(2 pi x2) + (1/4) cos(2 pi (x1 + x2)), -(1/4) cos(2 pi (x1 + x2)), 0)`.
Each entry `(k, w_s)` gives integer wavevector `k` and real Fourier amplitude `w_hat(k) = w_s / 8`. -/
def h2Modes4 : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  [ ((0, 1, 0), (4, 0, 0)),
    ((0, -1, 0), (4, 0, 0)),
    ((1, 1, 0), (1, -1, 0)),
    ((-1, -1, 0), (1, -1, 0)) ]

def h2Modes4E2Scaled : ℤ :=
  h2Modes4.foldl (fun acc ⟨k, w⟩ =>
    let k2 := k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2
    let w2 := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2
    acc + k2 * k2 * w2) 0

/-- Scaled full-plane pressure average `64 * int_{T^2} p(0, x_2, x_3) dx_2 dx_3` computed directly
from the Fourier convolution `p_hat(k) = -(1/|k|^2) sum_{h+m=k} (k . w_hat(h)) (k . w_hat(m))`
summed over transverse-zero modes `k = (k_1, 0, 0)` with `k_1 != 0`. -/
def h2Modes4PlanePressureScaled : ℤ :=
  h2Modes4.foldl (fun acc1 ⟨h, wh⟩ =>
    h2Modes4.foldl (fun acc ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        acc - (dot1 * dot2) / (k1 * k1)
      else acc) acc1) 0

def h2Modes4DividesExact : Bool :=
  h2Modes4.all fun ⟨h, wh⟩ =>
    h2Modes4.all fun ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        decide ((dot1 * dot2) % (k1 * k1) = 0)
      else true

theorem h2Modes4_solenoidal :
    h2Modes4.all (fun ⟨k, w⟩ => decide (k.1 * w.1 + k.2.1 * w.2.1 + k.2.2 * w.2.2 = 0)) = true := by
  decide

theorem h2Modes4_hermitian :
    h2Modes4.all (fun ⟨k, w⟩ => h2Modes4.contains ((-k.1, -k.2.1, -k.2.2), w)) = true := by
  decide

theorem h2Modes4_divides_exact : h2Modes4DividesExact = true := by decide
theorem h2Modes4_E2_val : h2Modes4E2Scaled = 48 := by decide
theorem h2Modes4_plane_pressure_val : h2Modes4PlanePressureScaled = -16 := by decide

/-- Refutation of H2a: the explicit 4-mode real solenoidal field `h2Modes4`
(`h2Modes4_solenoidal`, `h2Modes4_hermitian`) has computed full-plane pressure average
`h2Modes4PlanePressureScaled / 64 = -1/4` and `H^2` energy `(2 pi)^4 * h2Modes4E2Scaled / 64`,
yielding ratio `|h2Modes4PlanePressureScaled| / ((2 pi)^4 * h2Modes4E2Scaled) = 1 / (3 (2 pi)^4)`,
which strictly exceeds `(1/2) * (20784 / 2^20)^2`. -/
theorem c2_sq_half_pressure_conflation_refuted :
    (1 / 2 : ℝ) * ((20784 : ℝ) / 1048576) ^ 2 <
      |(h2Modes4PlanePressureScaled : ℝ)| / ((2 * Real.pi) ^ 4 * (h2Modes4E2Scaled : ℝ)) := by
  rw [h2Modes4_plane_pressure_val, h2Modes4_E2_val]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpow : (2 * Real.pi) ^ 4 < (2 * (3.15 : ℝ)) ^ 4 := by gcongr
  have hden_pos : 0 < (2 * Real.pi) ^ 4 * 48 := by positivity
  have hsimp : |((-16 : ℤ) : ℝ)| / ((2 * Real.pi) ^ 4 * ((48 : ℤ) : ℝ)) =
      1 / (3 * (2 * Real.pi) ^ 4) := by
    norm_num
    field_simp
    ring
  rw [hsimp]
  have hstep : 1 / (3 * (2 * (3.15 : ℝ)) ^ 4) < 1 / (3 * (2 * Real.pi) ^ 4) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnum : (1 / 2 : ℝ) * ((20784 : ℝ) / 1048576) ^ 2 < 1 / (3 * (2 * (3.15 : ℝ)) ^ 4) := by
    norm_num
  linarith

end FourModePressureWitness

/-- Positive bridge 1 for H2: for every traceless symmetric 3x3 real matrix `S`
(`s33 = -(s11 + s22)`):
1. `|S^2 - (1/3) |S|_F^2 I|_F^2 = (1/6) |S|_F^4` identically,
2. `tr(S^3) = 3 * det(S)` identically,
3. `(tr(S^3))^2 <= (1/6) |S|_F^6` sharply, with equality attained at `diag(2, -1, -1)`. -/
theorem traceless_strain_det_and_cube_sharp (s11 s22 s12 s13 s23 : ℝ) :
    let s33 := -(s11 + s22)
    let f2 := s11 ^ 2 + s22 ^ 2 + s33 ^ 2 + 2 * (s12 ^ 2 + s13 ^ 2 + s23 ^ 2)
    let p11 := s11 ^ 2 + s12 ^ 2 + s13 ^ 2 - f2 / 3
    let p22 := s12 ^ 2 + s22 ^ 2 + s23 ^ 2 - f2 / 3
    let p33 := s13 ^ 2 + s23 ^ 2 + s33 ^ 2 - f2 / 3
    let p12 := s11 * s12 + s12 * s22 + s13 * s23
    let p13 := s11 * s13 + s12 * s23 + s13 * s33
    let p23 := s12 * s13 + s22 * s23 + s23 * s33
    let tr3 :=
      s11 * (s11 ^ 2 + s12 ^ 2 + s13 ^ 2)
        + s22 * (s12 ^ 2 + s22 ^ 2 + s23 ^ 2)
        + s33 * (s13 ^ 2 + s23 ^ 2 + s33 ^ 2)
        + 2 * (s12 * p12 + s13 * p13 + s23 * p23)
    let detS :=
      s11 * (s22 * s33 - s23 ^ 2) - s12 * (s12 * s33 - s23 * s13) + s13 * (s12 * s23 - s22 * s13)
    (p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2) = f2 ^ 2 / 6) ∧
    (tr3 = 3 * detS) ∧
    (tr3 ^ 2 ≤ f2 ^ 3 / 6) := by
  intro s33 f2 p11 p22 p33 p12 p13 p23 tr3 detS
  have hdev : p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2) = f2 ^ 2 / 6 := by
    dsimp only [p11, p22, p33, p12, p13, p23, f2, s33]
    ring
  have htr_det : tr3 = 3 * detS := by
    dsimp only [tr3, detS, p12, p13, p23, s33]
    ring
  have hinner :
      tr3 = s11 * p11 + s22 * p22 + s33 * p33 + 2 * (s12 * p12 + s13 * p13 + s23 * p23) := by
    dsimp only [tr3, p11, p22, p33, p12, p13, p23, f2, s33]
    ring
  have hcs :
      (s11 * p11 + s22 * p22 + s33 * p33 + 2 * (s12 * p12 + s13 * p13 + s23 * p23)) ^ 2 ≤
        (s11 ^ 2 + s22 ^ 2 + s33 ^ 2 + 2 * (s12 ^ 2 + s13 ^ 2 + s23 ^ 2)) *
          (p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2)) := by
    have hdiff :
        (s11 ^ 2 + s22 ^ 2 + s33 ^ 2 + 2 * (s12 ^ 2 + s13 ^ 2 + s23 ^ 2)) *
            (p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2)) -
          (s11 * p11 + s22 * p22 + s33 * p33 + 2 * (s12 * p12 + s13 * p13 + s23 * p23)) ^ 2 =
          (s11 * p22 - s22 * p11) ^ 2 + (s11 * p33 - s33 * p11) ^ 2 + (s22 * p33 - s33 * p22) ^ 2
            + 2 * ((s11 * p12 - s12 * p11) ^ 2 + (s11 * p13 - s13 * p11) ^ 2
              + (s11 * p23 - s23 * p11) ^ 2 + (s22 * p12 - s12 * p22) ^ 2
              + (s22 * p13 - s13 * p22) ^ 2 + (s22 * p23 - s23 * p22) ^ 2
              + (s33 * p12 - s12 * p33) ^ 2 + (s33 * p13 - s13 * p33) ^ 2
              + (s33 * p23 - s23 * p33) ^ 2)
            + 4 * ((s12 * p13 - s13 * p12) ^ 2 + (s12 * p23 - s23 * p12) ^ 2
              + (s13 * p23 - s23 * p13) ^ 2) := by
      ring
    have hnn : 0 ≤
        (s11 ^ 2 + s22 ^ 2 + s33 ^ 2 + 2 * (s12 ^ 2 + s13 ^ 2 + s23 ^ 2)) *
            (p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2)) -
          (s11 * p11 + s22 * p22 + s33 * p33 + 2 * (s12 * p12 + s13 * p13 + s23 * p23)) ^ 2 := by
      rw [hdiff]
      positivity
    linarith
  refine ⟨hdev, htr_det, ?_⟩
  rw [hinner]
  have hmul : f2 * (f2 ^ 2 / 6) = f2 ^ 3 / 6 := by ring
  rw [← hmul]
  calc
    (s11 * p11 + s22 * p22 + s33 * p33 + 2 * (s12 * p12 + s13 * p13 + s23 * p23)) ^ 2
        ≤ f2 * (p11 ^ 2 + p22 ^ 2 + p33 ^ 2 + 2 * (p12 ^ 2 + p13 ^ 2 + p23 ^ 2)) := hcs
    _ = f2 * (f2 ^ 2 / 6) := by rw [hdev]

/-- Positive bridge 2 for H2: exact 27-component pointwise `Y`-tensor isometry.
For any symmetric-in-`(i, m)` Hessian `H` satisfying the solenoidal trace identity
`sum_j H j j m = 0` for each `m`, with Laplacian vector `d j = sum_i H j i i`, the tensor
`Y j i m = 2 H j i m + (1/2)(delta_{ji} d_m + delta_{jm} d_i) - delta_{im} d_j`
satisfies:
1. `|Y|_F^2 = 4 |H|_F^2 - |d|^2` (hence `||Y||_2^2 = 3 r_2^2` after integrating `||H||_2^2 = ||d||_2^2`),
2. `(d otimes S) : Y = d^T S d + 2 (d otimes S) : H` for every traceless symmetric `S`. -/
theorem hessian_y_tensor_isometry
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ j i m, H j i m = H j m i)
    (hdiv : ∀ m, ∑ j : Fin 3, H j j m = 0)
    (S : Fin 3 → Fin 3 → ℝ)
    (hSsym : ∀ i m, S i m = S m i)
    (hStr : S 0 0 + S 1 1 + S 2 2 = 0) :
    let d : Fin 3 → ℝ := fun j => ∑ i : Fin 3, H j i i
    let Y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun j i m =>
      2 * H j i m
        + (1 / 2) * ((if j = i then d m else 0) + (if j = m then d i else 0))
        - (if i = m then d j else 0)
    (∑ j : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, (Y j i m) ^ 2 =
      4 * (∑ j : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, (H j i m) ^ 2) - ∑ j : Fin 3, (d j) ^ 2) ∧
    (∑ j : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, (d j * S i m) * Y j i m =
      (∑ j : Fin 3, ∑ m : Fin 3, d j * S j m * d m)
        + 2 * (∑ j : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, d j * S i m * H j i m)) := by
  intro d Y
  have hdiv0 : H 0 0 0 + H 1 1 0 + H 2 2 0 = 0 := by simpa [Fin.sum_univ_three] using hdiv 0
  have hdiv1 : H 0 0 1 + H 1 1 1 + H 2 2 1 = 0 := by simpa [Fin.sum_univ_three] using hdiv 1
  have hdiv2 : H 0 0 2 + H 1 1 2 + H 2 2 2 = 0 := by simpa [Fin.sum_univ_three] using hdiv 2
  have hs010 := hsym 0 1 0; have hs020 := hsym 0 2 0; have hs021 := hsym 0 2 1
  have hs101 := hsym 1 0 1; have hs120 := hsym 1 2 0; have hs121 := hsym 1 2 1
  have hs202 := hsym 2 0 2; have hs210 := hsym 2 1 0; have hs212 := hsym 2 1 2
  have hS10 := hSsym 1 0; have hS20 := hSsym 2 0; have hS21 := hSsym 2 1
  constructor
  · have hH000 : H 0 0 0 = -(H 1 1 0 + H 2 2 0) := by linarith
    have hH111 : H 1 1 1 = -(H 0 0 1 + H 2 2 1) := by linarith
    have hH222 : H 2 2 2 = -(H 0 0 2 + H 1 1 2) := by linarith
    simp only [Y, d, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hs010, hs020, hs021, hs101, hs120, hs121, hs202, hs210, hs212, hH000, hH111, hH222]
    ring
  · have hS22 : S 2 2 = -(S 0 0 + S 1 1) := by linarith
    simp only [Y, d, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hS10, hS20, hS21, hS22]
    ring

/-! ## H3: Cubic-Lattice 5D Strain Anisotropy vs. `SO(3)`-Isotropic `1/5` Fallacy -/

/-- Refutation of H3a: on the 6-mode fundamental shell `{+-e1, +-e2, +-e3}` (`S_4 = 6`),
off-diagonal unit strain `E12 = E21 = 1 / sqrt 2` has exact Gram value `2 = S_4 / 3`
(`5/3`x larger than the `SO(3)`-isotropic prediction `6/5`), while diagonal unit strain
`diag(2, -1, -1) / sqrt 6` has exact Gram value `0`. -/
theorem fundamental_shell_strain_anisotropy :
    let shell : Fin 6 → ℝ × ℝ × ℝ :=
      ![(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    let offGram :=
      ∑ i : Fin 6,
        let k := shell i
        ((k.2.1 ^ 2 + k.1 ^ 2) / 2 - (k.1 * k.2.1 * Real.sqrt 2) ^ 2)
    let diagGram :=
      ∑ i : Fin 6,
        let k := shell i
        ((4 * k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) / 6
          - ((2 * k.1 ^ 2 - k.2.1 ^ 2 - k.2.2 ^ 2) / Real.sqrt 6) ^ 2)
    offGram = 2 ∧ (6 / 5 : ℝ) < offGram ∧ diagGram = 0 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_pow, div_pow, h2, h6]
  norm_num

/-- Positive bridge for H3 (group-action form, counting each distinct orbit vector with uniform
stabilizer multiplicity `48 / |O|`): summing over the 48 elements of `O_h` acting on `(a, b, c)`,
the 5D trace-free symmetric strain Gram form splits orthogonally into diagonal and
off-diagonal blocks `3 B_O |E_diag|_F^2 + A_O |E_off|_F^2`, with `A_O + 2 B_O = 16 |k|^4`
(`= (1/3) * 48 * |k|^4`) and `A_O >= B_O`. -/
theorem cubic_orbit_5d_strain_gram_decomposition (a b c e11 e22 e12 e13 e23 : ℝ) :
    let e33 := -(e11 + e22)
    let r2 := a ^ 2 + b ^ 2 + c ^ 2
    let p4 := a ^ 4 + b ^ 4 + c ^ 4
    let q4 := a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2
    let A_orb := 16 * p4
    let B_orb := 16 * q4
    let eDiagSq := e11 ^ 2 + e22 ^ 2 + e33 ^ 2
    let eOffSq := 2 * (e12 ^ 2 + e13 ^ 2 + e23 ^ 2)
    (sumCubicOrbit
        (fun k1 k2 k3 =>
          (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) *
              ((e11 * k1 + e12 * k2 + e13 * k3) ^ 2
                + (e12 * k1 + e22 * k2 + e23 * k3) ^ 2
                + (e13 * k1 + e23 * k2 + e33 * k3) ^ 2)
            - (e11 * k1 ^ 2 + e22 * k2 ^ 2 + e33 * k3 ^ 2
                + 2 * (e12 * k1 * k2 + e13 * k1 * k3 + e23 * k2 * k3)) ^ 2)
        a b c =
      3 * B_orb * eDiagSq + A_orb * eOffSq) ∧
    (A_orb + 2 * B_orb = 16 * r2 ^ 2) ∧
    (B_orb ≤ A_orb) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sumCubicOrbit, sumSignFlips]
    ring
  · ring
  · have hdiff :
        2 * ((a ^ 4 + b ^ 4 + c ^ 4) - (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)) =
          (a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]

/-- Positive bridge for H3 (distinct-mode form): summing over the deduplicated `O_h`-orbit
`O = distinctCubicOrbit a b c` rescales the 48-element group-action coefficients by `|O| / 48`,
giving `3 B_dist |E_diag|_F^2 + A_dist |E_off|_F^2` with `B_dist = (|O| / 3) q4` and
`A_dist = (|O| / 3) p4` (matching `offGram = 2, diagGram = 0` on the 6-mode shell of `(1, 0, 0)`). -/
theorem cubic_distinct_orbit_5d_strain_gram_decomposition (a b c e11 e22 e12 e13 e23 : ℝ) :
    let e33 := -(e11 + e22)
    let p4 := a ^ 4 + b ^ 4 + c ^ 4
    let q4 := a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2
    let eDiagSq := e11 ^ 2 + e22 ^ 2 + e33 ^ 2
    let eOffSq := 2 * (e12 ^ 2 + e13 ^ 2 + e23 ^ 2)
    ∑ k ∈ distinctCubicOrbit a b c,
        ((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) *
            ((e11 * k.1 + e12 * k.2.1 + e13 * k.2.2) ^ 2
              + (e12 * k.1 + e22 * k.2.1 + e23 * k.2.2) ^ 2
              + (e13 * k.1 + e23 * k.2.1 + e33 * k.2.2) ^ 2)
          - (e11 * k.1 ^ 2 + e22 * k.2.1 ^ 2 + e33 * k.2.2 ^ 2
              + 2 * (e12 * k.1 * k.2.1 + e13 * k.1 * k.2.2 + e23 * k.2.1 * k.2.2)) ^ 2) =
      ((distinctCubicOrbit a b c).card : ℝ) * (q4 * eDiagSq + (p4 / 3) * eOffSq) := by
  have hmult := sumCubicOrbit_eq_multiplicity_mul_distinct
    (fun k1 k2 k3 =>
      (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) *
          ((e11 * k1 + e12 * k2 + e13 * k3) ^ 2
            + (e12 * k1 + e22 * k2 + e23 * k3) ^ 2
            + (e13 * k1 + e23 * k2 + -(e11 + e22) * k3) ^ 2)
        - (e11 * k1 ^ 2 + e22 * k2 ^ 2 + -(e11 + e22) * k3 ^ 2
            + 2 * (e12 * k1 * k2 + e13 * k1 * k3 + e23 * k2 * k3)) ^ 2)
    a b c
  have horb := (cubic_orbit_5d_strain_gram_decomposition a b c e11 e22 e12 e13 e23).1
  dsimp only at horb ⊢
  rw [horb] at hmult
  linarith

/-! ## H4: Cubical Trapezoid Corner Deficit & Discrete Fourier Triad Skew-Symmetry -/

/-- Refutation of H4a: on the `n = 1` cubical shell (`|k|_inf = 1`), the exact sum `s_1 = 89/9`
exceeds the 6-face composite trapezoid `6 T_1(F) = 87/9` by exactly `2/9`. -/
theorem cubical_trapezoid_corner_deficit :
    let s1 : ℚ := 6 * 1 + 12 * (1 / 4) + 8 * (1 / 9)
    let trap1 : ℚ := 6 * (1 + 4 * (1 / 2) * (1 / 4) + 4 * (1 / 4) * (1 / 9))
    s1 = 89 / 9 ∧ trap1 = 87 / 9 ∧ s1 - trap1 = 2 / 9 := by
  norm_num

/-- Positive bridge for H4: exact finite-sum Fourier triad skew-symmetry
`b(a, b, c) = -b(a, c, b)` for any finite set of wavevectors `S` and any solenoidal
amplitude `a` (`h . a_h = 0`), proved purely by finite sum reindexing with zero
physical-space integration by parts. -/
theorem discrete_fourier_triad_skew_symmetry
    (S : Finset (Fin 3 → ℤ))
    (a b c : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (hsol : ∀ h, ∑ j : Fin 3, a h j * (h j : ℂ) = 0) :
    ∑ h ∈ S, ∑ l ∈ S, ∑ m ∈ S,
        (if h + l + m = 0 then (∑ j : Fin 3, a h j * (l j : ℂ)) * (∑ r : Fin 3, b l r * c m r) else 0) =
      -(∑ h ∈ S, ∑ l ∈ S, ∑ m ∈ S,
        (if h + l + m = 0 then (∑ j : Fin 3, a h j * (l j : ℂ)) * (∑ r : Fin 3, c l r * b m r) else 0)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases hsum : h + l + m = 0
  · have hsum' : h + m + l = 0 := by rw [add_right_comm]; exact hsum
    simp only [hsum, hsum', ↓reduceIte]
    have hdot :
        ∑ j : Fin 3, a h j * (m j : ℂ) = -(∑ j : Fin 3, a h j * (l j : ℂ)) := by
      have hzero : ∑ j : Fin 3, a h j * ((h j + l j + m j : ℤ) : ℂ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        have hj : (h + l + m) j = 0 := congrFun hsum j
        have hj' : h j + l j + m j = 0 := hj
        rw [hj']
        simp
      have hexp :
          ∑ j : Fin 3, a h j * ((h j + l j + m j : ℤ) : ℂ) =
            (∑ j : Fin 3, a h j * (h j : ℂ))
              + (∑ j : Fin 3, a h j * (l j : ℂ))
              + (∑ j : Fin 3, a h j * (m j : ℂ)) := by
        simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
      rw [hexp, hsol h, zero_add] at hzero
      linear_combination hzero
    have hprod : ∑ r : Fin 3, b m r * c l r = ∑ r : Fin 3, c l r * b m r := by
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [hdot, hprod]
    ring
  · have hsum' : ¬ (h + m + l = 0) := by
      intro h'
      exact hsum (by rw [add_right_comm]; exact h')
    simp [hsum, hsum']

/-! ## H5: Pressure Sign/Gauge Slip & Subcritical `s < 1/2` Blowup vs. Secular Eigenvalue Theorem -/

section PressureSignAndSubcriticalPacket

/-- Explicit 4-mode real solenoidal velocity field on `T_1^3` (scaled by `2`):
`w_1(x) = 2 cos(2 pi x_1) cos(2 pi x_3)`, `w_3(x) = 2 sin(2 pi x_1) sin(2 pi x_3)`.
Each entry `(k, w_s)` represents integer wavevector `k` and real Fourier amplitude `w_hat(k) = w_s / 2`. -/
def h5SignWitness4 : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  [ ((1, 0, 1), (1, 0, -1)),
    ((-1, 0, -1), (1, 0, -1)),
    ((1, 0, -1), (1, 0, 1)),
    ((-1, 0, 1), (1, 0, 1)) ]

/-- Scaled bulk mean `4 * int_{T^3} w_1(x)^2 dx = 4 * sum_h w_hat_1(h)^2`. -/
def h5SignWitness4BulkMeanScaled : ℤ :=
  h5SignWitness4.foldl (fun acc ⟨_, w⟩ => acc + w.1 * w.1) 0

/-- Scaled plane average `4 * int_{T^2} w_1(0, x_2, x_3)^2 dx_2 dx_3` computed by summing
`w_hat_1(h) w_hat_1(m)` over all pairs with `h_2 + m_2 = 0` and `h_3 + m_3 = 0`. -/
def h5SignWitness4PlaneAvgScaled : ℤ :=
  h5SignWitness4.foldl (fun acc1 ⟨h, wh⟩ =>
    h5SignWitness4.foldl (fun acc ⟨m, wm⟩ =>
      if h.2.1 + m.2.1 = 0 ∧ h.2.2 + m.2.2 = 0 then acc + wh.1 * wm.1 else acc) acc1) 0

/-- Scaled centered full-plane pressure trace `4 * int_{T^2} p(0, x_2, x_3) dx_2 dx_3`
computed directly from the Fourier Poisson pressure convolution
`p_hat(k) = -(1/|k|^2) sum_{h+m=k} (k . w_hat(h)) (k . w_hat(m))` summed over `k = (k_1, 0, 0), k_1 != 0`. -/
def h5SignWitness4PlanePressureScaled : ℤ :=
  h5SignWitness4.foldl (fun acc1 ⟨h, wh⟩ =>
    h5SignWitness4.foldl (fun acc ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        acc - (dot1 * dot2) / (k1 * k1)
      else acc) acc1) 0

def h5SignWitness4DividesExact : Bool :=
  h5SignWitness4.all fun ⟨h, wh⟩ =>
    h5SignWitness4.all fun ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        decide ((dot1 * dot2) % (k1 * k1) = 0)
      else true

theorem h5SignWitness4_solenoidal :
    h5SignWitness4.all (fun ⟨k, w⟩ => decide (k.1 * w.1 + k.2.1 * w.2.1 + k.2.2 * w.2.2 = 0)) = true := by
  decide

theorem h5SignWitness4_hermitian :
    h5SignWitness4.all (fun ⟨k, w⟩ => h5SignWitness4.contains ((-k.1, -k.2.1, -k.2.2), w)) = true := by
  decide

theorem h5SignWitness4_divides_exact : h5SignWitness4DividesExact = true := by decide
theorem h5SignWitness4_bulk_mean_val : h5SignWitness4BulkMeanScaled = 4 := by decide
theorem h5SignWitness4_plane_avg_val : h5SignWitness4PlaneAvgScaled = 8 := by decide
theorem h5SignWitness4_plane_pressure_val : h5SignWitness4PlanePressureScaled = -4 := by decide

/-- Wavevector of the `2 N`-mode solenoidal Hermitian packet `w_N`: `+(n, 0, N)` for `sgn = false`
and `-(n, 0, N)` for `sgn = true`, where `n in {1, ..., N}`. -/
def h5PacketK (N : ℕ) (sgn : Bool) (n : ℕ) : ℝ × ℝ × ℝ :=
  if sgn then (-(n : ℝ), 0, -(N : ℝ)) else ((n : ℝ), 0, (N : ℝ))

/-- Real Fourier amplitude `w_hat(+-k_n) = (1 / (2 sqrt N)) * (1, 0, -n / N)` of the
`2 N`-mode solenoidal Hermitian packet `w_N`. -/
noncomputable def h5PacketW (N : ℕ) (n : ℕ) : ℝ × ℝ × ℝ :=
  (1 / (2 * Real.sqrt (N : ℝ)), 0, -((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ)))

/-- Every mode of `h5Packet` is strictly divergence-free (`k . w_hat(k) = 0`). -/
theorem h5Packet_solenoidal {N : ℕ} (hN : 1 ≤ N) (sgn : Bool) (n : ℕ) :
    let k := h5PacketK N sgn n
    let w := h5PacketW N n
    k.1 * w.1 + k.2.1 * w.2.1 + k.2.2 * w.2.2 = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  cases sgn <;> simp only [h5PacketK, h5PacketW, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hN0] <;> ring

/-- Exact Fourier pressure trace `J_p(w_N) = sum_{k_1 != 0} p_hat(k_1, 0, 0)` of the
`2 N`-mode packet, computed directly from the Poisson convolution
`p_hat(k) = -(1/|k|^2) sum_{h+m=k} (k . w_hat(h)) (k . w_hat(m))`. -/
noncomputable def h5PacketPlanePressure (N : ℕ) : ℝ :=
  ∑ s1 : Bool, ∑ n1 ∈ Finset.Icc 1 N,
    ∑ s2 : Bool, ∑ n2 ∈ Finset.Icc 1 N,
      let h := h5PacketK N s1 n1
      let m := h5PacketK N s2 n2
      let wh := h5PacketW N n1
      let wm := h5PacketW N n2
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        -((k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2) * (k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2)) /
          (k1 ^ 2)
      else 0

/-- Exact `H^s` squared seminorm `||w_N||_{H^s}^2 = sum_k (2 pi |k|)^{2s} |w_hat(k)|^2`
of the `2 N`-mode packet for an arbitrary real Sobolev exponent `s : ℝ`. -/
noncomputable def h5PacketHsNormSq (N : ℕ) (s : ℝ) : ℝ :=
  ∑ sgn : Bool, ∑ n ∈ Finset.Icc 1 N,
    let k := h5PacketK N sgn n
    let w := h5PacketW N n
    ((2 * Real.pi) ^ 2 * (k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2)) ^ s *
      (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)

/-- Exact closed form for the derived Fourier pressure trace of `h5Packet`:
`J_p(w_N) = -(N - 1) / 2` for every `N >= 1`. -/
theorem h5Packet_plane_pressure_eq {N : ℕ} (hN : 1 ≤ N) :
    h5PacketPlanePressure N = -(((N : ℝ) - 1) / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hN_pos)]
    ring
  have hpair_diff : ∀ (n1 n2 : ℕ),
      (if (n1 : ℝ) + -(n2 : ℝ) ≠ 0 ∧ True ∧ (N : ℝ) + -(N : ℝ) = 0 then
        -(((n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) + 0) *
          (((n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) + 0) /
          ((n1 : ℝ) + -(n2 : ℝ)) ^ 2
      else 0) = if n1 = n2 then 0 else -(1 / (4 * (N : ℝ))) := by
    intro n1 n2
    by_cases heq : n1 = n2
    · subst heq
      simp
    · have hne : (n1 : ℝ) + -(n2 : ℝ) ≠ 0 := by
        intro h
        apply heq
        exact_mod_cast (by linarith : (n1 : ℝ) = (n2 : ℝ))
      have hcond : (n1 : ℝ) + -(n2 : ℝ) ≠ 0 ∧ True ∧ (N : ℝ) + -(N : ℝ) = 0 :=
        ⟨hne, trivial, by ring⟩
      rw [if_pos hcond, if_neg heq, add_zero]
      have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hne, hsqrt_ne]
      rw [Real.sq_sqrt (le_of_lt hN_pos)]
      ring
  have hpair_diff_rev : ∀ (n1 n2 : ℕ),
      (if -(n1 : ℝ) + (n2 : ℝ) ≠ 0 ∧ True ∧ -(N : ℝ) + (N : ℝ) = 0 then
        -((-(n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) + 0) *
          ((-(n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) + 0) /
          (-(n1 : ℝ) + (n2 : ℝ)) ^ 2
      else 0) = if n1 = n2 then 0 else -(1 / (4 * (N : ℝ))) := by
    intro n1 n2
    by_cases heq : n1 = n2
    · subst heq
      simp
    · have hne : -(n1 : ℝ) + (n2 : ℝ) ≠ 0 := by
        intro h
        apply heq
        exact_mod_cast (by linarith : (n1 : ℝ) = (n2 : ℝ))
      have hcond : -(n1 : ℝ) + (n2 : ℝ) ≠ 0 ∧ True ∧ -(N : ℝ) + (N : ℝ) = 0 :=
        ⟨hne, trivial, by ring⟩
      rw [if_pos hcond, if_neg heq, add_zero]
      have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hne, hsqrt_ne]
      rw [Real.sq_sqrt (le_of_lt hN_pos)]
      ring
  have hsum_off :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if n1 = n2 then (0 : ℝ) else -(1 / (4 * (N : ℝ)))) =
        -((N : ℝ) - 1) / 4 := by
    have hinner : ∀ n1 ∈ Finset.Icc 1 N,
        (∑ n2 ∈ Finset.Icc 1 N, if n1 = n2 then (0 : ℝ) else -(1 / (4 * (N : ℝ)))) =
          ((N : ℝ) - 1) * -(1 / (4 * (N : ℝ))) := by
      intro n1 hn1
      have hsplit :
          (∑ n2 ∈ Finset.Icc 1 N, if n1 = n2 then (0 : ℝ) else -(1 / (4 * (N : ℝ)))) =
            (∑ _n2 ∈ Finset.Icc 1 N, -(1 / (4 * (N : ℝ)))) -
            (∑ n2 ∈ Finset.Icc 1 N, if n1 = n2 then -(1 / (4 * (N : ℝ))) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n2 _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      have h1 : (∑ _n2 ∈ Finset.Icc 1 N, -(1 / (4 * (N : ℝ)))) =
          (N : ℝ) * -(1 / (4 * (N : ℝ))) := by
        simp [Nat.card_Icc]
      have h2 : (∑ n2 ∈ Finset.Icc 1 N, if n1 = n2 then -(1 / (4 * (N : ℝ))) else 0) =
          -(1 / (4 * (N : ℝ))) := by
        simp [hn1]
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hN_ne]
  have h2N_ne : (N : ℝ) + (N : ℝ) ≠ 0 := by linarith
  have hm2N_ne : -(N : ℝ) + -(N : ℝ) ≠ 0 := by linarith
  unfold h5PacketPlanePressure
  simp only [Fintype.sum_bool, h5PacketK, h5PacketW, Bool.false_eq_true, ↓reduceIte,
    mul_zero, add_zero]
  have hzero_tt :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if -(n1 : ℝ) + -(n2 : ℝ) ≠ 0 ∧ True ∧ -(N : ℝ) + -(N : ℝ) = 0 then
          -((( -(n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              (-(N : ℝ) + -(N : ℝ)) * (-((n1 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ)))) *
            (( -(n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              (-(N : ℝ) + -(N : ℝ)) * (-((n2 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))))) /
            (-(n1 : ℝ) + -(n2 : ℝ)) ^ 2
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun n1 _ => Finset.sum_eq_zero fun n2 _ => ?_
    simp [hm2N_ne]
  have hzero_ff :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if (n1 : ℝ) + (n2 : ℝ) ≠ 0 ∧ True ∧ (N : ℝ) + (N : ℝ) = 0 then
          -((((n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              ((N : ℝ) + (N : ℝ)) * (-((n1 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ)))) *
            (((n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              ((N : ℝ) + (N : ℝ)) * (-((n2 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))))) /
            ((n1 : ℝ) + (n2 : ℝ)) ^ 2
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun n1 _ => Finset.sum_eq_zero fun n2 _ => ?_
    simp [h2N_ne]
  have htf :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if -(n1 : ℝ) + (n2 : ℝ) ≠ 0 ∧ True ∧ -(N : ℝ) + (N : ℝ) = 0 then
          -((( -(n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              (-(N : ℝ) + (N : ℝ)) * (-((n1 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ)))) *
            (( -(n1 : ℝ) + (n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              (-(N : ℝ) + (N : ℝ)) * (-((n2 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))))) /
            (-(n1 : ℝ) + (n2 : ℝ)) ^ 2
        else 0) = -((N : ℝ) - 1) / 4 := by
    rw [← hsum_off]
    refine Finset.sum_congr rfl fun n1 _ => Finset.sum_congr rfl fun n2 _ => ?_
    have h := hpair_diff_rev n1 n2
    simpa [neg_add_cancel, zero_mul, add_zero, neg_mul] using h
  have hft :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if (n1 : ℝ) + -(n2 : ℝ) ≠ 0 ∧ True ∧ (N : ℝ) + -(N : ℝ) = 0 then
          -((((n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              ((N : ℝ) + -(N : ℝ)) * (-((n1 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ)))) *
            (((n1 : ℝ) + -(n2 : ℝ)) * (1 / (2 * Real.sqrt (N : ℝ))) +
              ((N : ℝ) + -(N : ℝ)) * (-((n2 : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))))) /
            ((n1 : ℝ) + -(n2 : ℝ)) ^ 2
        else 0) = -((N : ℝ) - 1) / 4 := by
    rw [← hsum_off]
    refine Finset.sum_congr rfl fun n1 _ => Finset.sum_congr rfl fun n2 _ => ?_
    have h := hpair_diff n1 n2
    simpa [add_neg_cancel, zero_mul, add_zero, neg_mul] using h
  simp only [Finset.sum_add_distrib]
  rw [hzero_tt, htf, hft, hzero_ff]
  ring

/-- Upper bound on the `H^s` squared seminorm of `h5Packet` for any real Sobolev exponent `s`:
`||w_N||_{H^s}^2 <= (2 pi)^{2s} * (2 N^2)^s` for `s >= 0` and `<= (2 pi)^{2s}` for `s <= 0`,
with `||w_N||_{L^2}^2 = h5PacketHsNormSq N 0 <= 1`. -/
theorem h5Packet_hs_norm_sq_le {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    h5PacketHsNormSq N s ≤
      (if 0 ≤ s then ((2 * Real.pi) ^ 2 * (2 * (N : ℝ) ^ 2)) ^ s else ((2 * Real.pi) ^ 2) ^ s) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hw_bound : ∀ n ∈ Finset.Icc 1 N,
      (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 + 0 ^ 2 +
        (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2 ≤ 1 / (2 * (N : ℝ)) := by
    intro n hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hdiv : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hn_le
    have hdiv0 : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
    have hdiv_sq : ((n : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hN_pos)]; ring
    have hrew :
        (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 + 0 ^ 2 +
          (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2 =
          (1 + ((n : ℝ) / (N : ℝ)) ^ 2) / (4 * (N : ℝ)) := by
      rw [div_pow, div_pow, neg_sq, hsq]
      ring
    rw [hrew]
    have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    rw [div_le_div_iff₀ h4N (by positivity)]
    nlinarith
  have hbase_bound : ∀ n ∈ Finset.Icc 1 N,
      ((2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 + (N : ℝ) ^ 2)) ^ s ≤
        (if 0 ≤ s then ((2 * Real.pi) ^ 2 * (2 * (N : ℝ) ^ 2)) ^ s else ((2 * Real.pi) ^ 2) ^ s) := by
    intro n hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsum_pos : 0 < (n : ℝ) ^ 2 + (N : ℝ) ^ 2 := by positivity
    split_ifs with hs
    · refine Real.rpow_le_rpow (by positivity) ?_ hs
      have : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    · have hs_neg : s ≤ 0 := le_of_not_ge hs
      have hge1 : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 + (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact Real.rpow_le_rpow_of_nonpos hpi_pos hge1 hs_neg
  unfold h5PacketHsNormSq
  simp only [Fintype.sum_bool, h5PacketK, h5PacketW, Bool.false_eq_true, ↓reduceIte,
    neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  set M : ℝ :=
    if 0 ≤ s then ((2 * Real.pi) ^ 2 * (2 * (N : ℝ) ^ 2)) ^ s else ((2 * Real.pi) ^ 2) ^ s
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    split_ifs <;> positivity
  have hhalf :
      (∑ n ∈ Finset.Icc 1 N,
        ((2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 + (N : ℝ) ^ 2)) ^ s *
          ((1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
            (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2)) ≤ M / 2 := by
    have hstep :
        (∑ n ∈ Finset.Icc 1 N,
          ((2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 + (N : ℝ) ^ 2)) ^ s *
            ((1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
              (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2)) ≤
          ∑ _n ∈ Finset.Icc 1 N, M * (1 / (2 * (N : ℝ))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 := hbase_bound n hn
      have h2 := hw_bound n hn
      have hw_nn : 0 ≤ (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
          (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2 := by positivity
      calc
        ((2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 + (N : ℝ) ^ 2)) ^ s *
            ((1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
              (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2)
          ≤ M * ((1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
              (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hw_nn
        _ ≤ M * (1 / (2 * (N : ℝ))) := by
            have h2' : (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 +
                (-((n : ℝ) / (N : ℝ)) / (2 * Real.sqrt (N : ℝ))) ^ 2 ≤ 1 / (2 * (N : ℝ)) := by
              simpa using h2
            exact mul_le_mul_of_nonneg_left h2' hM_nn
    have hcard : (∑ _n ∈ Finset.Icc 1 N, M * (1 / (2 * (N : ℝ)))) = M / 2 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hN_ne]
    linarith
  linarith

/-- Refutation of H5a (explicit solenoidal Fourier witnesses for sign/gauge and subcritical
`s < 1/2` blowup):
1. For the explicit 4-mode solenoidal Hermitian field `h5SignWitness4`, its exact bulk mean is
   `1`, its plane average is `2`, and its directly computed Fourier pressure trace equals
   `bulk_mean - plane_avg = -1`, ruling out `+2`, `+1`, and `-2`.
2. For EVERY real Sobolev exponent `s < 1/2` and EVERY constant `C : ℝ`, there exists `N >= 1`
   such that the explicit `2 N`-mode solenoidal Hermitian packet `h5Packet` satisfies
   `C * ||w_N||_{H^s}^2 < |J_p(w_N)|`, proving no uniform subcritical pressure-trace bound exists. -/
theorem pressure_sign_gauge_and_subcritical_blowup :
    (((h5SignWitness4BulkMeanScaled : ℝ) / 4 = 1) ∧
     ((h5SignWitness4PlaneAvgScaled : ℝ) / 4 = 2) ∧
     ((h5SignWitness4PlanePressureScaled : ℝ) / 4 =
        (h5SignWitness4BulkMeanScaled : ℝ) / 4 - (h5SignWitness4PlaneAvgScaled : ℝ) / 4) ∧
     ((h5SignWitness4PlanePressureScaled : ℝ) / 4 = -1)) ∧
    (∀ s : ℝ, s < 1 / 2 → ∀ C : ℝ, ∃ N : ℕ, 1 ≤ N ∧
      C * h5PacketHsNormSq N s < |h5PacketPlanePressure N|) := by
  refine ⟨?_, ?_⟩
  · rw [h5SignWitness4_bulk_mean_val, h5SignWitness4_plane_avg_val,
      h5SignWitness4_plane_pressure_val]
    norm_num
  · intro s hs C
    set Cpos : ℝ := max C 0
    have hCpos_nn : 0 ≤ Cpos := le_max_right C 0
    have hC_le : C ≤ Cpos := le_max_left C 0
    by_cases hs0 : 0 ≤ s
    · set K : ℝ := ((2 * Real.pi) ^ 2 * 2) ^ s
      have hK_pos : 0 < K := by positivity
      have hexp : 0 < 1 - 2 * s := by linarith
      have htend : Filter.Tendsto (fun x : ℝ => x ^ (1 - 2 * s)) Filter.atTop Filter.atTop :=
        tendsto_rpow_atTop hexp
      obtain ⟨B, hB⟩ := (Filter.tendsto_atTop_atTop.mp htend) (4 * (Cpos * K + 1))
      obtain ⟨N, hN⟩ := exists_nat_gt (max B 2)
      have hN2 : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right B 2) hN
      have hNB : B ≤ (N : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left B 2) hN)
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast le_of_lt this
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_pow_ge : 4 * (Cpos * K + 1) ≤ (N : ℝ) ^ (1 - 2 * s) := hB (N : ℝ) hNB
      have hnorm_le := h5Packet_hs_norm_sq_le hN1 s
      simp only [hs0, ↓reduceIte] at hnorm_le
      have hnorm_nn : 0 ≤ h5PacketHsNormSq N s := by
        unfold h5PacketHsNormSq
        refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hfactor :
          ((2 * Real.pi) ^ 2 * (2 * (N : ℝ) ^ 2)) ^ s = K * (N : ℝ) ^ (2 * s) := by
        have hmul : (2 * Real.pi) ^ 2 * (2 * (N : ℝ) ^ 2) =
            ((2 * Real.pi) ^ 2 * 2) * (N : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; ring
        rw [hmul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hN_pos)]
      rw [hfactor] at hnorm_le
      have hN_pow_pos : 0 < (N : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos hN_pos (2 * s)
      have hN_split : (N : ℝ) ^ (1 - 2 * s) * (N : ℝ) ^ (2 * s) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        have : (1 - 2 * s) + 2 * s = 1 := by ring
        rw [this, Real.rpow_one]
      have hJp : |h5PacketPlanePressure N| = ((N : ℝ) - 1) / 2 := by
        rw [h5Packet_plane_pressure_eq hN1, abs_neg, abs_of_nonneg (by linarith)]
      refine ⟨N, hN1, ?_⟩
      rw [hJp]
      have hstep1 : C * h5PacketHsNormSq N s ≤ Cpos * (K * (N : ℝ) ^ (2 * s)) := by
        calc
          C * h5PacketHsNormSq N s ≤ Cpos * h5PacketHsNormSq N s :=
            mul_le_mul_of_nonneg_right hC_le hnorm_nn
          _ ≤ Cpos * (K * (N : ℝ) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left hnorm_le hCpos_nn
      have hstep2 : 4 * (Cpos * K + 1) * (N : ℝ) ^ (2 * s) ≤ (N : ℝ) := by
        calc
          4 * (Cpos * K + 1) * (N : ℝ) ^ (2 * s)
            ≤ (N : ℝ) ^ (1 - 2 * s) * (N : ℝ) ^ (2 * s) :=
              mul_le_mul_of_nonneg_right hN_pow_ge (le_of_lt hN_pow_pos)
          _ = (N : ℝ) := hN_split
      have hN_div : (N : ℝ) / 4 < ((N : ℝ) - 1) / 2 := by linarith
      nlinarith
    · set K : ℝ := ((2 * Real.pi) ^ 2) ^ s
      have hK_pos : 0 < K := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (Cpos * K) + 2) 1)
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
        exact_mod_cast le_of_lt this
      have hnorm_le := h5Packet_hs_norm_sq_le hN1 s
      simp only [hs0, ↓reduceIte] at hnorm_le
      have hnorm_nn : 0 ≤ h5PacketHsNormSq N s := by
        unfold h5PacketHsNormSq
        refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hJp : |h5PacketPlanePressure N| = ((N : ℝ) - 1) / 2 := by
        rw [h5Packet_plane_pressure_eq hN1, abs_neg, abs_of_nonneg (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1])]
      refine ⟨N, hN1, ?_⟩
      rw [hJp]
      have hstep1 : C * h5PacketHsNormSq N s ≤ Cpos * K := by
        calc
          C * h5PacketHsNormSq N s ≤ Cpos * h5PacketHsNormSq N s :=
            mul_le_mul_of_nonneg_right hC_le hnorm_nn
          _ ≤ Cpos * K := mul_le_mul_of_nonneg_left hnorm_le hCpos_nn
      have hN_big : 2 * (Cpos * K) + 2 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      linarith

end PressureSignAndSubcriticalPacket

/-- Positive bridge for H5: exact finite transverse-fiber secular eigenvalue theorem.
For positive weights `b_i > 0` and `lambda > 0` satisfying `sum b_i / (lambda + b_i) <= 1`,
the rank-1-minus-diagonal form satisfies
`(sum sqrt(b_i) x_i)^2 - sum b_i x_i^2 <= lambda * sum x_i^2` for all `x : Fin m -> R`,
with exact equality attained at `x_i = sqrt(b_i) / (lambda + b_i)` whenever
`sum b_i / (lambda + b_i) = 1`. -/
theorem transverse_fiber_secular_eigenvalue_bound {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    {lam : ℝ} (hlam : 0 < lam)
    (hsec : ∑ i : Fin m, b i / (lam + b i) ≤ 1) :
    (∀ x : Fin m → ℝ,
      (∑ i : Fin m, Real.sqrt (b i) * x i) ^ 2 - ∑ i : Fin m, b i * (x i) ^ 2
        ≤ lam * ∑ i : Fin m, (x i) ^ 2) ∧
    (∑ i : Fin m, b i / (lam + b i) = 1 →
      let x : Fin m → ℝ := fun i => Real.sqrt (b i) / (lam + b i)
      (∑ i : Fin m, Real.sqrt (b i) * x i) ^ 2 - ∑ i : Fin m, b i * (x i) ^ 2
        = lam * ∑ i : Fin m, (x i) ^ 2) := by
  constructor
  · intro x
    have hcs :=
      Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun i : Fin m => Real.sqrt (b i) / Real.sqrt (lam + b i))
        (g := fun i : Fin m => Real.sqrt (lam + b i) * x i)
    have hlhs :
        ∑ i : Fin m, (Real.sqrt (b i) / Real.sqrt (lam + b i)) * (Real.sqrt (lam + b i) * x i) =
          ∑ i : Fin m, Real.sqrt (b i) * x i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hpos : 0 < lam + b i := by linarith [hb i]
      have hne : Real.sqrt (lam + b i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hne]
    have hf2 :
        ∑ i : Fin m, (Real.sqrt (b i) / Real.sqrt (lam + b i)) ^ 2 =
          ∑ i : Fin m, b i / (lam + b i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [div_pow, Real.sq_sqrt (le_of_lt (hb i)), Real.sq_sqrt (by linarith [hb i])]
    have hg2 :
        ∑ i : Fin m, (Real.sqrt (lam + b i) * x i) ^ 2 =
          lam * (∑ i : Fin m, (x i) ^ 2) + ∑ i : Fin m, b i * (x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_pow, Real.sq_sqrt (by linarith [hb i])]
      ring
    rw [hlhs, hf2, hg2] at hcs
    have hnn : 0 ≤ lam * (∑ i : Fin m, (x i) ^ 2) + ∑ i : Fin m, b i * (x i) ^ 2 := by
      refine add_nonneg (mul_nonneg (le_of_lt hlam) (Finset.sum_nonneg fun i _ => sq_nonneg _)) ?_
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hb i)) (sq_nonneg _)
    have hle1 :
        (∑ i : Fin m, b i / (lam + b i)) *
            (lam * (∑ i : Fin m, (x i) ^ 2) + ∑ i : Fin m, b i * (x i) ^ 2) ≤
          1 * (lam * (∑ i : Fin m, (x i) ^ 2) + ∑ i : Fin m, b i * (x i) ^ 2) :=
      mul_le_mul_of_nonneg_right hsec hnn
    linarith
  · intro hsec_eq x
    have h1 : ∑ i : Fin m, Real.sqrt (b i) * x i = 1 := by
      rw [← hsec_eq]
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp only [x]
      rw [← mul_div_assoc, Real.mul_self_sqrt (le_of_lt (hb i))]
    have h2 :
        ∑ i : Fin m, (lam + b i) * (x i) ^ 2 = 1 := by
      rw [← hsec_eq]
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp only [x]
      have hne : lam + b i ≠ 0 := ne_of_gt (by linarith [hb i])
      rw [div_pow, Real.sq_sqrt (le_of_lt (hb i))]
      field_simp [hne]
    have hsplit :
        ∑ i : Fin m, (lam + b i) * (x i) ^ 2 =
          lam * (∑ i : Fin m, (x i) ^ 2) + ∑ i : Fin m, b i * (x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [h1]
    linarith

/-! ## H6: Positive Symmetric Schur-Test & `2 x 2` Block-Operator Majorant -/

/-- Positive bridge 1 for H6: exact symmetric nonnegative Schur-test theorem.
If `K i j = K j i >= 0` and positive weights `v i > 0` satisfy `sum_j K i j v j <= lambda v i`
for all `i`, then `sum_{i,j} K i j x_i x_j <= lambda * sum_i x_i^2` for all `x`. -/
theorem symmetric_schur_test_bound {m : ℕ} (K : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, K i j = K j i) (hnn : ∀ i j, 0 ≤ K i j)
    (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) {lam : ℝ}
    (hrow : ∀ i, ∑ j : Fin m, K i j * v j ≤ lam * v i) (x : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, K i j * x i * x j ≤ lam * ∑ i : Fin m, (x i) ^ 2 := by
  have hpoint :
      ∀ i j : Fin m,
        K i j * x i * x j ≤
          (1 / 2 : ℝ) * (K i j * (v j / v i) * (x i) ^ 2 + K i j * (v i / v j) * (x j) ^ 2) := by
    intro i j
    have hvi : 0 < v i := hv i
    have hvj : 0 < v j := hv j
    have hsq : 0 ≤ (x i * Real.sqrt (v j / v i) - x j * Real.sqrt (v i / v j)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt (v j / v i) * Real.sqrt (v i / v j) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm (v j), div_self (by positivity),
        Real.sqrt_one]
    have ham :
        x i * x j ≤ (1 / 2 : ℝ) * ((v j / v i) * (x i) ^ 2 + (v i / v j) * (x j) ^ 2) := by
      have hexp :
          (x i * Real.sqrt (v j / v i) - x j * Real.sqrt (v i / v j)) ^ 2 =
            (v j / v i) * (x i) ^ 2 + (v i / v j) * (x j) ^ 2 - 2 * (x i * x j) := by
        have h1 : (Real.sqrt (v j / v i)) ^ 2 = v j / v i := Real.sq_sqrt (by positivity)
        have h2 : (Real.sqrt (v i / v j)) ^ 2 = v i / v j := Real.sq_sqrt (by positivity)
        calc
          (x i * Real.sqrt (v j / v i) - x j * Real.sqrt (v i / v j)) ^ 2
              = (x i) ^ 2 * (Real.sqrt (v j / v i)) ^ 2 + (x j) ^ 2 * (Real.sqrt (v i / v j)) ^ 2
                  - 2 * (x i * x j) * (Real.sqrt (v j / v i) * Real.sqrt (v i / v j)) := by ring
          _ = (v j / v i) * (x i) ^ 2 + (v i / v j) * (x j) ^ 2 - 2 * (x i * x j) := by
                rw [h1, h2, hprod]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left ham (hnn i j)
    linarith
  have hsum_le :
      ∑ i : Fin m, ∑ j : Fin m, K i j * x i * x j ≤
        ∑ i : Fin m, ∑ j : Fin m,
          (1 / 2 : ℝ) * (K i j * (v j / v i) * (x i) ^ 2 + K i j * (v i / v j) * (x j) ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
  have hswap :
      ∑ i : Fin m, ∑ j : Fin m, K i j * (v i / v j) * (x j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, K i j * (v j / v i) * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hcollapse :
      ∑ i : Fin m, ∑ j : Fin m,
          (1 / 2 : ℝ) * (K i j * (v j / v i) * (x i) ^ 2 + K i j * (v i / v j) * (x j) ^ 2) =
        ∑ i : Fin m, ((∑ j : Fin m, K i j * v j) / v i) * (x i) ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]
    have h2 :
        ∀ t : ℝ, (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t = t := fun t => by ring
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcollapse] at hsum_le
  have hbound :
      ∑ i : Fin m, ((∑ j : Fin m, K i j * v j) / v i) * (x i) ^ 2 ≤
        lam * ∑ i : Fin m, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiv : (∑ j : Fin m, K i j * v j) / v i ≤ lam :=
      (div_le_iff₀ (hv i)).mpr (hrow i)
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  linarith

/-- Positive bridge 2 for H6: exact `2 x 2` symmetric block-operator majorant
`a u^2 + 2 c u v + d v^2 <= ((a + d + sqrt((a - d)^2 + 4 c^2)) / 2) * (u^2 + v^2)`. -/
theorem two_by_two_block_operator_majorant (a d c u v : ℝ) :
    let Λ := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * c ^ 2)) / 2
    a * u ^ 2 + 2 * c * u * v + d * v ^ 2 ≤ Λ * (u ^ 2 + v ^ 2) := by
  intro Λ
  set r := Real.sqrt ((a - d) ^ 2 + 4 * c ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (a - d) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ r - (a - d) := by
    have : (a - d) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg c]
    nlinarith [sq_abs (a - d), le_abs_self (a - d)]
  have h2 : 0 ≤ r + (a - d) := by
    have : (a - d) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg c]
    nlinarith [sq_abs (a - d), neg_le_abs (a - d)]
  have hdet : (r - (a - d)) * (r + (a - d)) = 4 * c ^ 2 := by nlinarith [hr_sq]
  have hquad :
      2 * (Λ * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * c * u * v + d * v ^ 2)) =
        (r - (a - d)) * u ^ 2 - 4 * c * u * v + (r + (a - d)) * v ^ 2 := by
    dsimp only [Λ]
    ring
  have hnn : 0 ≤ (r - (a - d)) * u ^ 2 - 4 * c * u * v + (r + (a - d)) * v ^ 2 := by
    by_cases hzero : r - (a - d) = 0
    · have hc0 : c = 0 := by nlinarith [hdet, hzero]
      rw [hzero, hc0]
      nlinarith [sq_nonneg v]
    · have hpos : 0 < r - (a - d) := lt_of_le_of_ne h1 (Ne.symm hzero)
      have hcomp :
          (r - (a - d)) * ((r - (a - d)) * u ^ 2 - 4 * c * u * v + (r + (a - d)) * v ^ 2) =
            ((r - (a - d)) * u - 2 * c * v) ^ 2 := by
        nlinarith [hdet]
      have hsq : 0 ≤ ((r - (a - d)) * u - 2 * c * v) ^ 2 := sq_nonneg _
      nlinarith
  linarith

end Navier.FourierHilbertHypotheses
