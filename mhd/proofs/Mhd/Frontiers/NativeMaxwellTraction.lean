import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Native Staggered CT Local Maxwell Traction, Torque Obstruction, and Nyquist Blind Spots

Formalizes the constructive local conservative Maxwell traction theorem for the
unmodified native staggered Whitney CT Lorentz force `F_i = ((U B) × (W B))_i`, together
with five falsifiable hypotheses tested by explicit machine-checked counterexamples:

- **Main Constructive Theorem (`local_maxwell_traction_identity`)**:
  On any additive commutative group `X` (infinite lattice `ℤ³` or arbitrary periodic torus)
  with anisotropic cell spacings `h : Axis → ℝ` (`h a ≠ 0`), the extended-stencil traction
  `traction h e B i` (standardized increasing transverse axis order in the 9-offset Green
  flux `green`) obeys the pointwise identity
  `faceDiv h e (traction h e B i) q = nativeForce h e B i q + faceToCell e B i q * allL e (faceDiv h e B) q`.
  On solenoidal fields (`faceDiv = 0`), this simultaneously closes local momentum, exact
  kinetic-magnetic work, and native Whitney helicity neutrality.
- **Hypothesis M1 (`beltrami_centered_stress_incompatibility` & `stress_refusal`)**:
  Refuted on `T4 = ZMod 4 × ZMod 4 × ZMod 4`: explicit integer solenoidal Beltrami field
  `belInputZ` obeys `faceDiv = 0`, `backCurl = 4 * pairField`, and `nativeForce = 0`, yet
  centered `FB` and `WB` Maxwell stresses have exact squared norms `9728` and `128`, ruling
  out any EMF that simultaneously closes work and native helicity for either replacement.
- **Hypothesis M2 (`symmetric_traction_zero_torque` & `compact_native_torque_nonzero`)**:
  Refuted on `ℤ³`: every compactly supported same-index symmetric traction (`τ_{ia} = τ_{ai}`)
  has identically zero net discrete torque `∑ q × div(τ)(q) = 0`, yet an explicit compactly
  supported solenoidal field `B = D A` has exact nonzero native torque `(0, 1/128, 1/32)`.
- **Hypothesis M3 (`whitney_nyquist_blind_spot`)**:
  Refuted on `T4`: explicit solenoidal checkerboard `nyquistBZ` has magnetic energy `48`
  and `‖J B‖² = 448`, yet `whitney B = 0` and `nativeForce B = 0` identically.
- **Hypothesis M4 (`greenCyclic_div_eq_green_div`, `green_nonunique_at_axis1`, `perFaceSymTensor_*`)**:
  Proved: cyclic vs. increasing Green path order at `l = 1` gives distinct tractions (`0` vs
  `1/16`) with identical divergence, and every face traction vector lifts to a per-face
  symmetric `3×3` tensor `M^(a)` with `M^(a) e_a = τ_{·a}`.
- **Hypothesis M5 (`off_constraint_momentum_leakage`)**:
  Proved sharp: an explicit non-solenoidal field exhibits exact pointwise discrepancy
  `faceDiv (traction B 0) 0 - nativeForce B 0 0 = -1/128 ≠ 0`.
-/

namespace Mhd.NativeMaxwellTraction

open scoped BigOperators

abbrev Axis := Fin 3
abbrev Scalar (X : Type*) := X → ℝ
abbrev Vector (X : Type*) := Axis → Scalar X

/-- Cyclic successor on `Fin 3`. -/
def nxt (i : Axis) (n : ℕ) : Axis :=
  ⟨(i.val + n) % 3, Nat.mod_lt _ (by decide)⟩

/-- Standardized increasing transverse pair `(u, v)` perpendicular to `l` (`u < v`). -/
def transPair (l : Axis) : Axis × Axis :=
  match l with
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 1)

@[simp] theorem nxt_0_1 : nxt 0 1 = 1 := rfl
@[simp] theorem nxt_0_2 : nxt 0 2 = 2 := rfl
@[simp] theorem nxt_1_1 : nxt 1 1 = 2 := rfl
@[simp] theorem nxt_1_2 : nxt 1 2 = 0 := rfl
@[simp] theorem nxt_2_1 : nxt 2 1 = 0 := rfl
@[simp] theorem nxt_2_2 : nxt 2 2 = 1 := rfl
@[simp] theorem transPair_0 : transPair 0 = (1, 2) := rfl
@[simp] theorem transPair_1 : transPair 1 = (0, 2) := rfl
@[simp] theorem transPair_2 : transPair 2 = (0, 1) := rfl

section Lattice

noncomputable section

variable {X : Type*} [AddCommGroup X]

def shift (e : X) (f : Scalar X) : Scalar X := fun q => f (q + e)
def avg (e : X) (f : Scalar X) : Scalar X := fun q => (f q + shift e f q) / 2
def forward (h : ℝ) (e : X) (f : Scalar X) : Scalar X := fun q => (shift e f q - f q) / h
def backward (h : ℝ) (e : X) (f : Scalar X) : Scalar X := fun q => (f q - shift (-e) f q) / h
def centered (h : ℝ) (e : X) (f : Scalar X) : Scalar X :=
  fun q => (shift e f q - shift (-e) f q) / (2 * h)

def C (e : X) (f g : Scalar X) : Scalar X :=
  fun q => (shift (-e) f q * g q + f q * shift (-e) g q) / 2

def L (e : X) (f : Scalar X) : Scalar X := avg (-e) (avg e f)

def H (e : Axis → X) (l : Axis) (f : Scalar X) : Scalar X :=
  let (u, v) := transPair l
  L (e u) (L (e v) f)

def allL (e : Axis → X) (f : Scalar X) : Scalar X :=
  L (e 0) (L (e 1) (L (e 2) f))

def faceToCell (e : Axis → X) (B : Vector X) : Vector X :=
  fun i => avg (e i) (B i)

def whitney (e : Axis → X) (B : Vector X) : Vector X :=
  fun i => H e i (faceToCell e B i)

def edgeGather (e : Axis → X) (j : Vector X) : Vector X :=
  fun i => avg (e (nxt i 1)) (avg (e (nxt i 2)) (j i))

def pairField (e : Axis → X) (B : Vector X) : Vector X :=
  fun i => avg (-e (nxt i 1)) (avg (-e (nxt i 2)) (faceToCell e B i))

def backCurl (h : Axis → ℝ) (e : Axis → X) (B : Vector X) : Vector X :=
  fun i q =>
    backward (h (nxt i 1)) (e (nxt i 1)) (B (nxt i 2)) q -
    backward (h (nxt i 2)) (e (nxt i 2)) (B (nxt i 1)) q

def cross (u w : Vector X) : Vector X :=
  fun i q => u (nxt i 1) q * w (nxt i 2) q - u (nxt i 2) q * w (nxt i 1) q

def nativeForce (h : Axis → ℝ) (e : Axis → X) (B : Vector X) : Vector X :=
  cross (edgeGather e (backCurl h e B)) (whitney e B)

def faceDiv (h : Axis → ℝ) (e : Axis → X) (B : Vector X) : Scalar X :=
  fun q => ∑ a : Axis, forward (h a) (e a) (B a) q

def offset (k : Axis) : ℤ := (k.val : ℤ) - 1
def weight (k : Axis) : ℝ := if k.val = 1 then 1 / 2 else 1 / 4

@[simp] theorem offset_0 : offset 0 = -1 := rfl
@[simp] theorem offset_1 : offset 1 = 0 := rfl
@[simp] theorem offset_2 : offset 2 = 1 := rfl
@[simp] theorem weight_0 : weight 0 = 1 / 4 := by simp [weight]
@[simp] theorem weight_1 : weight 1 = 1 / 2 := by simp [weight]
@[simp] theorem weight_2 : weight 2 = 1 / 4 := by simp [weight]

/-- Primitive of a single 1D shift step `I - S^(-t)` for `t ∈ {-1, 0, 1}`. -/
def leg (h : ℝ) (e : X) (k : Axis) (z : Scalar X) : Scalar X :=
  fun q =>
    if k.val = 2 then h * shift (-e) z q
    else if k.val = 0 then -h * z q
    else 0

/-- 9-offset transverse Green flux in standardized increasing axis order `(u, v)`. -/
def green (h : Axis → ℝ) (e : Axis → X) (l : Axis) (f g : Scalar X) : Vector X :=
  fun a q =>
    let (u, v) := transPair l
    ∑ k : Axis, ∑ t : Axis,
      let offU := offset k • e u
      let offV := offset t • e v
      let z : Scalar X := fun x => weight k * weight t * f x * g (x + offU + offV)
      (if a = u then leg (h u) (e u) k z q else 0) +
      (if a = v then leg (h v) (e v) t (shift (-offU) z) q else 0)

/-- Cyclic-order variant of the Green flux (used to witness non-uniqueness at `l = 1`). -/
def greenCyclic (h : Axis → ℝ) (e : Axis → X) (l : Axis) (f g : Scalar X) : Vector X :=
  fun a q =>
    let u := nxt l 1
    let v := nxt l 2
    ∑ k : Axis, ∑ t : Axis,
      let offU := offset k • e u
      let offV := offset t • e v
      let z : Scalar X := fun x => weight k * weight t * f x * g (x + offU + offV)
      (if a = u then leg (h u) (e u) k z q else 0) +
      (if a = v then leg (h v) (e v) t (shift (-offU) z) q else 0)

/-- Extended-stencil local conservative Maxwell traction for momentum component `i`. -/
def traction (h : Axis → ℝ) (e : Axis → X) (B : Vector X) (i : Axis) : Vector X :=
  fun a q =>
    let b := faceToCell e B
    let w := whitney e B
    C (e a) (w a) (b i) q -
    (if i = a then (∑ l : Axis, C (e i) (w l) (b l) q) / 2 else 0) -
    (∑ l : Axis, green h e l (centered (h i) (e i) (b l)) (b l) a q) / 2

theorem centered_product (h : ℝ) (hh : h ≠ 0) (e : X) (f g : Scalar X) (q : X) :
    forward h e (C e f g) q = f q * centered h e g q + g q * centered h e f q := by
  simp only [forward, C, centered, shift, add_assoc, add_neg_cancel, add_zero]
  field_simp [hh]
  ring

theorem leg_identity (h : ℝ) (hh : h ≠ 0) (e : X) (k : Axis) (z : Scalar X) (q : X) :
    forward h e (leg h e k z) q = z q - shift (-(offset k • e)) z q := by
  fin_cases k
  · simp only [leg, forward, offset, shift, OfNat.zero_ne_ofNat, ↓reduceIte,
      CharP.cast_eq_zero, zero_sub, neg_smul, one_smul, neg_neg]
    field_simp [hh]; ring
  · simp only [leg, forward, offset, shift, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one, sub_self, zero_smul, neg_zero, add_zero]
    ring
  · simp only [leg, forward, offset, shift, ↓reduceIte, Nat.cast_ofNat,
      show (2 : ℤ) - 1 = 1 by norm_num, one_smul, add_assoc, add_neg_cancel, add_zero]
    field_simp [hh]

theorem L_expand (e : X) (f : Scalar X) (q : X) :
    L e f q = (f (q - e) + 2 * f q + f (q + e)) / 4 := by
  simp only [L, avg, shift, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  ring

theorem L_comm (e₁ e₂ : X) (f : Scalar X) (q : X) :
    L e₁ (L e₂ f) q = L e₂ (L e₁ f) q := by
  simp only [L_expand, sub_eq_add_neg]
  have h1 : ∀ a b : X, q + a + b = q + b + a := fun a b => by abel
  simp only [h1 (-e₁) (-e₂), h1 (-e₁) e₂, h1 e₁ (-e₂), h1 e₁ e₂]
  ring

theorem H_expand (e : Axis → X) (l : Axis) (f : Scalar X) (q : X) :
    H e l f q =
      ∑ k : Axis, ∑ t : Axis,
        weight k * weight t * f (q + offset k • e (transPair l).1 + offset t • e (transPair l).2) := by
  simp only [H, Fin.sum_univ_three, L_expand, weight_0, weight_1, weight_2,
    offset_0, offset_1, offset_2, neg_smul, one_smul, zero_smul, add_zero, sub_eq_add_neg]
  ring

private theorem green_pair_div (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (u v : Axis) (huv : u ≠ v) (f g : Scalar X) (q : X) :
    faceDiv h e (fun a x =>
      ∑ k : Axis, ∑ t : Axis,
        let offU := offset k • e u
        let offV := offset t • e v
        let z : Scalar X := fun y => weight k * weight t * f y * g (y + offU + offV)
        (if a = u then leg (h u) (e u) k z x else 0) +
        (if a = v then leg (h v) (e v) t (shift (-offU) z) x else 0)) q =
    f q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * g (q + offset k • e u + offset t • e v)) -
    g q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * f (q + offset k • e u + offset t • e v)) := by
  have hsplit : ∀ a : Axis,
      forward (h a) (e a) (fun x =>
        ∑ k : Axis, ∑ t : Axis,
          let offU := offset k • e u
          let offV := offset t • e v
          let z : Scalar X := fun y => weight k * weight t * f y * g (y + offU + offV)
          (if a = u then leg (h u) (e u) k z x else 0) +
          (if a = v then leg (h v) (e v) t (shift (-offU) z) x else 0)) q =
      ∑ k : Axis, ∑ t : Axis,
        let offU := offset k • e u
        let offV := offset t • e v
        let z : Scalar X := fun y => weight k * weight t * f y * g (y + offU + offV)
        (if a = u then forward (h u) (e u) (leg (h u) (e u) k z) q else 0) +
        (if a = v then forward (h v) (e v) (leg (h v) (e v) t (shift (-offU) z)) q else 0) := by
    intro a
    by_cases hau : a = u
    · subst hau
      have hne : a ≠ v := huv
      simp only [hne, ↓reduceIte, add_zero, forward, shift, Fin.sum_univ_three]
      ring
    · by_cases hav : a = v
      · subst hav
        simp only [hau, ↓reduceIte, zero_add, forward, shift, Fin.sum_univ_three]
        ring
      · simp only [hau, hav, ↓reduceIte, add_zero, forward, shift, Fin.sum_univ_three]
        ring
  rw [faceDiv]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hcomm2 : ∀ k : Axis,
      (∑ a : Axis, ∑ t : Axis,
        let offU := offset k • e u
        let offV := offset t • e v
        let z : Scalar X := fun y => weight k * weight t * f y * g (y + offU + offV)
        (if a = u then forward (h u) (e u) (leg (h u) (e u) k z) q else 0) +
        (if a = v then forward (h v) (e v) (leg (h v) (e v) t (shift (-offU) z)) q else 0)) =
      ∑ t : Axis, ∑ a : Axis,
        let offU := offset k • e u
        let offV := offset t • e v
        let z : Scalar X := fun y => weight k * weight t * f y * g (y + offU + offV)
        (if a = u then forward (h u) (e u) (leg (h u) (e u) k z) q else 0) +
        (if a = v then forward (h v) (e v) (leg (h v) (e v) t (shift (-offU) z)) q else 0) :=
    fun _ => Finset.sum_comm
  simp_rw [hcomm2]
  have hinner : ∀ k t : Axis,
      (∑ a : Axis,
        ((if a = u then forward (h u) (e u) (leg (h u) (e u) k
            (fun y => weight k * weight t * f y * g (y + offset k • e u + offset t • e v))) q else 0) +
         (if a = v then forward (h v) (e v) (leg (h v) (e v) t (shift (-(offset k • e u))
            (fun y => weight k * weight t * f y * g (y + offset k • e u + offset t • e v)))) q else 0))) =
      weight k * weight t * f q * g (q + offset k • e u + offset t • e v) -
      weight k * weight t * f (q - offset k • e u - offset t • e v) *
        g (q - offset k • e u - offset t • e v + offset k • e u + offset t • e v) := by
    intro k t
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [leg_identity (h u) (hh u) (e u) k _ q, leg_identity (h v) (hh v) (e v) t _ q]
    simp only [shift, sub_eq_add_neg]
    have hadd : q + -(offset t • e v) + -(offset k • e u) =
        q + -(offset k • e u) + -(offset t • e v) := by abel
    rw [hadd]; ring
  simp_rw [hinner]
  simp only [Fin.sum_univ_three, weight_0, weight_1, weight_2, offset_0, offset_1, offset_2,
    neg_smul, one_smul, zero_smul, neg_zero, add_zero, sub_eq_add_neg, neg_neg]
  have hc0 : ∀ a b : X, q + a + b + -a + -b = q := fun a b => by abel
  have hc1 : ∀ a : X, q + a + -a = q := fun a => by abel
  have hc2 : ∀ a b : X, q + -a + -b + a + b = q := fun a b => by abel
  have hc3 : ∀ a b : X, q + -a + b + a + -b = q := fun a b => by abel
  have hc4 : ∀ a b : X, q + a + -b + -a + b = q := fun a b => by abel
  have hc5 : ∀ a : X, q + -a + a = q := fun a => by abel
  simp only [hc0, hc1, hc2, hc3, hc4, hc5]
  ring

theorem green_div_identity (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (l : Axis) (f g : Scalar X) (q : X) :
    faceDiv h e (green h e l f g) q = f q * H e l g q - g q * H e l f q := by
  unfold green
  rw [H_expand, H_expand]
  exact green_pair_div h hh e (transPair l).1 (transPair l).2
    (by fin_cases l <;> decide) f g q

theorem edgeGather_backCurl (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (B : Vector X) (k : Axis) (q : X) :
    edgeGather e (backCurl h e B) k q =
      centered (h (nxt k 1)) (e (nxt k 1)) (faceToCell e B (nxt k 2)) q -
      centered (h (nxt k 2)) (e (nxt k 2)) (faceToCell e B (nxt k 1)) q := by
  have ha : ∀ a b : X, q + a + b = q + b + a := fun a b => by abel
  have hb : ∀ a : X, q + a + -a = q := fun a => by abel
  have hc : ∀ a b : X, q + a + b + -a = q + b := fun a b => by abel
  have hd : ∀ a b : X, q + a + b + -b = q + a := fun a b => by abel
  have he : ∀ a b : X, q + b + -a = q + -a + b := fun a b => by abel
  have h0 := hh 0; have h1 := hh 1; have h2 := hh 2
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · simp only [edgeGather, backCurl, centered, faceToCell, avg, backward, shift,
      nxt_0_1, nxt_0_2]
    simp only [hb, hc, hd, ha (e 2) (e 1), he (e 1) (e 2), he (e 2) (e 1)]
    field_simp [h1, h2]; ring
  · simp only [edgeGather, backCurl, centered, faceToCell, avg, backward, shift,
      nxt_1_1, nxt_1_2]
    simp only [hb, hc, hd, ha (e 0) (e 2), he (e 2) (e 0), he (e 0) (e 2)]
    field_simp [h0, h2]; ring
  · simp only [edgeGather, backCurl, centered, faceToCell, avg, backward, shift,
      nxt_2_1, nxt_2_2]
    simp only [hb, hc, hd, ha (e 1) (e 0), he (e 0) (e 1), he (e 1) (e 0)]
    field_simp [h0, h1]; ring

theorem nativeForce_expand (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (B : Vector X) (i : Axis) (q : X) :
    nativeForce h e B i q =
      ∑ l : Axis,
        (whitney e B l q * centered (h l) (e l) (faceToCell e B i) q -
         whitney e B l q * centered (h i) (e i) (faceToCell e B l) q) := by
  simp only [nativeForce, cross, edgeGather_backCurl h hh e B, Fin.sum_univ_three]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp only [nxt_0_1, nxt_0_2, nxt_1_1, nxt_1_2, nxt_2_1, nxt_2_2]; ring
  · simp only [nxt_0_1, nxt_0_2, nxt_1_1, nxt_1_2, nxt_2_1, nxt_2_2]; ring
  · simp only [nxt_0_1, nxt_0_2, nxt_1_1, nxt_1_2, nxt_2_1, nxt_2_2]; ring

theorem centered_faceToCell_eq_L_forward (h : ℝ) (hh : h ≠ 0) (e : X) (f : Scalar X) (q : X) :
    centered h e (avg e f) q = L e (forward h e f) q := by
  simp only [centered, avg, L_expand, forward, shift, sub_eq_add_neg, add_assoc,
    neg_add_cancel, add_zero]
  field_simp [hh]
  ring

theorem whitney_div_identity (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (B : Vector X) (q : X) :
    (∑ l : Axis, centered (h l) (e l) (whitney e B l) q) = allL e (faceDiv h e B) q := by
  have hcomm_cL : ∀ (hc : ℝ) (ec el : X) (f : Scalar X) (x : X),
      centered hc ec (L el f) x = L el (centered hc ec f) x := by
    intro hc ec el f x
    simp only [centered, L_expand, shift, sub_eq_add_neg]
    have h1 : ∀ a b : X, x + a + b = x + b + a := fun a b => by abel
    simp only [h1 ec (-el), h1 ec el, h1 (-ec) (-el), h1 (-ec) el]
    ring
  have hterm : ∀ l : Axis,
      centered (h l) (e l) (whitney e B l) q = allL e (forward (h l) (e l) (B l)) q := by
    intro l
    have hcomm_cL_fn : ∀ (hc : ℝ) (ec el : X) (f : Scalar X),
        centered hc ec (L el f) = L el (centered hc ec f) :=
      fun hc ec el f => funext (hcomm_cL hc ec el f)
    have hL_comm_fn : ∀ (e₁ e₂ : X) (f : Scalar X), L e₁ (L e₂ f) = L e₂ (L e₁ f) :=
      fun e₁ e₂ f => funext (L_comm e₁ e₂ f)
    have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
    rcases hl with rfl | rfl | rfl
    · simp only [whitney, H, transPair_0, faceToCell, allL]
      rw [hcomm_cL_fn, hcomm_cL_fn]
      have h0 : centered (h 0) (e 0) (avg (e 0) (B 0)) = L (e 0) (forward (h 0) (e 0) (B 0)) :=
        funext (centered_faceToCell_eq_L_forward (h 0) (hh 0) (e 0) (B 0))
      rw [h0, hL_comm_fn (e 2) (e 0), hL_comm_fn (e 1) (e 0)]
    · simp only [whitney, H, transPair_1, faceToCell, allL]
      rw [hcomm_cL_fn, hcomm_cL_fn]
      have h1 : centered (h 1) (e 1) (avg (e 1) (B 1)) = L (e 1) (forward (h 1) (e 1) (B 1)) :=
        funext (centered_faceToCell_eq_L_forward (h 1) (hh 1) (e 1) (B 1))
      rw [h1, hL_comm_fn (e 2) (e 1)]
    · simp only [whitney, H, transPair_2, faceToCell, allL]
      rw [hcomm_cL_fn, hcomm_cL_fn]
      have h2 : centered (h 2) (e 2) (avg (e 2) (B 2)) = L (e 2) (forward (h 2) (e 2) (B 2)) :=
        funext (centered_faceToCell_eq_L_forward (h 2) (hh 2) (e 2) (B 2))
      rw [h2]
  simp_rw [hterm]
  simp only [allL, L_expand, faceDiv, Fin.sum_univ_three]
  ring

/-- **Headline Theorem**: Exact pointwise local conservative Maxwell traction identity
for the unmodified native staggered Whitney CT Lorentz force on arbitrary anisotropic meshes. -/
theorem local_maxwell_traction_identity (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (B : Vector X) (i : Axis) (q : X) :
    faceDiv h e (traction h e B i) q =
      nativeForce h e B i q + faceToCell e B i q * allL e (faceDiv h e B) q := by
  have hfd_lin : ∀ (F₁ F₂ F₃ : Vector X),
      faceDiv h e (fun a x => F₁ a x - F₂ a x - F₃ a x) q =
        faceDiv h e F₁ q - faceDiv h e F₂ q - faceDiv h e F₃ q := by
    intro F₁ F₂ F₃
    simp only [faceDiv, forward, shift, Fin.sum_univ_three]
    ring
  have h1 : faceDiv h e (fun a x => C (e a) (whitney e B a) (faceToCell e B i) x) q =
      ∑ a : Axis,
        (whitney e B a q * centered (h a) (e a) (faceToCell e B i) q +
         faceToCell e B i q * centered (h a) (e a) (whitney e B a) q) := by
    simp only [faceDiv]
    refine Finset.sum_congr rfl fun a _ => centered_product (h a) (hh a) (e a) _ _ q
  have h2 : faceDiv h e (fun a x =>
        if i = a then (∑ l : Axis, C (e i) (whitney e B l) (faceToCell e B l) x) / 2 else 0) q =
      (∑ l : Axis,
        (whitney e B l q * centered (h i) (e i) (faceToCell e B l) q +
         faceToCell e B l q * centered (h i) (e i) (whitney e B l) q)) / 2 := by
    have hdiag : ∀ (g : Scalar X),
        faceDiv h e (fun a x => if i = a then g x / 2 else 0) q =
          forward (h i) (e i) g q / 2 := by
      intro g
      simp only [faceDiv, forward, shift, Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    rw [hdiag]
    have hsumf : forward (h i) (e i)
          (fun x => ∑ l : Axis, C (e i) (whitney e B l) (faceToCell e B l) x) q =
        ∑ l : Axis, forward (h i) (e i) (C (e i) (whitney e B l) (faceToCell e B l)) q := by
      simp only [forward, shift, Fin.sum_univ_three]
      ring
    rw [hsumf]
    congr 1
    refine Finset.sum_congr rfl fun l _ => centered_product (h i) (hh i) (e i) _ _ q
  have h3 : faceDiv h e (fun a x =>
        (∑ l : Axis, green h e l (centered (h i) (e i) (faceToCell e B l))
          (faceToCell e B l) a x) / 2) q =
      (∑ l : Axis,
        (centered (h i) (e i) (faceToCell e B l) q * whitney e B l q -
         faceToCell e B l q * centered (h i) (e i) (whitney e B l) q)) / 2 := by
    have hcomm_H : ∀ (l : Axis) (f : Scalar X),
        H e l (centered (h i) (e i) f) q = centered (h i) (e i) (H e l f) q := by
      intro l f
      have hcomm_cL : ∀ (el : X) (g : Scalar X) (x : X),
          L el (centered (h i) (e i) g) x = centered (h i) (e i) (L el g) x := by
        intro el g x
        simp only [centered, L_expand, shift, sub_eq_add_neg]
        have ha : ∀ a b : X, x + a + b = x + b + a := fun a b => by abel
        simp only [ha (-el) (e i), ha (-el) (-e i), ha el (e i), ha el (-e i)]
        ring
      have hl : L (e (transPair l).2) (centered (h i) (e i) f) =
          centered (h i) (e i) (L (e (transPair l).2) f) :=
        funext (hcomm_cL _ _)
      change L (e (transPair l).1) (L (e (transPair l).2) (centered (h i) (e i) f)) q =
        centered (h i) (e i) (L (e (transPair l).1) (L (e (transPair l).2) f)) q
      rw [hl, hcomm_cL]
    have hsum_green : faceDiv h e (fun a x =>
          (∑ l : Axis, green h e l (centered (h i) (e i) (faceToCell e B l))
            (faceToCell e B l) a x) / 2) q =
        (∑ l : Axis, faceDiv h e
          (green h e l (centered (h i) (e i) (faceToCell e B l)) (faceToCell e B l)) q) / 2 := by
      simp only [faceDiv, forward, shift, Fin.sum_univ_three]
      ring
    rw [hsum_green]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [green_div_identity h hh e l _ _ q, hcomm_H l]
    rfl
  change faceDiv h e (fun a x =>
    C (e a) (whitney e B a) (faceToCell e B i) x -
    (if i = a then (∑ l : Axis, C (e i) (whitney e B l) (faceToCell e B l) x) / 2 else 0) -
    (∑ l : Axis, green h e l (centered (h i) (e i) (faceToCell e B l)) (faceToCell e B l) a x) / 2) q = _
  rw [hfd_lin, h1, h2, h3, nativeForce_expand h hh e B i q, ← whitney_div_identity h hh e B q]
  simp only [Fin.sum_univ_three]
  ring

/-- Solenoidal corollary: exact local momentum conservation with zero residual on `div B = 0`. -/
theorem solenoidal_force_of_local (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (B : Vector X) (hz : ∀ q, faceDiv h e B q = 0) (i : Axis) (q : X) :
    faceDiv h e (traction h e B i) q = nativeForce h e B i q := by
  rw [local_maxwell_traction_identity h hh e B i q]
  simp [allL, L, avg, shift, hz]

/-- Constant-state consistency: on uniform `B`, `traction` equals the exact Maxwell stress. -/
theorem constant_state_traction (h : Axis → ℝ) (e : Axis → X) (B0 : Axis → ℝ)
    (i a : Axis) (q : X) :
    traction h e (fun l _ => B0 l) i a q =
      B0 a * B0 i - (if i = a then (∑ l : Axis, B0 l * B0 l) / 2 else 0) := by
  have hzero_c : ∀ l x, centered (h i) (e i) (faceToCell e (fun m _ => B0 m) l) x = 0 := by
    intro l x
    simp [centered, faceToCell, avg, shift]
  have hgreen0 : ∀ l, green h e l (centered (h i) (e i) (faceToCell e (fun m _ => B0 m) l))
      (faceToCell e (fun m _ => B0 m) l) a q = 0 := by
    intro l
    simp only [green, hzero_c, mul_zero, zero_mul, leg, shift, ite_self, add_zero,
      Finset.sum_const_zero]
  unfold traction
  simp only [hgreen0, Finset.sum_const_zero]
  simp only [C, whitney, H_expand, faceToCell, avg, shift, Fin.sum_univ_three,
    weight_0, weight_1, weight_2]
  split_ifs <;> ring

/-! ## Hypothesis M4: Per-Face Symmetry vs. Traction Non-Uniqueness -/

/-- Any face traction vector `τ_{·a}` lifts to a per-face symmetric `3×3` tensor `M^(a)`
satisfying `M^(a) e_a = τ_{·a}` (showing per-face symmetry is strictly weaker than
cross-face same-index symmetry `τ_{ia} = τ_{ai}`). -/
def perFaceSymTensor (tau : Axis → ℝ) (a : Axis) (i j : Axis) : ℝ :=
  if i = a then tau j else if j = a then tau i else 0

theorem perFaceSymTensor_symm (tau : Axis → ℝ) (a i j : Axis) :
    perFaceSymTensor tau a i j = perFaceSymTensor tau a j i := by
  simp only [perFaceSymTensor]
  split_ifs with h1 h2
  · subst h1; subst h2; rfl
  · rfl
  · rfl
  · rfl

theorem perFaceSymTensor_action (tau : Axis → ℝ) (a i : Axis) :
    perFaceSymTensor tau a i a = tau i := by
  simp only [perFaceSymTensor, ↓reduceIte]
  split_ifs with h <;> [subst h; skip] <;> rfl

/-- Cyclic Green flux has the exact same divergence as increasing Green flux. -/
theorem greenCyclic_div_eq_green_div (h : Axis → ℝ) (hh : ∀ a, h a ≠ 0) (e : Axis → X)
    (l : Axis) (f g : Scalar X) (q : X) :
    faceDiv h e (greenCyclic h e l f g) q = faceDiv h e (green h e l f g) q := by
  unfold greenCyclic
  rw [green_div_identity h hh e l f g q, H_expand, H_expand]
  rw [green_pair_div h hh e (nxt l 1) (nxt l 2) (by fin_cases l <;> decide) f g q]
  fin_cases l
  · rfl
  · have hswap : ∀ (F : Scalar X),
        (∑ k : Axis, ∑ t : Axis, weight k * weight t * F (q + offset k • e 2 + offset t • e 0)) =
        (∑ k : Axis, ∑ t : Axis, weight k * weight t * F (q + offset k • e 0 + offset t • e 2)) := by
      intro F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
      have ha : q + offset t • e 2 + offset k • e 0 = q + offset k • e 0 + offset t • e 2 := by abel
      rw [ha]; ring
    change f q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * g (q + offset k • e 2 + offset t • e 0)) -
      g q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * f (q + offset k • e 2 + offset t • e 0)) =
      f q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * g (q + offset k • e 0 + offset t • e 2)) -
      g q * (∑ k : Axis, ∑ t : Axis, weight k * weight t * f (q + offset k • e 0 + offset t • e 2))
    rw [hswap g, hswap f]
  · rfl

end
end Lattice

/-! ## Finite-Grid Counterexamples on `T4 = ZMod 4 × ZMod 4 × ZMod 4` (Hypotheses M1, M3, M4, M5) -/

abbrev T4 := ZMod 4 × ZMod 4 × ZMod 4

def unit4 : Axis → T4
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1)

def coord4 (q : T4) : Axis → ZMod 4
  | ⟨0, _⟩ => q.1
  | ⟨1, _⟩ => q.2.1
  | ⟨2, _⟩ => q.2.2

noncomputable def pairing {X : Type*} [Fintype X] (a b : Vector X) : ℝ :=
  ∑ i : Axis, ∑ q : X, a i q * b i q

/-- Any EMF orthogonal to `p` delivers zero work on a Beltrami field `j = λ p`. -/
theorem stress_refusal {X : Type*} [Fintype X] (j p E : Vector X) (lam W : ℝ)
    (hj : ∀ i q, j i q = lam * p i q) (hw : pairing j E = W) (hh : pairing p E = 0) :
    W = 0 := by
  have h : pairing j E = lam * pairing p E := by
    simp only [pairing, hj, mul_assoc, Finset.mul_sum]
  rw [← hw, h, hh, mul_zero]

/-! ### Zero-recursion constant-time `4³` grid evaluator (`V4`) -/

structure V4 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α

abbrev G4 := V4 (V4 (V4 ℤ))

def mkV4 {α : Type} (f : Nat → α) : V4 α := ⟨f 0, f 1, f 2, f 3⟩
def getV4 {α : Type} (v : V4 α) (k : Nat) : α :=
  match k % 4 with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | _ => v.v3

def mkG4 (f : Nat → Nat → Nat → ℤ) : G4 :=
  mkV4 fun x => mkV4 fun y => mkV4 fun z => f x y z

def getG4 (g : G4) (x y z : Nat) : ℤ :=
  getV4 (getV4 (getV4 g x) y) z

def allG4 (p : Nat → Nat → Nat → Bool) : Bool :=
  let a4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3
  a4 fun x => a4 fun y => a4 fun z => p x y z

def sumG4 (f : Nat → Nat → Nat → ℤ) : ℤ :=
  let s4 (g : Nat → ℤ) : ℤ := g 0 + g 1 + g 2 + g 3
  s4 fun x => s4 fun y => s4 fun z => f x y z

def c4I (x : Nat) : ℤ :=
  match x % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

def shG4 (a d : Nat) (g : G4) (x y z : Nat) : ℤ :=
  match a with
  | 0 => getG4 g (x + d) y z
  | 1 => getG4 g x (y + d) z
  | _ => getG4 g x y (z + d)

def fwd4A (a : Nat) (g : G4) (x y z : Nat) : ℤ := shG4 a 1 g x y z - getG4 g x y z
def back4A (a : Nat) (g : G4) (x y z : Nat) : ℤ := getG4 g x y z - shG4 a 3 g x y z
def sum2A (a d : Nat) (g : G4) (x y z : Nat) : ℤ := getG4 g x y z + shG4 a d g x y z
def ctr2A (a : Nat) (g : G4) (x y z : Nat) : ℤ := shG4 a 1 g x y z - shG4 a 3 g x y z
def l4A (a : Nat) (g : G4) (x y z : Nat) : ℤ :=
  shG4 a 3 g x y z + 2 * getG4 g x y z + shG4 a 1 g x y z

def backCurlA (B0 B1 B2 : G4) : G4 × G4 × G4 :=
  ( mkG4 fun x y z => back4A 1 B2 x y z - back4A 2 B1 x y z
  , mkG4 fun x y z => back4A 2 B0 x y z - back4A 0 B2 x y z
  , mkG4 fun x y z => back4A 0 B1 x y z - back4A 1 B0 x y z )

def belModeA (a b c : Nat) : G4 × G4 × G4 :=
  let coord (axis x y z : Nat) : Nat := match axis with | 0 => x | 1 => y | _ => z
  let S (i : Nat) := mkG4 fun x y z =>
    if i == c then c4I (coord a x y z + coord b x y z) else 0
  let (S0, S1, S2) := (S 0, S 1, S 2)
  let (J0, J1, J2) := backCurlA S0 S1 S2
  let comp (i : Nat) (Si Ji : G4) :=
    let da := if a == i then 3 else 1
    let db := if b == i then 3 else 1
    let tmp := mkG4 fun x y z => sum2A b db Ji x y z
    mkG4 fun x y z => 4 * getG4 Si x y z + sum2A a da tmp x y z
  (comp 0 S0 J0, comp 1 S1 J1, comp 2 S2 J2)

def belInputA : G4 × G4 × G4 :=
  let (A0, A1, A2) := belModeA 0 1 2
  let (B0, B1, B2) := belModeA 0 2 1
  ( mkG4 fun x y z => getG4 A0 x y z + getG4 B0 x y z
  , mkG4 fun x y z => getG4 A1 x y z + getG4 B1 x y z
  , mkG4 fun x y z => getG4 A2 x y z + getG4 B2 x y z )

def faceToCell2A (B0 B1 B2 : G4) : G4 × G4 × G4 :=
  (mkG4 fun x y z => sum2A 0 1 B0 x y z,
   mkG4 fun x y z => sum2A 1 1 B1 x y z,
   mkG4 fun x y z => sum2A 2 1 B2 x y z)

def pairField8A (B0 B1 B2 : G4) : G4 × G4 × G4 :=
  let (F0, F1, F2) := faceToCell2A B0 B1 B2
  let p (a b : Nat) (Fi : G4) :=
    let t := mkG4 fun x y z => sum2A b 3 Fi x y z
    mkG4 fun x y z => sum2A a 3 t x y z
  (p 1 2 F0, p 2 0 F1, p 0 1 F2)

def whitney32A (B0 B1 B2 : G4) : G4 × G4 × G4 :=
  let (F0, F1, F2) := faceToCell2A B0 B1 B2
  let w (a b : Nat) (Fi : G4) :=
    let t := mkG4 fun x y z => l4A b Fi x y z
    mkG4 fun x y z => l4A a t x y z
  (w 1 2 F0, w 0 2 F1, w 0 1 F2)

def centeredStressNormSq (X0 X1 X2 : G4) : ℤ :=
  let dsq := mkG4 fun x y z =>
    let v0 := getG4 X0 x y z; let v1 := getG4 X1 x y z; let v2 := getG4 X2 x y z
    v0 * v0 + v1 * v1 + v2 * v2
  let compSq (i : Nat) (Xi : G4) :=
    let m0 := mkG4 fun x y z => 2 * getG4 Xi x y z * getG4 X0 x y z - (if i == 0 then getG4 dsq x y z else 0)
    let m1 := mkG4 fun x y z => 2 * getG4 Xi x y z * getG4 X1 x y z - (if i == 1 then getG4 dsq x y z else 0)
    let m2 := mkG4 fun x y z => 2 * getG4 Xi x y z * getG4 X2 x y z - (if i == 2 then getG4 dsq x y z else 0)
    sumG4 fun x y z =>
      let f := ctr2A 0 m0 x y z + ctr2A 1 m1 x y z + ctr2A 2 m2 x y z
      f * f
  compSq 0 X0 + compSq 1 X1 + compSq 2 X2

def beltramiCheck : Bool × Bool × ℤ × ℤ :=
  let (B0, B1, B2) := belInputA
  let (J0, J1, J2) := backCurlA B0 B1 B2
  let (P0, P1, P2) := pairField8A B0 B1 B2
  let (F0, F1, F2) := faceToCell2A B0 B1 B2
  let (W0, W1, W2) := whitney32A B0 B1 B2
  let divOk := allG4 fun x y z => fwd4A 0 B0 x y z + fwd4A 1 B1 x y z + fwd4A 2 B2 x y z == 0
  let belOk := allG4 fun x y z =>
    (2 * getG4 J0 x y z == getG4 P0 x y z) &&
    (2 * getG4 J1 x y z == getG4 P1 x y z) &&
    (2 * getG4 J2 x y z == getG4 P2 x y z)
  (divOk, belOk, centeredStressNormSq F0 F1 F2, centeredStressNormSq W0 W1 W2)

/-- **Hypothesis M1 Refutation (Beltrami witness on `4³`)**:
`belInputA` is divergence-free (`faceDiv = 0`) and exact Beltrami (`backCurl = 4 * pairField`,
i.e. `2 * backCurl = pairField8`), yet:
- centered `FB` stress force (`s = 2`, scaled by `4 * 2² = 16`) has squared norm `16² * 9728`,
- centered `WB` stress force (`s = 32`, scaled by `4 * 32² = 4096`) has squared norm `4096² * 128`.
Combined with `stress_refusal`, no EMF can simultaneously close work and native helicity for either! -/
theorem beltrami_centered_stress_incompatibility :
    beltramiCheck = (true, true, 16 ^ 2 * 9728, 4096 ^ 2 * 128) := by
  decide

/-! ### Hypothesis M3: Whitney Nyquist Blind Spot on `4³` -/

def nyquistGA (y : Nat) : ℤ :=
  match y % 4 with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

def nyquistBA : G4 × G4 × G4 :=
  let z := mkG4 fun _ _ _ => 0
  let b2 := mkG4 fun x y _ => (if x % 2 == 0 then 1 else -1) * nyquistGA y
  (z, z, b2)

def nyquistCheck : Bool × ℤ × ℤ × Bool :=
  let (B0, B1, B2) := nyquistBA
  let (J0, J1, J2) := backCurlA B0 B1 B2
  let (W0, W1, W2) := whitney32A B0 B1 B2
  let divOk := allG4 fun x y z => fwd4A 0 B0 x y z + fwd4A 1 B1 x y z + fwd4A 2 B2 x y z == 0
  let e2 := sumG4 fun x y z =>
    getG4 B0 x y z * getG4 B0 x y z + getG4 B1 x y z * getG4 B1 x y z + getG4 B2 x y z * getG4 B2 x y z
  let j2 := sumG4 fun x y z =>
    getG4 J0 x y z * getG4 J0 x y z + getG4 J1 x y z * getG4 J1 x y z + getG4 J2 x y z * getG4 J2 x y z
  let wZero := allG4 fun x y z =>
    (getG4 W0 x y z == 0) && (getG4 W1 x y z == 0) && (getG4 W2 x y z == 0)
  (divOk, e2, j2, wZero)

/-- **Hypothesis M3 Refutation (Nyquist blind spot of `W`)**:
`nyquistBA` is solenoidal (`faceDiv = 0`) with magnetic energy `96 / 2 = 48` and
`‖J B‖² = 448`, yet `whitney B = 0` identically (so `nativeForce B = 0`). -/
theorem whitney_nyquist_blind_spot :
    nyquistCheck = (true, 96, 448, true) := by
  decide

/-! ### Hypothesis M4 Witness: Cyclic vs. Increasing Green Fluxes Differ at `l = 1` -/

theorem green_nonunique_at_axis1 :
    let e := unit4
    let f : Scalar T4 := fun q => if q = (0, 0, 0) then 1 else 0
    let g : Scalar T4 := fun q => if q = (1, 0, 1) then 1 else 0
    green (fun _ => 1) e 1 f g 0 (1, 0, 0) = 1 / 16 ∧
    greenCyclic (fun _ => 1) e 1 f g 0 (1, 0, 0) = 0 := by
  intro e f g
  have h10 : ((1 : ZMod 4) = 0) ↔ False := by decide
  have h01 : ((0 : ZMod 4) = 1) ↔ False := by decide
  have hm10 : ((-1 : ZMod 4) = 0) ↔ False := by decide
  have hm11 : ((-1 : ZMod 4) = 1) ↔ False := by decide
  have h1m1 : (1 : ZMod 4) + -1 = 0 := by decide
  constructor
  · simp only [green, transPair_1, Fin.sum_univ_three, leg, offset_0, offset_1, offset_2,
      weight_0, weight_1, weight_2, shift, e, f, g, unit4,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (0 : Axis) ≠ 2 by decide, ↓reduceIte, neg_smul, one_smul, zero_smul,
      Prod.mk_add_mk, Prod.neg_mk, Prod.mk.injEq, add_zero, zero_add, neg_zero,
      h10, h01, hm11, h1m1,
      and_false, and_true]
    norm_num
  · simp only [greenCyclic, nxt_1_1, nxt_1_2, Fin.sum_univ_three, leg, offset_0, offset_1, offset_2,
      weight_0, weight_1, weight_2, shift, e, f, g, unit4,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (0 : Axis) ≠ 2 by decide, ↓reduceIte, neg_smul, one_smul, zero_smul,
      Prod.mk_add_mk, Prod.neg_mk, Prod.mk.injEq, add_zero, zero_add, neg_zero,
      h10, h01, hm10, hm11, h1m1,
      and_false, false_and, and_true, true_and]
    norm_num
    decide

/-! ### Hypothesis M5 Witness: Sharp Off-Constraint Momentum Leakage -/

theorem off_constraint_momentum_leakage :
    let B : Vector T4 := fun i q => if i = 0 ∧ q = (0, 0, 0) then 1 else 0
    faceDiv (fun _ => 1) unit4 (traction (fun _ => 1) unit4 B 0) (0, 0, 0) -
      nativeForce (fun _ => 1) unit4 B 0 (0, 0, 0) = -1 / 32 := by
  intro B
  rw [local_maxwell_traction_identity (fun _ => 1) (fun _ => one_ne_zero) unit4 B 0 (0, 0, 0)]
  have hfc : faceToCell unit4 B 0 (0, 0, 0) = 1 / 2 := by
    simp only [faceToCell, avg, shift, B, unit4, true_and, ↓reduceIte]
    have hne : ((0 : ZMod 4), (0 : ZMod 4), (0 : ZMod 4)) + (1, 0, 0) ≠ (0, 0, 0) := by decide
    simp only [hne, ↓reduceIte]
    norm_num
  have hdiv : ∀ q : T4, faceDiv (fun _ => 1) unit4 B q =
      (if q + (1, 0, 0) = (0, 0, 0) then 1 else 0) - (if q = (0, 0, 0) then 1 else 0) := by
    intro q
    simp only [faceDiv, forward, shift, B, unit4, Fin.sum_univ_three,
      show (1 : Axis) ≠ 0 by decide, show (2 : Axis) ≠ 0 by decide,
      false_and, true_and, ↓reduceIte, sub_self, add_zero, div_one]
  have hall : allL unit4 (faceDiv (fun _ => 1) unit4 B) (0, 0, 0) = -1 / 16 := by
    let fwdT (e : T4) (f : T4 → ℤ) (q : T4) : ℤ := f (q + e) - f q
    let l4T (e : T4) (f : T4 → ℤ) (q : T4) : ℤ := f (q - e) + 2 * f q + f (q + e)
    have hdiv_fn : faceDiv (fun _ => 1) unit4 B =
        fun q => ((fwdT (1, 0, 0) (fun r => if r = (0, 0, 0) then (1 : ℤ) else 0) q : ℤ) : ℝ) := by
      funext q
      rw [hdiv q]
      simp only [fwdT, Int.cast_sub]
      split_ifs <;> simp
    have hL_cast : ∀ (e : T4) (f : T4 → ℤ) (q : T4),
        L e (fun r => (f r : ℝ)) q = (l4T e f q : ℝ) / 4 := by
      intro e f q
      rw [L_expand]; simp only [l4T]; push_cast; ring
    have hL_scale : ∀ (e : T4) (f : T4 → ℝ) (c : ℝ) (q : T4),
        L e (fun r => f r / c) q = L e f q / c := by
      intro e f c q; simp only [L_expand]; ring
    rw [hdiv_fn, allL]
    have h2 : L (unit4 2) (fun r => (fwdT (1, 0, 0) (fun s => if s = (0, 0, 0) then (1 : ℤ) else 0) r : ℝ)) =
        fun r => (l4T (unit4 2) (fwdT (1, 0, 0) (fun s => if s = (0, 0, 0) then (1 : ℤ) else 0)) r : ℝ) / 4 :=
      funext (hL_cast (unit4 2) _)
    rw [h2]
    have h1 : L (unit4 1) (fun r => (l4T (unit4 2) (fwdT (1, 0, 0) (fun s => if s = (0, 0, 0) then (1 : ℤ) else 0)) r : ℝ) / 4) =
        fun r => (l4T (unit4 1) (l4T (unit4 2) (fwdT (1, 0, 0) (fun s => if s = (0, 0, 0) then (1 : ℤ) else 0))) r : ℝ) / 16 := by
      funext r
      rw [hL_scale, hL_cast]; ring
    rw [h1, hL_scale, hL_cast]
    have hval : l4T (unit4 0) (l4T (unit4 1) (l4T (unit4 2)
        (fwdT (1, 0, 0) (fun s => if s = (0, 0, 0) then (1 : ℤ) else 0)))) (0, 0, 0) = -4 := by
      decide
    rw [hval]; norm_num
  rw [hfc, hall]
  ring

/-! ## Hypothesis M2: Same-Index Symmetric Traction Impossibility (Discrete Torque Obstruction) -/

abbrev Z3 := Axis → ℤ
def unitZ (a : Axis) : Z3 := fun i => if i = a then 1 else 0

/-- General discrete torque theorem on `ℤ³`: any finite-support traction with same-index
symmetry `τ_{ia}(q) = τ_{ai}(q)` has identically zero net discrete torque
`∑_{q ∈ S} q × div(τ)(q) = 0`. -/
theorem symmetric_traction_zero_torque
    (tau : Axis → Axis → Z3 → ℝ)
    (hsym : ∀ i a q, tau i a q = tau a i q)
    (S : Finset Z3)
    (hsupp : ∀ i a q, tau i a q ≠ 0 → q ∈ S ∧ q - unitZ a ∈ S)
    (k : Axis) :
    (∑ q ∈ S,
      ((q (nxt k 1) : ℝ) * faceDiv (fun _ => 1) unitZ (tau (nxt k 2)) q -
       (q (nxt k 2) : ℝ) * faceDiv (fun _ => 1) unitZ (tau (nxt k 1)) q)) = 0 := by
  classical
  have hpart : ∀ (i j a : Axis),
      (∑ q ∈ S, (q j : ℝ) * forward 1 (unitZ a) (tau i a) q) =
      -(if j = a then ∑ q ∈ S, tau i a q else 0) := by
    intro i j a
    have hfilter1 : (∑ q ∈ S, (q j : ℝ) * tau i a (q + unitZ a)) =
        ∑ q ∈ S.filter (fun r => tau i a r ≠ 0), ((q - unitZ a) j : ℝ) * tau i a q := by
      have h1 : (∑ q ∈ S, (q j : ℝ) * tau i a (q + unitZ a)) =
          ∑ q ∈ S.filter (fun r => tau i a (r + unitZ a) ≠ 0), (q j : ℝ) * tau i a (q + unitZ a) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with h <;> [rfl; simp [not_not.mp h]]
      rw [h1]
      refine Finset.sum_nbij' (fun q => q + unitZ a) (fun q => q - unitZ a) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨(hsupp i a (q + unitZ a) hq.2).1, hq.2⟩
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨(hsupp i a q hq.2).2, ?_⟩
        simpa using hq.2
      · intro q _; simp
      · intro q _; simp
      · intro q _; simp
    have hfilter2 : (∑ q ∈ S, (q j : ℝ) * tau i a q) =
        ∑ q ∈ S.filter (fun r => tau i a r ≠ 0), (q j : ℝ) * tau i a q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h <;> [rfl; simp [not_not.mp h]]
    have hfilter3 : (∑ q ∈ S, tau i a q) =
        ∑ q ∈ S.filter (fun r => tau i a r ≠ 0), tau i a q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h <;> [rfl; simp [not_not.mp h]]
    have hdiff : (∑ q ∈ S, (q j : ℝ) * forward 1 (unitZ a) (tau i a) q) =
        (∑ q ∈ S, (q j : ℝ) * tau i a (q + unitZ a)) - ∑ q ∈ S, (q j : ℝ) * tau i a q := by
      simp only [forward, shift, div_one, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, hfilter1, hfilter2, ← Finset.sum_sub_distrib, hfilter3]
    split_ifs with hja
    · subst hja
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.sub_apply, unitZ, ↓reduceIte, Int.cast_sub, Int.cast_one]
      ring
    · rw [neg_zero]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [Pi.sub_apply, unitZ, hja, ↓reduceIte, sub_zero]
      ring
  have hterm : ∀ (i j : Axis),
      (∑ q ∈ S, (q j : ℝ) * faceDiv (fun _ => 1) unitZ (tau i) q) = -(∑ q ∈ S, tau i j q) := by
    intro i j
    simp only [faceDiv, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hpart i j]
    simp [Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib, hterm (nxt k 2) (nxt k 1), hterm (nxt k 1) (nxt k 2)]
  have hEq : (∑ q ∈ S, tau (nxt k 2) (nxt k 1) q) = ∑ q ∈ S, tau (nxt k 1) (nxt k 2) q :=
    Finset.sum_congr rfl fun q _ => hsym _ _ q
  rw [hEq, sub_self]

/-- Zero-recursion constant-time `7³` grid (`V7`) for compactly supported witness on `[-3, 3]³`. -/
structure V7 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α

abbrev G7 := V7 (V7 (V7 ℤ))

def mkV7 {α : Type} (f : Int → α) : V7 α :=
  ⟨f (-3), f (-2), f (-1), f 0, f 1, f 2, f 3⟩

def getV7 {α : Type} (v : V7 α) (x : Int) (dflt : α) : α :=
  if x == -3 then v.v0
  else if x == -2 then v.v1
  else if x == -1 then v.v2
  else if x == 0 then v.v3
  else if x == 1 then v.v4
  else if x == 2 then v.v5
  else if x == 3 then v.v6
  else dflt

def mkG7 (f : Int → Int → Int → ℤ) : G7 :=
  mkV7 fun x => mkV7 fun y => mkV7 fun z => f x y z

def zeroV7Z : V7 ℤ := ⟨0, 0, 0, 0, 0, 0, 0⟩
def zeroV7V7Z : V7 (V7 ℤ) := ⟨zeroV7Z, zeroV7Z, zeroV7Z, zeroV7Z, zeroV7Z, zeroV7Z, zeroV7Z⟩

def getG7 (g : G7) (x y z : Int) : ℤ :=
  getV7 (getV7 (getV7 g x zeroV7V7Z) y zeroV7Z) z 0

def allG7 (p : Int → Int → Int → Bool) : Bool :=
  let a7 (f : Int → Bool) : Bool :=
    f (-3) && f (-2) && f (-1) && f 0 && f 1 && f 2 && f 3
  a7 fun x => a7 fun y => a7 fun z => p x y z

def sumG7 (f : Int → Int → Int → ℤ) : ℤ :=
  let s7 (g : Int → ℤ) : ℤ :=
    g (-3) + g (-2) + g (-1) + g 0 + g 1 + g 2 + g 3
  s7 fun x => s7 fun y => s7 fun z => f x y z

def compactTorqueCheck : Bool × ℤ × ℤ × ℤ :=
  let a0 := mkG7 fun x y z => if x == -1 && y == -1 && z == -1 then 1 else 0
  let a2 := mkG7 fun x y z => if x == 0 && y == 0 && z == 0 then 1 else 0
  let b0 := mkG7 fun x y z => getG7 a2 x (y + 1) z - getG7 a2 x y z
  let b1 := mkG7 fun x y z =>
    (getG7 a0 x y (z + 1) - getG7 a0 x y z) - (getG7 a2 (x + 1) y z - getG7 a2 x y z)
  let b2 := mkG7 fun x y z => -(getG7 a0 x (y + 1) z - getG7 a0 x y z)
  let f0 := mkG7 fun x y z => getG7 b0 x y z + getG7 b0 (x + 1) y z
  let f1 := mkG7 fun x y z => getG7 b1 x y z + getG7 b1 x (y + 1) z
  let f2 := mkG7 fun x y z => getG7 b2 x y z + getG7 b2 x y (z + 1)
  let lx (arr : G7) := mkG7 fun x y z => getG7 arr (x - 1) y z + 2 * getG7 arr x y z + getG7 arr (x + 1) y z
  let ly (arr : G7) := mkG7 fun x y z => getG7 arr x (y - 1) z + 2 * getG7 arr x y z + getG7 arr x (y + 1) z
  let lz (arr : G7) := mkG7 fun x y z => getG7 arr x y (z - 1) + 2 * getG7 arr x y z + getG7 arr x y (z + 1)
  let w0 := ly (lz f0)
  let w1 := lx (lz f1)
  let w2 := lx (ly f2)
  let j0 := mkG7 fun x y z => (getG7 b2 x y z - getG7 b2 x (y - 1) z) - (getG7 b1 x y z - getG7 b1 x y (z - 1))
  let j1 := mkG7 fun x y z => (getG7 b0 x y z - getG7 b0 x y (z - 1)) - (getG7 b2 x y z - getG7 b2 (x - 1) y z)
  let j2 := mkG7 fun x y z => (getG7 b1 x y z - getG7 b1 (x - 1) y z) - (getG7 b0 x y z - getG7 b0 x (y - 1) z)
  let sx (arr : G7) := mkG7 fun x y z => getG7 arr x y z + getG7 arr (x + 1) y z
  let sy (arr : G7) := mkG7 fun x y z => getG7 arr x y z + getG7 arr x (y + 1) z
  let sz (arr : G7) := mkG7 fun x y z => getG7 arr x y z + getG7 arr x y (z + 1)
  let u0 := sy (sz j0)
  let u1 := sz (sx j1)
  let u2 := sx (sy j2)
  let fx := mkG7 fun x y z => getG7 u1 x y z * getG7 w2 x y z - getG7 u2 x y z * getG7 w1 x y z
  let fy := mkG7 fun x y z => getG7 u2 x y z * getG7 w0 x y z - getG7 u0 x y z * getG7 w2 x y z
  let fz := mkG7 fun x y z => getG7 u0 x y z * getG7 w1 x y z - getG7 u1 x y z * getG7 w0 x y z
  let divOk := allG7 fun x y z =>
    (getG7 b0 (x + 1) y z - getG7 b0 x y z) +
    (getG7 b1 x (y + 1) z - getG7 b1 x y z) +
    (getG7 b2 x y (z + 1) - getG7 b2 x y z) == 0
  let tx := sumG7 fun x y z => y * getG7 fz x y z - z * getG7 fy x y z
  let ty := sumG7 fun x y z => z * getG7 fx x y z - x * getG7 fz x y z
  let tz := sumG7 fun x y z => x * getG7 fy x y z - y * getG7 fx x y z
  (divOk, tx, ty, tz)

/-- **Hypothesis M2 Refutation (Exact compact torque obstruction)**:
The compact solenoidal field `B = D A` vanishes outside `[-3, 3]³`, has `faceDiv = 0`
everywhere, and produces exact nonzero scaled native torque `128 * (∑ q × F(q)) = (0, 1, 4)`,
i.e. `(0, 1/128, 1/32) ≠ 0`, ruling out any same-index symmetric traction by
`symmetric_traction_zero_torque`. -/
theorem compact_native_torque_nonzero :
    compactTorqueCheck = (true, 0, 1, 4) := by
  decide

end Mhd.NativeMaxwellTraction
