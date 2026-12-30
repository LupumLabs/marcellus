import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSlope
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBasis

/-! # The source inequality as a divided difference

At the two slopes p and q, the matrix blocks contribute two univariate
terms. The gradient difference contributes the chord slope of a single
univariate function. The common factor is |p-q|³, even on the lower
half-plane. This sign is essential. The value at p=q is not used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeChord

open Jet ModeCanonical ModeSlope Angular TrustBasis Cone Limits Exclusion

set_option autoImplicit false
noncomputable section

def R (p : ℝ) := radius (p,1)

def blockValue (a b c p : ℝ) := (a * p ^ 2 + 2 * b * p + c) / R p ^ 5

def force (W : Weights) (p : ℝ) := 2 * (W.m * p + W.n) / R p ^ 3

def left (W : Weights) := blockValue W.a W.b W.c

def right (W : Weights) := blockValue W.u W.v W.w

def chord (W : Weights) (p q : ℝ) := (force W p - force W q) / (p - q)

def kernel (W : Weights) (p q : ℝ) := left W p + right W q + chord W p q

def vector (W : Weights) : Eight := ![W.m,W.n,W.a,W.b,W.c,W.u,W.v,W.w]

variable {p q r s : ℝ} {W : Weights}

theorem radius_pos' (p : ℝ) : 0 < R p :=
  radius_pos (by simp)

theorem square (p : ℝ) : R p ^ 2 = p ^ 2 + 1 := by
  simp [R, radius_sq]

theorem nonzero : test e W ≠ 0 ↔ vector W ≠ 0 := by
  change functional e (vector W) ≠ 0 ↔ _
  rw [← map_zero (functional e), (TrustBasis.injective (by simp [e])).ne_iff]

/-- Keep signed heights in the gradient, with a positive factor on the entire jet. -/
theorem atom_eq {d : ℝ} (hd : d ≠ 0) (p : ℝ) :
    atom (d⁻¹ • (p,1)) = |d| ^ 3 • (d⁻¹ • (atom (p,1)).1,(atom (p,1)).2) := by
  have pos := abs_pos.mpr hd
  have pow : |d| ^ 2 = d ^ 2 := sq_abs _
  have rad : radius (p,1) ≠ 0 := (radius_pos' p).ne'
  rw [atom,DependGrid.radius_mul,abs_inv,outer_smul]
  apply Prod.ext
  · simp only [atom, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  simp only [atom, Prod.smul_snd, smul_smul]
  congr 1
  field_simp
  nlinarith

theorem value (h : p ≠ q) (W : Weights) :
    test e W (source 0 e (mark p q)) = |p - q| ^ 3 * kernel W p q := by
  rw [source, sub_zero, move h, mark, atom_eq (sub_ne_zero.mpr h),
    atom_eq (sub_ne_zero.mpr h), ← Prod.smul_mk, map_smul, smul_eq_mul]
  congr 1
  simp [kernel, left, right, chord, force, blockValue, test, cross, twist, dot,
    quad_apply, atom, outer, e, R]
  ring

theorem sign (h : p ≠ q) : 0 ≤ test e W (source 0 e (mark p q)) ↔ 0 ≤ kernel W p q := by
  rw [value h, mul_nonneg_iff_of_pos_left (pow_pos (abs_pos.mpr (sub_ne_zero.mpr h)) _)]

theorem zero (h : p ≠ q) : test e W (source 0 e (mark p q)) = 0 ↔ kernel W p q = 0 := by
  rw [value h, mul_eq_zero, or_iff_right (pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr h)))]

/-- A scalar support with two prescribed contacts. -/
structure Support (W : Weights) (p q r s : ℝ) : Prop where
  ne : vector W ≠ 0
  first : kernel W p q = 0
  second : kernel W r s = 0
  all : ∀ x y, x ≠ y → 0 ≤ kernel W x y

theorem support_iff (ha : p ≠ q) (hb : r ≠ s) :
    Support W p q r s ↔ Certificate 0 e (mark p q) (mark r s) (test e W) := by
  constructor
  · intro h
    exact ⟨nonzero.mpr h.ne, ((zero ha).mpr h.first).le, ((zero hb).mpr h.second).le,
      fun z u v _ _ => ModeSlope.extend (fun x y ne => (sign ne).mpr (h.all x y ne)) z u v⟩
  intro h
  obtain ⟨ax,ay⟩ := away (off ha)
  obtain ⟨bx,by'⟩ := away (off hb)
  obtain ⟨u,v⟩ := marked_zero h ax ay bx by'
  refine ⟨nonzero.mp h.ne, (zero ha).mp u, (zero hb).mp v, ?_⟩
  intro x y ne
  obtain ⟨hx,hy⟩ := away (off ne)
  exact (sign ne).mp (Limits.extend h _ hx hy)

/-- Open question in four ordered real numbers. -/
def Ordered : Prop := ∀ p q r s : ℝ, p ≠ q → r ≠ s → (p - r) * (q - s) < 0 →
  ∃ W : Weights, Support W p q r s

theorem ordered_iff : Separates ↔ Ordered := by
  constructor
  · intro h p q r s a b opposite
    obtain ⟨ne,str⟩ := (ModeSlope.opposite a b).mp opposite
    obtain ⟨L,cert⟩ := h _ _ _ _ ne str
    obtain ⟨W,rfl⟩ := realize (d := e) (by simp [e]) (Far.uniform_zero (Limits.extend cert))
    exact ⟨_, (support_iff a b).mpr cert⟩
  intro h
  by_contra no
  obtain ⟨p,q,r,s,a,b,str,bad⟩ := failure no
  obtain ⟨W,f⟩ := h _ _ _ _ a b str
  exact bad.fail ⟨_, (support_iff a b).mp f⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeChord
