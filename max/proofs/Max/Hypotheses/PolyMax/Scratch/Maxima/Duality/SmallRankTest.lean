import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRank

/-! # Four sites and two observations, with all charge variables eliminated

For a fixed layout, one scalar equation and seven strict inequalities are
necessary and sufficient for two strict maximum jets with signs −,−,+,+.
The equation says that the two coordinate changes are collinear. Their dot
product has to be negative, and the canonical marked charges both negative.
Two principal minor tests at each observation give the remaining inequalities.

The canonical strengths use no division by a residual. All denominators in
the coordinates come from distances or the marked bases, nonzero on a layout.
Whether any layout passes the test remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankTest

open Jet DependRays SmallRankKernel
set_option autoImplicit false
noncomputable section

def signs (q : Fin 4 → ℝ) : Prop := q 0 < 0 ∧ q 1 < 0 ∧ 0 < q 2 ∧ 0 < q 3

def marked (p : Fin 4 → V) (x y : V) : V :=
  let a := residual p x y 2
  let b := residual p x y 3
  show V from -(dot b b • K p x 2 + (-dot a b) • K p x 3)

/-- Canonical strengths of the four sources in their original order. -/
def canonical (p : Fin 4 → V) (x y : V) : Fin 4 → ℝ :=
  let a := residual p x y 2
  let b := residual p x y 3
  ![(marked p x y).1,(marked p x y).2,dot b b,-dot a b]

def down (H : Sym) : Prop := H.1 < 0 ∧ H.2.1 ^ 2 < H.1 * H.2.2

/-- A scalar equality and seven strict scalar inequalities in the positions. -/
def Test (p : Fin 4 → V) (x y : V) : Prop :=
  let a := residual p x y 2
  let b := residual p x y 3
  let q := canonical p x y
  area a b = 0 ∧ dot a b < 0 ∧ q 0 < 0 ∧ q 1 < 0 ∧
    down (hess (load p x q).2) ∧ down (hess (load p y q).2)

variable {p : Fin 4 → V} {x y a b : V} {q : Fin 4 → ℝ}

theorem collinear {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : b ≠ 0)
    (eq : u • a + v • b = 0) : area a b = 0 ∧ dot a b < 0 := by
  have zx := congrArg Prod.fst eq
  have zy := congrArg Prod.snd eq
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at zx zy
  constructor
  · apply mul_left_cancel₀ hu.ne'
    unfold area
    linear_combination b.2 * zx - b.1 * zy
  have pos : 0 < b.1 ^ 2 + b.2 ^ 2 := by rw [← radius_sq]; exact pow_pos (radius_pos hb) _
  have neg : u * dot a b < 0 := by
    unfold dot
    linarith only [mul_pos hv pos,congrArg (b.1 * ·) zx,congrArg (b.2 * ·) zy]
  exact neg_of_mul_neg_right neg hu.le

theorem cancel (eq : area a b = 0) :
    dot b b • a + (-dot a b) • b = 0 := by
  ext <;> simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero]
  · unfold area at eq
    linear_combination b.2 * eq
  unfold area at eq
  linear_combination -b.1 * eq

theorem canonical_ker (h : Layout p x y)
    (eq : area (residual p x y 2) (residual p x y 3) = 0) :
    canonical p x y ∈ LinearMap.ker (forces p x y) := by
  apply (pair_iff h).mpr
  refine ⟨?_,cancel eq⟩
  change marked p x y + dot (residual p x y 3) (residual p x y 3) • K p x 2 +
    (-dot (residual p x y 2) (residual p x y 3)) • K p x 3 = 0
  unfold marked
  dsimp only
  abel

theorem second_pos (neg : dot (residual p x y 2) (residual p x y 3) < 0) :
    0 < canonical p x y 2 := by
  have nz : residual p x y 3 ≠ 0 := by
    intro eq
    simp [eq,dot] at neg
  change 0 < dot (residual p x y 3) (residual p x y 3)
  unfold dot
  rw [← sq,← sq,← radius_sq]
  exact pow_pos (radius_pos nz) _

theorem rescale {t : ℝ} (ht : 0 < t) (mx : MaxJet (load p x q)) :
    down (hess (load p x (t • q)).2) := by
  apply (Cone.neg_iff _).mp
  intro w hw
  rw [map_smul,Prod.smul_snd,map_smul,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg ht (mx.2 w hw)

/-- The full test has no unknown strengths or free directions. -/
theorem iff_exists (h : Layout p x y) :
    Test p x y ↔ ∃ q, signs q ∧ MaxJet (load p x q) ∧ MaxJet (load p y q) := by
  constructor
  · rintro ⟨eq,neg,s,t,m,n⟩
    obtain ⟨e,f⟩ := ker_iff.mp (canonical_ker h eq)
    exact ⟨canonical p x y,⟨s,t,second_pos neg,neg_pos.mpr neg⟩,
      ⟨e,(Cone.neg_iff _).mpr m⟩,⟨f,(Cone.neg_iff _).mpr n⟩⟩
  rintro ⟨q,⟨s,t,u,v⟩,m,n⟩
  have k : q ∈ LinearMap.ker (forces p x y) := ker_iff.mpr ⟨m.1,n.1⟩
  have nd := (nonzero h k (SmallRank.trace_neg (dominant_of_max m)).ne u.ne' v.ne').2
  obtain ⟨eq,neg⟩ := collinear u v nd ((pair_iff h).mp k).2
  have pos := div_pos (second_pos neg) u
  have same := SmallRank.proportional h nd k u.ne' (canonical_ker h eq)
  refine ⟨eq,neg,?_⟩
  rw [← same,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg pos s,mul_neg_of_pos_of_neg pos t,
    rescale pos m,rescale pos n⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankTest
