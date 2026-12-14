import Mhd.Kyp.Hall.Locality.PhysicalAffineMode

/-!
# Trace pairing for the two sample blocks

Use displayed coordinates for both blocks and multipliers. The factors
of the squared frequency in the lower diagonal entries are retained.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

/-- Budget for the four divided adjoint residuals in design order. -/
def cost (y u p w v : ℝ) :=
  9/5*|u| + 14/5*|p| + (14/5-y)*|w| + 7/5*|v|

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Block

def PSD (P : Block) : Prop := 0 ≤ P.a ∧ 0 ≤ P.c ∧ P.b^2 ≤ P.a*P.c
def PD (P : Block) : Prop := 0 < P.a ∧ P.b^2 < P.a*P.c
def trace (P : Block) := P.a + P.c
def pair (P Q : Block) := P.a*Q.a + 2*P.b*Q.b + P.c*Q.c

variable {P Q : Block}

theorem PD.right (h : P.PD) : 0 < P.c :=
  pos_of_mul_pos_right ((sq_nonneg _).trans_lt h.2) h.1.le

theorem PD.psd (h : P.PD) : P.PSD := ⟨h.1.le,h.right.le,h.2.le⟩

theorem PSD.trace_nonneg (h : P.PSD) : 0 ≤ P.trace := add_nonneg h.1 h.2.1

/-- Gram matrix of two rows, allowing singular and zero factors. -/
def gram (a b c d : ℝ) : Block := ⟨a^2+b^2,a*c+b*d,c^2+d^2⟩

theorem gram_psd (a b c d : ℝ) : (gram a b c d).PSD := by
  unfold PSD gram
  dsimp only
  exact ⟨by positivity,by positivity,by linarith only [sq_nonneg (a*d-b*c)]⟩

private theorem mixed (h : Q.PSD) (P : Block) :
    (P.a*Q.c)*P.pair Q ≥ (P.a*P.c-P.b^2)*Q.c^2 := by
  unfold pair
  linarith only [mul_nonneg (sq_nonneg P.a) (sub_nonneg.mpr h.2.2),
    sq_nonneg (P.a*Q.b+P.b*Q.c)]

theorem PSD.pair_nonneg (hp : P.PSD) (hq : Q.PSD) : 0 ≤ P.pair Q := by
  rcases hp.1.eq_or_lt with h|h
  · have he : P.b = 0 := by nlinarith only [hp.2.2,congrArg (· * P.c) h]
    simpa [pair,he,← h] using mul_nonneg hp.2.1 hq.2.1
  rcases hq.2.1.eq_or_lt with k|k
  · have he : Q.b = 0 := by nlinarith only [hq.2.2,congrArg (Q.a * ·) k]
    simpa [pair,he,← k] using mul_nonneg hp.1 hq.1
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr hp.2.2) (sq_nonneg _)).trans (mixed hq P)) (mul_pos h k)

theorem PD.pair_pos (hp : P.PD) (hq : Q.PSD) (ht : 0 < Q.trace) : 0 < P.pair Q := by
  rcases hq.2.1.eq_or_lt with k|k
  · have he : Q.b = 0 := by nlinarith only [hq.2.2,congrArg (Q.a * ·) k]
    have ha : 0 < Q.a := by simpa [trace,← k] using ht
    simpa [pair,he,← k] using mul_pos hp.1 ha
  exact pos_of_mul_pos_right
    ((mul_pos (sub_pos.mpr hp.2) (sq_pos_of_pos k)).trans_le (mixed hq P))
    (mul_nonneg hp.1.le k.le)

theorem PSD.quad (hp : P.PSD) (x y : ℝ) :
    0 ≤ P.a*x^2 + 2*P.b*x*y + P.c*y^2 := by
  simpa [gram,pair,mul_assoc] using hp.pair_nonneg (gram_psd x 0 y 0)

end Block

def A (y u p w v : ℝ) : Block :=
  ⟨4*y*(p-u)-1,2*y*(p-w+y*v),y*(7/5+4*y*v)⟩

def B (y u p w v : ℝ) : Block :=
  ⟨4*y*u-1,2*y*(p-w-y*u),y*(7/5-4*y*(p+v))⟩

/-- Both lower diagonal signs are required for the closed test. -/
def Closed (y u p w v : ℝ) : Prop :=
  (A y u p w v).PSD ∧ (B y u p w v).PSD

variable {y u p w v : ℝ}

theorem test_iff_pd (hy : 0 < y) :
    Test y u p w v ↔ (A y u p w v).PD ∧ (B y u p w v).PD := by
  unfold Test Block.PD A B
  dsimp only
  have scale (r s t : ℝ) : (2*y*t)^2 < r*(y*s) ↔ 4*y*t^2 < r*s := by
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hy]
    ring_nf
  rw [scale,scale,and_assoc]

theorem closed_of_test (hy : 0 < y) (h : Test y u p w v) : Closed y u p w v :=
  ⟨((test_iff_pd hy).mp h).1.psd,((test_iff_pd hy).mp h).2.psd⟩

theorem trace_identity (y u p v : ℝ) :
    (4*y*(p-u)-1) + (4*y*u-1) + (7/5+4*y*v) + (7/5-4*y*(p+v)) = 4/5 := by
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
