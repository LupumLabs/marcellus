import Mhd.Frontiers.RankOneKypMomentRigidity

/-! Compress the three tensors and two Y-weighted tests at a zero block. -/

namespace Mhd.RankOneKypMomentRigidity.Survivors

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Perturbations of the top diagonal, off-diagonal, bottom diagonal and first
last-column entry. The other last-column perturbation is shared. -/
structure Face (E : Type*) where
  a : E
  e : E
  b : E
  u : E

namespace Face

variable (f : Face E) (o y : E) (x Y β v : ℝ)

def pencil : Pencil E :=
  block ((v*x^2) • o + f.a) ((-v*x*Y) • o + f.e) ((v*Y^2) • o + f.b)
    (x • o + f.u) (-(Y • o + y)) (β • o)

def top := f.a - (2*v*x) • f.u
def bot := f.b - (2*v*Y) • y
def off := f.e + (v*x) • y + (v*Y) • f.u

def plane := v*Y^2*⟪f.a,o⟫ + v*x^2*⟪f.b,o⟫ + 2*v*x*Y*⟪f.e,o⟫ + ⟪f.a,f.b⟫ - ⟪f.e,f.e⟫

def A := ⟪f.top x v,o⟫ - v*⟪f.u,f.u⟫
def B := ⟪f.bot y Y v,o⟫ - v*⟪y,y⟫
def C := ⟪f.off y x Y v,o⟫ + v*⟪f.u,y⟫
def U := ⟪Y • o + y, f.top x v⟫
def V := ⟪Y • o + y, f.bot y Y v⟫
def W := ⟪Y • o + y, f.off y x Y v⟫

structure Checks : Prop where
  minor : 0 ≤ f.plane o x Y v
  upper : 0 ≤ f.A o x v
  lower : 0 ≤ f.B o y Y v
  tilted : 0 ≤ f.A o x v + f.B o y Y v - 2*f.C o y x Y v
  first : 0 ≤ f.U o y x Y v
  second : 0 ≤ f.V o y Y v
  third : 0 ≤ f.U o y x Y v + f.V o y Y v - 2*f.W o y x Y v

theorem compress_top (hi : v*β = 1) :
    compress (f.pencil o y x Y β v) 0 β x = (β^2) • f.top x v := by
  change (β^2) • ((v*x^2) • o + f.a) - (β*x) • (x • o + f.u + (x • o + f.u)) +
    (x^2) • (β • o) = _
  unfold top
  calc
    _ = (β^2) • f.a - (2*β*x) • f.u + (β*x^2*(v*β-1)) • o := by module
    _ = _ := by
      rw [hi, sub_self, mul_zero, zero_smul, add_zero, smul_sub, smul_smul]
      congr 2
      linear_combination -2*β*x * hi

theorem compress_bot (hi : v*β = 1) :
    compress (f.pencil o y x Y β v) 1 β (-Y) = (β^2) • f.bot y Y v := by
  change (β^2) • ((v*Y^2) • o + f.b) - (β*(-Y)) • (-(Y • o + y) + -(Y • o + y)) +
    ((-Y)^2) • (β • o) = _
  unfold bot
  calc
    _ = (β^2) • f.b - (2*β*Y) • y + (β*Y^2*(v*β-1)) • o := by module
    _ = _ := by
      rw [hi, sub_self, mul_zero, zero_smul, add_zero, smul_sub, smul_smul]
      congr 2
      linear_combination -2*β*Y * hi

theorem checks (hi : v*β = 1) (hv : 0 < v)
    (h : Minors (f.pencil o y x Y β v) (-1))
    (hw : (Matrix.of (fun i j => ⟪Y • o + y, f.pencil o y x Y β v i j⟫)).PosSemidef) :
    f.Checks o y x Y v := by
  obtain ⟨hu, hb, hp, ht⟩ := h
  have h₁ := hw.dotProduct_mulVec_nonneg ![1, 0, -v*x]
  have h₂ := hw.dotProduct_mulVec_nonneg ![0, 1, v*Y]
  have h₃ := hw.dotProduct_mulVec_nonneg ![1, -1, -v*(x+Y)]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, pencil, block, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, Pi.star_apply, star_trivial, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm o f.a, real_inner_comm o f.b, real_inner_comm o f.e,
    real_inner_comm o f.u, real_inner_comm o y, real_inner_comm y f.u] at hu hb hp ht h₁ h₂ h₃
  constructor <;> simp only [plane, A, B, C, U, V, W, top, bot, off, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm o f.a, real_inner_comm o f.b, real_inner_comm o f.e,
    real_inner_comm o f.u, real_inner_comm o y, real_inner_comm y f.u]
  · linarith only [hp]
  · linarith only [mul_le_mul_of_nonneg_left hu hv.le,
      congrArg (fun t => (v*x^2*⟪o,o⟫ + ⟪o,f.a⟫)*t) hi]
  · linarith only [mul_le_mul_of_nonneg_left hb hv.le,
      congrArg (fun t => (v*Y^2*⟪o,o⟫ + ⟪o,f.b⟫)*t) hi]
  · linarith only [mul_le_mul_of_nonneg_left ht hv.le,
      congrArg (fun t => (v*(x+Y)^2*⟪o,o⟫ + ⟪o,f.a⟫ + ⟪o,f.b⟫ - 2*⟪o,f.e⟫)*t) hi]
  · linarith only [h₁, congrArg (fun t => v*x^2*(Y*⟪o,o⟫+⟪o,y⟫)*t) hi]
  · linarith only [h₂, congrArg (fun t => v*Y^2*(Y*⟪o,o⟫+⟪o,y⟫)*t) hi]
  · linarith only [h₃, congrArg (fun t => v*(x+Y)^2*(Y*⟪o,o⟫+⟪o,y⟫)*t) hi]

end Face

variable (s : Moments E) (p : Point ℝ) (t v : ℝ)

def shift : Point E :=
  ⟨s.X - p.X • s.one, s.Y - p.Y • s.one, s.Z - p.Z • s.one, s.P - p.P • s.one,
    s.B - p.B • s.one, s.H - p.H • s.one, s.K - p.K • s.one⟩

variable (w : Point E)

def left : Face E := ⟨(4 : ℝ) • (w.Z-w.P), (2 : ℝ) • w.H, (-4 : ℝ) • w.B, w.Z⟩
def right : Face E := ⟨(4 : ℝ) • w.P, (2 : ℝ) • w.K, (4 : ℝ) • (w.B-w.Z), t • w.Z⟩

structure Checks (o : E) : Prop where
  first : (left w).Checks o w.Y p.Z p.Y v
  second : (right t w).Checks o w.Y (t*p.Z) p.Y v
  top : 0 ≤ ⟪(left w).top p.Z v, (right t w).top (t*p.Z) v⟫
  bot : 0 ≤ ⟪(left w).bot w.Y p.Y v, (right t w).bot w.Y p.Y v⟫

variable {s p t v} {β : ℝ}

theorem left_eq (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1) :
    s.L14 β 1 = (left (shift s p)).pencil s.one (shift s p).Y p.Z p.Y β v := by
  have ha : v*p.Z^2 = 4*1*(p.Z-p.P)-1 := by rw [← hp.top14, ← mul_assoc, hi, one_mul]
  have hb : v*p.Y^2 = 7/5-4*1*p.B := by
    rw [← neg_sq p.Y, ← hp.bot14, ← mul_assoc, hi, one_mul]
  have he : -v*p.Z*p.Y = 2*1*p.H := by
    linear_combination -v * hp.off14 + 2*p.H * hi
  simp only [Moments.L14, left, Face.pencil, shift, ha, hb, he]
  congr 1 <;> module

theorem right_eq (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1) :
    s.L23 β 1 t = (right t (shift s p)).pencil s.one (shift s p).Y (t*p.Z) p.Y β v := by
  have ha : v*(t*p.Z)^2 = 4*1*p.P-1 := by rw [← hp.top23, ← mul_assoc, hi, one_mul]
  have hb : v*p.Y^2 = 7/5-4*1*(p.Z-p.B) := by
    rw [← neg_sq p.Y, ← hp.bot23, ← mul_assoc, hi, one_mul]
  have he : -v*(t*p.Z)*p.Y = 2*1*p.K := by
    linear_combination -v * hp.off23 + 2*p.K * hi
  simp only [Moments.L23, right, Face.pencil, shift, ha, hb, he]
  congr 1 <;> module

theorem checks (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1) (hb : 0 < β)
    (h : s.Tests β 1 t)
    (hw : (withY s (s.L14 β 1)).PosSemidef) (hw' : (withY s (s.L23 β 1 t)).PosSemidef) :
    Checks p t v (shift s p) s.one := by
  have hv : 0 < v := pos_of_mul_pos_left (hi.symm ▸ zero_lt_one : 0 < v*β) hb.le
  have hl := left_eq (s := s) hp hi
  have hr := right_eq (s := s) hp hi
  have hy : s.Y = p.Y • s.one + (shift s p).Y := by simp [shift]
  obtain ⟨h₁,h₂,_,_⟩ := h.directions ⟨0,0,0,0,0,-1/2,-1/2⟩
  change Minors _ (2*1*(-1/2)) at h₁ h₂
  norm_num only [mul_one, show (2:ℝ)*(-1/2) = -1 by norm_num] at h₁ h₂
  obtain ⟨_,_,h₃,h₄⟩ := h.directions p
  rw [hl] at h₁ hw
  rw [hr] at h₂ hw'
  unfold withY at hw hw'
  rw [hy] at hw hw'
  rw [hl, hr, Face.compress_top _ _ _ _ _ _ _ hi, Face.compress_top _ _ _ _ _ _ _ hi,
    real_inner_smul_left, real_inner_smul_right] at h₃
  rw [hl, hr, Face.compress_bot _ _ _ _ _ _ _ hi, Face.compress_bot _ _ _ _ _ _ _ hi,
    real_inner_smul_left, real_inner_smul_right] at h₄
  have hβ := pow_pos hb 2
  exact ⟨Face.checks _ _ _ _ _ _ _ hi hv h₁ hw, Face.checks _ _ _ _ _ _ _ hi hv h₂ hw',
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h₃ hβ) hβ,
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h₄ hβ) hβ⟩

end
end Mhd.RankOneKypMomentRigidity.Survivors
