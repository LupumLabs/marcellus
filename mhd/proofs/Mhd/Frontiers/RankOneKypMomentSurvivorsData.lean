import Mhd.Frontiers.RankOneKypMomentRigidity

/-!
A dual for the collision at its own transverse ratio.
The weights of the two plane minors are 1/4 and 1. The mixed directions
carry weights 3 and 1/4. The remaining weights solve a triangular system.
-/

namespace Mhd.RankOneKypMomentRigidity.Survivors

open RankOneKypCollisionBase

noncomputable section

/-- Two Schur weights with negated doubled off-diagonals, and the product ratio. -/
structure Dual where
  a : ℝ
  e : ℝ
  b : ℝ
  f : ℝ
  g : ℝ
  j : ℝ
  μ : ℝ

namespace Dual

variable (d : Dual) (p : Point ℝ) (t v : ℝ)

/-- Add the linear parts from the Y tests and the two plane minors. -/
def total : Dual :=
  ⟨d.a + 5*p.Y + v*p.Y^2/4, d.e + 2*p.Y - v*p.Y*p.Z/2,
    d.b + 3*p.Y + v*p.Z^2/4, d.f + 5*p.Y + v*p.Y^2,
    d.g - 2*v*t*p.Y*p.Z, d.j + 3*p.Y + v*(t*p.Z)^2, d.μ⟩

structure Balanced : Prop where
  X : 2*p.X + p.K + t*(p.Y+p.H) = d.μ*t*p.Y
  H : d.μ*p.Y - t*p.X = 2*d.e
  K : d.μ*t*p.Y - p.X = 2*d.g
  P : (1-t*t)*p.Z = 4*(d.a-d.f)
  B : d.μ*(1-t*t)*p.Z = 4*(d.j-d.b)
  Y : d.μ*(2*p.Y+p.H+t*(p.X+p.K)) - t*p.X = 2*v*p.Y*(d.b+d.j) + v*p.Z*(d.e+t*d.g)
  Z : (1-t*t)*(d.μ*p.B-p.P) =
    (4-2*v*p.Z)*d.a - 2*v*t*t*p.Z*d.f - 4*d.j - v*p.Y*(d.e+t*d.g)

/-- Coefficients left after subtracting the tensor and affine tests. -/
def yy : ℝ := v*(d.b+d.j) + 12*v*p.Y + 2*v*p.Z - v*v*p.Y*p.Y - d.μ
def yz : ℝ := v*(d.e+t*d.g) - 5*(4-2*v*p.Z*(1+t*t)) + 12
def zz : ℝ := v*(d.a+t*t*d.f) + 6*v*t*t*p.Z*(4-2*v*p.Z)
def zp (p : Point ℝ) (t v : ℝ) : ℝ := 16-(1-t*t)-12*(4-2*v*p.Z+2*t*t*v*p.Z)

structure Valid : Prop where
  balanced : (d.total p t v).Balanced p t v
  a_pos : d.e ≤ 2*d.a
  b_pos : d.e ≤ 2*d.b
  e_pos : 0 ≤ d.e
  f_pos : d.g ≤ 2*d.f
  j_pos : d.g ≤ 2*d.j
  g_pos : 0 ≤ d.g
  ratio : 339/1000 ≤ t ∧ t ≤ 340/1000
  products : 527/100 ≤ d.μ ∧ d.μ ≤ 528/100
  y_diag : 23/10 ≤ d.yy p v
  z_diag : 7/2 ≤ d.zz p t v
  cross : -1/2 ≤ d.yz p t v ∧ d.yz p t v ≤ 1/2
  top : -39/2 ≤ zp p t v ∧ zp p t v ≤ -193/10

end Dual

/-! The enclosure arithmetic below uses only nonnegative factors. -/

private def Box (x l u : ℝ) := l ≤ x ∧ x ≤ u

private theorem val (x : ℝ) : Box x x x := ⟨le_rfl, le_rfl⟩

namespace Box

variable {x y l u a b : ℝ}

private theorem add (h : Box x l u) (k : Box y a b) : Box (x+y) (l+a) (u+b) :=
  ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

private theorem sub (h : Box x l u) (k : Box y a b) : Box (x-y) (l-b) (u-a) :=
  ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩

private theorem mul (h : Box x l u) (k : Box y a b)
    (hl : 0 ≤ l := by norm_num) (ha : 0 ≤ a := by norm_num) : Box (x*y) (l*a) (u*b) :=
  ⟨mul_le_mul h.1 k.1 ha (hl.trans h.1), mul_le_mul h.2 k.2 (ha.trans k.1) (hl.trans (h.1.trans h.2))⟩

private theorem div (h : Box x l u) (k : Box y a b)
    (hl : 0 ≤ l := by norm_num) (ha : 0 < a := by norm_num) : Box (x/y) (l/b) (u/a) :=
  ⟨div_le_div₀ (hl.trans h.1) h.1 (ha.trans_le k.1) k.2,
    div_le_div₀ (hl.trans (h.1.trans h.2)) h.2 ha k.1⟩

private theorem narrow (h : Box x l u) (a b : ℝ)
    (ha : a ≤ l := by norm_num) (hb : u ≤ b := by norm_num) : Box x a b :=
  ⟨ha.trans h.1, h.2.trans hb⟩

end Box

/-- The frozen seed, with the signs of H and K arranged for interval arithmetic. -/
def seed (p : Point ℝ) (t v : ℝ) : Dual :=
  let μ := (2*p.X + t*p.Y - -p.K - t*(-p.H))/(t*p.Y)
  let D := 1-t*t
  let E := (μ*p.Y-t*p.X)/2
  let G := (μ*t*p.Y-p.X)/2
  let gy := μ*(2*p.Y+t*p.X- -p.H-t*(-p.K))-t*p.X
  let gz := D*(μ*p.B-p.P)
  let J := ((gy-v*p.Z*(E+t*G))/(2*v*p.Y)+μ*D*p.Z/4)/2
  let B := J-μ*D*p.Z/4
  let δ := 4-2*v*p.Z*(1+t*t)
  let A := (gz+4*J+v*p.Y*(E+t*G)-v*t*t*p.Z*D*p.Z/2)/δ
  let F := A-D*p.Z/4
  ⟨A-5*p.Y-v*p.Y*p.Y/4, E+v*p.Y*p.Z/2-2*p.Y, B-3*p.Y-v*p.Z*p.Z/4,
    F-5*p.Y-v*p.Y*p.Y, G+2*v*t*p.Y*p.Z, J-3*p.Y-v*(t*p.Z)*(t*p.Z), μ⟩

/-- Bounds needed when the Schur weights are split between two endpoints. -/
structure Dual.Enclosed (d : Dual) : Prop where
  a : 2.03 ≤ d.a
  b : 0.245 ≤ d.b
  e : 0.34 ≤ d.e ∧ d.e ≤ 0.35
  f : 1.76 ≤ d.f
  g : 0.38 ≤ d.g ∧ d.g ≤ 0.39
  j : 1.007 ≤ d.j
  μ : 5.274 ≤ d.μ
  a_hi : d.a ≤ 2.13
  b_hi : d.b ≤ 0.27
  f_hi : d.f ≤ 1.86
  j_hi : d.j ≤ 1.02

set_option maxHeartbeats 1800000 in
private theorem construct (p : Point ℝ) (t v : ℝ)
    (hX : Box p.X 0.34974 0.34976) (hY : Box p.Y 0.41966 0.41967)
    (hZ : Box p.Z 0.60781 0.60782) (hP : Box p.P 0.26113 0.26114)
    (hB : Box p.B 0.30390 0.30392) (hH : Box (-p.H) 0.13350 0.13352)
    (hK : Box (-p.K) 0.04530 0.04532) (ht : Box t 0.33936 0.33937)
    (hv : Box v 1.04680 1.04681) :
    let d := seed p t v
    d.Valid p t v ∧ d.Enclosed := by
  unfold seed
  extract_lets μ D E G gy gz J B δ A F d
  have hμ : Box μ 5.274 5.276 :=
    ((((((val 2).mul hX).add (ht.mul hY)).sub hK).sub (ht.mul hH)).div (ht.mul hY)).narrow _ _
  have hD : Box D 0.8848 0.8849 := ((val 1).sub (ht.mul ht)).narrow _ _
  have hE : Box E 1.047 1.048 := (((hμ.mul hY).sub (ht.mul hX)).div (val 2)).narrow _ _
  have hG : Box G 0.200 0.201 := ((((hμ.mul ht).mul hY).sub hX).div (val 2)).narrow _ _
  have hy := (hμ.mul (((((val 2).mul hY).add (ht.mul hX)).sub hH).sub (ht.mul hK))).sub (ht.mul hX)
  have hz := hD.mul ((hμ.mul hB).sub hP)
  have he := hE.add (ht.mul hG)
  have hj := (((hμ.mul hD).mul hZ).div (val 4))
  have hJ : Box J 2.311 2.32 :=
    (((((hy.sub ((hv.mul hZ).mul he)).div (((val 2).mul hv).mul hY))).add hj).div (val 2)).narrow _ _
  have hB' : Box B 1.601 1.62 := (hJ.sub hj).narrow _ _
  have hδ : Box δ 2.57 2.59 :=
    ((val 4).sub ((((val 2).mul hv).mul hZ).mul ((val 1).add (ht.mul ht)))).narrow _ _
  have hA : Box A 4.18 4.27 :=
    ((((hz.add ((val 4).mul hJ)).add ((hv.mul hY).mul he)).sub
      ((((((hv.mul ht).mul ht).mul hZ).mul hD).mul hZ).div (val 2))).div hδ).narrow _ _
  have hF := hA.sub ((hD.mul hZ).div (val 4))
  have ha : Box d.a 2.03 2.13 :=
    ((hA.sub ((val 5).mul hY)).sub (((hv.mul hY).mul hY).div (val 4))).narrow _ _
  have hb : Box d.b 0.245 0.27 :=
    ((hB'.sub ((val 3).mul hY)).sub (((hv.mul hZ).mul hZ).div (val 4))).narrow _ _
  have he' : Box d.e 0.34 0.35 :=
    ((hE.add (((hv.mul hY).mul hZ).div (val 2))).sub ((val 2).mul hY)).narrow _ _
  have hf : Box d.f 1.76 1.86 :=
    ((hF.sub ((val 5).mul hY)).sub ((hv.mul hY).mul hY)).narrow _ _
  have hg : Box d.g 0.38 0.39 :=
    (hG.add (((((val 2).mul hv).mul ht).mul hY).mul hZ)).narrow _ _
  have hj' : Box d.j 1.007 1.02 :=
    ((hJ.sub ((val 3).mul hY)).sub ((hv.mul (ht.mul hZ)).mul (ht.mul hZ))).narrow _ _
  have hμ' : Box d.μ 5.274 5.276 := hμ
  refine ⟨?_, ha.1, hb.1, he', hf.1, hg, hj'.1, hμ'.1, ha.2, hb.2, hf.2, hj'.2⟩
  refine ⟨?_, by linarith only [he'.2, ha.1], by linarith only [he'.2, hb.1],
    by linarith only [he'.1], by linarith only [hg.2, hf.1], by linarith only [hg.2, hj'.1],
    by linarith only [hg.1], ht.narrow _ _, hμ'.narrow _ _, ?_, ?_, ?_, ?_⟩
  · have htY : t*p.Y ≠ 0 := (mul_pos (by linarith only [ht.1] : 0 < t)
        (by linarith only [hY.1] : 0 < p.Y)).ne'
    have hvY : 2*v*p.Y ≠ 0 := by
      have : 0 < v := by linarith only [hv.1]
      have : 0 < p.Y := by linarith only [hY.1]
      positivity
    have hδ' : δ ≠ 0 := by linarith only [hδ.1]
    have m := div_mul_cancel₀ (2*p.X + t*p.Y - -p.K - t*(-p.H)) htY
    have j := div_mul_cancel₀ (gy-v*p.Z*(E+t*G)) hvY
    have a := div_mul_cancel₀ (gz+4*J+v*p.Y*(E+t*G)-v*t*t*p.Z*D*p.Z/2) hδ'
    change μ * _ = _ at m
    change A * _ = _ at a
    have total : d.total p t v = ⟨A,E,B,F,G,J,μ⟩ := by
      simp only [Dual.total, d, Dual.mk.injEq]
      refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> ring
    rw [total]
    constructor
    · dsimp only; linarith only [m]
    · dsimp only [E]; ring
    · dsimp only [G]; ring
    · dsimp only [F, D]; ring
    · dsimp only [B, D]; ring
    · dsimp only [B, J]
      unfold gy at j ⊢
      linarith only [j]
    · dsimp only [F]
      unfold δ gz at a
      unfold D at a ⊢
      linarith only [a]
  · exact ((((((hv.mul (hb.add hj')).add (((val 12).mul hv).mul hY)).add
      (((val 2).mul hv).mul hZ)).sub (((hv.mul hv).mul hY).mul hY)).sub hμ').narrow (23/10) 3).1
  · exact (((hv.mul (ha.add ((ht.mul ht).mul hf))).add
      ((((((val 6).mul hv).mul ht).mul ht).mul hZ).mul
        ((val 4).sub (((val 2).mul hv).mul hZ)))).narrow (7/2) 4).1
  · exact (((hv.mul (he'.add (ht.mul hg))).sub ((val 5).mul hδ)).add (val 12)).narrow (-1/2) (1/2)
  · exact (((val 16).sub hD).sub ((val 12).mul (((val 4).sub (((val 2).mul hv).mul hZ)).add
      (((((val 2).mul ht).mul ht).mul hv).mul hZ)))).narrow (-39/2) (-193/10)

theorem seed_valid (c : Root) :
    let d := seed (collision c) (c.w/c.z) (15/(4*c.W^2))
    d.Valid (collision c) (c.w/c.z) (15/(4*c.W^2)) ∧ d.Enclosed := by
  let p := collision c
  let t := c.w/c.z
  let v := 15/(4*c.W^2)
  have hW : Box c.W (1892703/10^6) (1892704/10^6) := ⟨c.W_bounds.1.le, c.W_bounds.2.le⟩
  have hA : Box c.A (1413155/10^6) (1413156/10^6) := ⟨c.A_bounds.1.le, c.A_bounds.2.le⟩
  have hB : Box c.B (1370641/10^6) (1370642/10^6) := ⟨c.B_bounds.1.le, c.B_bounds.2.le⟩
  have hx : Box c.x (184788/10^6) (184789/10^6) := ⟨c.x_bounds.1.le, c.x_bounds.2.le⟩
  have hy : Box (-c.y) (221727/10^6) (221728/10^6) :=
    ⟨by linarith only [c.y_bounds.2], by linarith only [c.y_bounds.1]⟩
  have hz : Box c.z (321137/10^6) (321138/10^6) := ⟨c.z_bounds.1.le, c.z_bounds.2.le⟩
  have hw : Box c.w (108982/10^6) (108983/10^6) := ⟨c.w_bounds.1.le, c.w_bounds.2.le⟩
  have ht : Box t 0.33936 0.33937 := (hw.div hz).narrow _ _
  have hv : Box v 1.04680 1.04681 := by
    unfold v
    rw [sq]
    exact ((val 15).div ((val 4).mul (hW.mul hW))).narrow _ _
  have hY : Box p.Y 0.41966 0.41967 := by
    change Box (-(c.W*c.y)) _ _
    rw [← mul_neg]
    exact (hW.mul hy).narrow _ _
  have hZ : Box p.Z 0.60781 0.60782 := (hW.mul hz).narrow _ _
  have hn := c.W_pos
  have hinv : v*(4*c.W^2/15) = 1 := by unfold v; field_simp
  have hh : -p.H = v*p.Y*p.Z/2 := by
    have h : (4*c.W^2/15)*(2*1*p.H) = p.Z*(-p.Y) := (collision_zero c).off14
    linear_combination p.H * hinv - v/2 * h
  have hk : -p.K = t*v*p.Y*p.Z/2 := by
    have h : (4*c.W^2/15)*(2*1*p.K) = (t*p.Z)*(-p.Y) := (collision_zero c).off23
    linear_combination p.K * hinv - v/2 * h
  refine construct p t v ((hW.mul hx).narrow _ _) hY hZ ((hA.mul hx).narrow _ _) ?_ ?_ ?_ ht hv
  · change Box (-(c.B*c.y)) _ _
    rw [← mul_neg]
    exact (hB.mul hy).narrow _ _
  · rw [hh]
    exact (((hv.mul hY).mul hZ).div (val 2)).narrow _ _
  · rw [hk]
    exact ((((ht.mul hv).mul hY).mul hZ).div (val 2)).narrow _ _

theorem exists_dual (c : Root) :
    ∃ d : Dual, d.Valid (collision c) (c.w/c.z) (15/(4*c.W^2)) :=
  ⟨_, (seed_valid c).1⟩

end
end Mhd.RankOneKypMomentRigidity.Survivors
