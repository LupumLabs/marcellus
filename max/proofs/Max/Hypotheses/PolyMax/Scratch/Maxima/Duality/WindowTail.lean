import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowBlock

/-! # A continuous quotient at each moving contact

At a prescribed ray, change the last basis vector to the angular contact.
The last row and column vanish to first order, the last diagonal to second
order. Dividing both the last row and the last column by the displacement
gives a continuous polynomial matrix. This argument avoids any uniform
lower bound on an unnormalized determinant near its zeros.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowTail

open WindowBlock Schur

set_option autoImplicit false
noncomputable section

/-- The exact second-order remainder of the matrix entries. -/
def tail (W : Data) (k d : ℝ) : Block :=
  let a := (10 * (1 - k) ^ 3 - 10 * (1 - k) ^ 2 * d + 5 * (1 - k) * d ^ 2 - d ^ 3) / 2
  let b := (10 * (1 + k) ^ 3 + 10 * (1 + k) ^ 2 * d + 5 * (1 + k) * d ^ 2 + d ^ 3) / 2
  let c := (3 * (1 - k) - d) / 2
  let e := (3 * (1 + k) + d) / 2
  let m := (-2 + 6 * k ^ 2 + 4 * k * d + d ^ 2) * offset W (k + d) -
    4 * k * height k * (W 8 + 2 * W 9 * k + W 9 * d) + height k ^ 2 * W 9
  ⟨a * W 2 + b * W 5 + m, a * W 4 + b * W 7 + m, -a * W 3 + b * W 6,
    -c * (W 0 + W 2) - e * (W 0 + W 5), c * (W 1 + W 3) - e * (W 1 + W 6), -W 9⟩

/-- Add a scalar multiple in the six symmetric entries. -/
def plus (A : Block) (d : ℝ) (B : Block) : Block :=
  ⟨A.x + d * B.x, A.y + d * B.y, A.z + d * B.z, A.p + d * B.p,
    A.q + d * B.q, A.c + d * B.c⟩

set_option maxHeartbeats 1500000 in
theorem expansion (W : Data) (k d : ℝ) :
    matrix W (k + d) = plus (matrix W k) d (plus (slope W k) d (tail W k d)) := by
  simp only [matrix, plus, slope, tail, offset, height]
  congr 1 <;> ring

/-- The determinant under the change of basis (e₁,e₂,(x,y,w)). -/
theorem change_basis (B : Block) (x y w : ℝ) :
    w ^ 2 * det B =
      det ⟨B.x, B.y, B.z, B.x * x + B.z * y + B.p * w,
        B.z * x + B.y * y + B.q * w, form B x y w⟩ := by
  simp only [det, form]
  ring

private theorem scaled (A B T : Block) (x y w d : ℝ)
    (h₁ : A.x * x + A.z * y + A.p * w = 0)
    (h₂ : A.z * x + A.y * y + A.q * w = 0)
    (h₃ : form A x y w = 0) (h₄ : form B x y w = 0) :
    let S := plus B d T
    let M := plus A d S
    w ^ 2 * det M = d ^ 2 * det ⟨M.x, M.y, M.z, S.x * x + S.z * y + S.p * w,
      S.z * x + S.y * y + S.q * w, form T x y w⟩ := by
  intro S M
  have p : M.x * x + M.z * y + M.p * w = d * (S.x * x + S.z * y + S.p * w) := by
    simp only [M, plus]
    linear_combination h₁
  have q : M.z * x + M.y * y + M.q * w = d * (S.z * x + S.y * y + S.q * w) := by
    simp only [M, plus]
    linear_combination h₂
  have c : form M x y w = d ^ 2 * form T x y w := by
    simp only [M, S, plus, form] at h₃ h₄ ⊢
    linear_combination h₃ + d * h₄
  rw [change_basis M x y w, p, q, c]
  simp only [det]
  ring

/-- The residual determinant, polynomial in all the data, the moving ray and the step. -/
def residual (W : Data) (z : Ray) (d : ℝ) : ℝ :=
  let T := tail W z.1 d
  let S := plus (slope W z.1) d T
  let M := matrix W (z.1 + d)
  let x := z.2.1
  let y := z.2.2
  let w := height z.1
  det ⟨M.x, M.y, M.z, S.x * x + S.z * y + S.p * w,
    S.z * x + S.y * y + S.q * w, form T x y w⟩

theorem factor {W : Data} {z : Ray} (h : Hit W z) (k : ℝ) :
    height z.1 ^ 2 * det (matrix W k) = (k - z.1) ^ 2 * residual W z (k - z.1) := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 3
  simp [rows] at a b c
  have e := scaled (matrix W z.1) (slope W z.1) (tail W z.1 (k - z.1))
    z.2.1 z.2.2 (height z.1) (k - z.1) a b (WindowBlock.zero W z h) c
  dsimp only [residual]
  dsimp only at e
  rw [← expansion] at e
  simpa only [add_sub_cancel] using e

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowTail
