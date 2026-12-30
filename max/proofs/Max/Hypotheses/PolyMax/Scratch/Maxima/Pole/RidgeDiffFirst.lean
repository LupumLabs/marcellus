import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffPath
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxField

/-! # The tested first partial derivatives along arbitrary planar paths -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffFirst

open RidgeBoxTest RidgeDiff RidgeDiffLaw RidgeDiffPath RidgeBoxField RidgeBoxValid

set_option autoImplicit false
noncomputable section

private theorem add_v (x y : D ℝ) : (x + y).v = x.v + y.v := rfl
private theorem add_d (x y : D ℝ) : (x + y).d = x.d + y.d := rfl
private theorem sub_v (x y : D ℝ) : (x - y).v = x.v - y.v := rfl
private theorem sub_d (x y : D ℝ) : (x - y).d = x.d - y.d := rfl
private theorem mul_v (x y : D ℝ) : (x * y).v = x.v * y.v := rfl
private theorem mul_d (x y : D ℝ) : (x * y).d = x.d * y.v + x.v * y.d := rfl

/-- The computed derivatives of B and F match the recorded partials. -/
private def Partials (u v : ℝ) (w : Jet (D ℝ)) (j : Jet ℝ) :=
  w.B.d = u * j.Bx + v * j.By ∧ w.F.d = u * j.Fx + v * j.Fy

private theorem combine {u v : ℝ} {w z : Jet (D ℝ)} {j k : Jet ℝ}
    (hw : Partials u v w j) (hz : Partials u v z k) : Partials u v (w + z) (j + k) := by
  change w.B.d + z.B.d = u * (j.Bx + k.Bx) + v * (j.By + k.By) ∧
    w.F.d + z.F.d = u * (j.Fx + k.Fx) + v * (j.Fy + k.Fy)
  rw [hw.1, hz.1, hw.2, hz.2]
  constructor <;> ring

private theorem partials (P : Fin 6 → Site ℝ) (x y u v : ℝ) :
    Partials u v (rows reals.up (reals.freeze P) ⟨x, u⟩ ⟨y, v⟩) (rows reals P x y) := by
  have step (i : Fin 6) : Partials u v
      (summand reals.up ⟨x, u⟩ ⟨y, v⟩ (reals.freeze P 2).a (reals.freeze P 2).c
        (reals.freeze P i))
      (summand reals x y (P 2).a (P 2).c (P i)) := by
    simp only [Partials, summand, Ops.freeze, Ops.up, Ops.constant, reals, radius, triple,
      mul_d, mul_v, sub_d, sub_v, add_d, add_v]
    constructor <;> ring
  exact combine (combine (combine (combine (step 0) (step 1)) (step 3)) (step 4)) (step 5)

variable {P : Fin 6 → Site ℝ} {x y : ℝ → ℝ} {t u v : ℝ}

/-- Real partial derivatives along any path avoiding the sources at the point in question. -/
theorem path (ok : ∀ i, 0 < radius (x t) (y t) (P i))
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    let j := rows reals P (x t) (y t)
    HasDerivAt (fun z => (rows reals P (x z) (y z)).B) (u * j.Bx + v * j.By) t ∧
      HasDerivAt (fun z => (rows reals P (x z) (y z)).F) (u * j.Fx + v * j.Fy) t := by
  have c (a : ℝ) : Path t 1 (fun _ => a) ⟨a, 0⟩ :=
    ⟨rfl, by simpa only [mul_zero] using hasDerivAt_const t a⟩
  have f (i) : Same (Path t 1) (fixed P i) (reals.freeze P i) := ⟨c _, c _, c _⟩
  have hX : Path t 1 x ⟨x t, u⟩ := ⟨rfl, by simpa using hx⟩
  have hY : Path t 1 y ⟨y t, v⟩ := ⟨rfl, by simpa using hy⟩
  have h := (path_law t 1).row f hX hY ok
  have ev (z : ℝ) : Related (fun g a => g z = a)
      (rows curves (fixed P) x y) (rows reals P (x z) (y z)) :=
    (value z).row (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl (fun _ => trivial)
  have eqB : (rows curves (fixed P) x y).B = fun z => (rows reals P (x z) (y z)).B :=
    funext fun z => (ev z).B
  have eqF : (rows curves (fixed P) x y).F = fun z => (rows reals P (x z) (y z)).F :=
    funext fun z => (ev z).F
  have test := partials P (x t) (y t) u v
  have hB := h.B.2
  have hF := h.F.2
  rw [eqB, one_mul, test.1] at hB
  rw [eqF, one_mul, test.2] at hF
  exact ⟨hB, hF⟩

theorem B_eq (P : Fin 6 → Site ℝ) (x y : ℝ) : (rows reals P x y).B = B P x y :=
  angular_eq P x y

theorem F_eq (P : Fin 6 → Site ℝ) (x y : ℝ) :
    (rows reals P x y).F = (total (items P x y)).f := rfl

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffFirst
