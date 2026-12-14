import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.GreenSix
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.BubbleWeight

/-! Continuous test functions on the six rectangles. On rectangle `ρ` a test is a polynomial with
coefficients `XᵉYᵈ`, `e, d ≤ t`. The cell bubble `X^(i+1)(1-X) Y^(j+1)(1-Y)` vanishes on the four
sides; the one-sided lift on side `σ` is the hat across `σ` times the edge bubble `s^(i+1)(1-s)`
along it and vanishes on the three other sides. For exponents `i, j < t - 1` both have degree at
most `t`. Bubbles, lifts on exterior sides and the sum of the two lifts on a vertical or horizontal
interior face lie in `T_t = ker continuityMatrix t` (`bubbleTest_mem`, `edgeLift_mem`,
`vfaceLift_mem`, `hfaceLift_mem`). Their trace and cell moments are computed in closed form. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Finset Matrix

/-- Coefficient of `sᵉ` in the edge bubble `s^(i+1)(1-s)`, for all `i, e`. -/
def ebCoeff (i e : ℕ) : ℚ := (if e = i + 1 then 1 else 0) - (if e = i + 2 then 1 else 0)

/-- Coefficient of `sᵉ` in the hat `1 - s`. -/
def lowHat (e : ℕ) : ℚ := (if e = 0 then 1 else 0) - (if e = 1 then 1 else 0)

/-- Coefficient of `sᵉ` in the hat `s`. -/
def highHat (e : ℕ) : ℚ := if e = 1 then 1 else 0

/-- Coefficient of `XᵉYᵈ` in the one-sided lift on side `σ`: the hat across `σ` (value `1` on `σ`,
`0` on the opposite side) times the edge bubble `s^(i+1)(1-s)` along `σ`. -/
def liftCoeff : Side → ℕ → ℕ → ℕ → ℚ
  | .west, i, e, d => lowHat e * ebCoeff i d
  | .east, i, e, d => highHat e * ebCoeff i d
  | .south, i, e, d => ebCoeff i e * lowHat d
  | .north, i, e, d => ebCoeff i e * highHat d

/-- Coefficient of `XᵉYᵈ` in the cell bubble `X^(i+1)(1-X) Y^(j+1)(1-Y)`. -/
def bubbleCoeff (i j e d : ℕ) : ℚ := ebCoeff i e * ebCoeff j d

/-- The broken scalar on the six rectangles whose coefficient of `XᵉYᵈ` on rectangle `ρ` is
`F ρ e d`. Only the values at `ρ < 6` and `e, d ≤ t` are read (`sc_scalarOf`). -/
def scalarOf (t : ℕ) (F : ℕ → ℕ → ℕ → ℚ) : Fin (scalarSize 6 t) → ℚ :=
  fun s => F (decodeScalar t s.val).1 (decodeScalar t s.val).2.1 (decodeScalar t s.val).2.2

theorem sc_scalarOf (t : ℕ) (F : ℕ → ℕ → ℕ → ℚ) (ρ e d : ℕ) (hρ : ρ < 6) (he : e < t + 1)
    (hd : d < t + 1) : sc (scalarOf t F) ρ e d = F ρ e d := by
  unfold sc
  rw [dif_pos ⟨hρ, he, hd⟩]
  simp only [scalarOf, decodeScalar_encode t ρ e d he hd]

/-- `scalarOf t F` reads `F` only at `ρ < 6` and `e, d ≤ t`. -/
theorem scalarOf_congr (t : ℕ) (F G : ℕ → ℕ → ℕ → ℚ)
    (h : ∀ ρ < 6, ∀ e < t + 1, ∀ d < t + 1, F ρ e d = G ρ e d) : scalarOf t F = scalarOf t G := by
  funext s
  have hs := s.isLt
  have hk : 0 < (t + 1) * (t + 1) := by positivity
  simp only [scalarOf, decodeScalar]
  exact h _ (by rw [Nat.div_lt_iff_lt_mul hk]; simpa [scalarSize, Nat.mul_assoc] using hs) _
    (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))

theorem sc_add {m p : ℕ} (v w : Fin (scalarSize m p) → ℚ) (ρ e d : ℕ) :
    sc (v + w) ρ e d = sc v ρ e d + sc w ρ e d := by
  unfold sc
  split_ifs
  · rfl
  · simp

/-- The cell bubble on rectangle `ρ` with exponents `i, j < t - 1`, zero on the other rectangles. -/
def bubbleTest (t : ℕ) (ρ : Fin 6) (i j : Fin (t - 1)) : Fin (scalarSize 6 t) → ℚ :=
  scalarOf t fun ρ' e d => if ρ' = ρ.val then bubbleCoeff i j e d else 0

/-- The one-sided lift on side `σ` of rectangle `ρ` with exponent `i < t - 1`, zero on the other
rectangles. It lies in `T_t` when `(ρ, σ)` is an exterior segment (`edgeLift_mem`). -/
def edgeLift (t : ℕ) (ρ : Fin 6) (σ : Side) (i : Fin (t - 1)) : Fin (scalarSize 6 t) → ℚ :=
  scalarOf t fun ρ' e d => if ρ' = ρ.val then liftCoeff σ i e d else 0

/-- The lift across the vertical face `L | R`: east lift on `L` plus west lift on `R`. It lies in
`T_t` when `(L, R)` is a vertical face of the six rectangles (`vfaceLift_mem`). -/
def vfaceLift (t : ℕ) (L R : Fin 6) (i : Fin (t - 1)) : Fin (scalarSize 6 t) → ℚ :=
  edgeLift t L .east i + edgeLift t R .west i

/-- The lift across the horizontal face `B | A`: north lift on `B` plus south lift on `A`. It lies
in `T_t` when `(B, A)` is a horizontal face of the six rectangles (`hfaceLift_mem`). -/
def hfaceLift (t : ℕ) (B A : Fin 6) (i : Fin (t - 1)) : Fin (scalarSize 6 t) → ℚ :=
  edgeLift t B .north i + edgeLift t A .south i

/-- The trace coefficient formula: `G 0 x` on the west side, `Σ_{e ≤ t} G e x` on the east side,
`G x 0` on the south side and `Σ_{d ≤ t} G x d` on the north side. For `x ≤ t` it is the
coefficient of `sˣ` in the trace on side `σ` of `Σ_{e, d ≤ t} G e d XᵉYᵈ`, and it reads `G` only at
`e, d ≤ t` (`traceCoeff_congr`). -/
def traceCoeff (t : ℕ) : Side → (ℕ → ℕ → ℚ) → ℕ → ℚ
  | .west, G, x => G 0 x
  | .east, G, x => ∑ e ∈ range (t + 1), G e x
  | .south, G, x => G x 0
  | .north, G, x => ∑ d ∈ range (t + 1), G x d

/-- Trace moment on side `σ` of rectangle `ρ`: the monomial formula for `∫₀¹ sᵐ v_ρ ds`; zero for
`ρ ≥ 6` (`traceMoment_of_ge`). -/
def traceMoment (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : ℕ) (σ : Side) (m : ℕ) : ℚ :=
  ∑ y ∈ range (t + 1), traceCoeff t σ (fun e d => sc v ρ e d) y / (m + y + 1)

theorem traceMoment_of_ge (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : ℕ) (σ : Side) (m : ℕ)
    (hρ : 6 ≤ ρ) : traceMoment t v ρ σ m = 0 := by
  unfold traceMoment
  refine sum_eq_zero fun y _ => ?_
  have h0 : (fun e d => sc v ρ e d) = fun _ _ => (0 : ℚ) := by
    funext e d
    exact sc_eq_zero v ρ e d (by omega)
  rw [h0]
  cases σ <;> simp [traceCoeff]

theorem westMoment_eq (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ m : ℕ) :
    westMoment t v ρ m = traceMoment t v ρ .west m := rfl

theorem eastMoment_eq (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ m : ℕ) :
    eastMoment t v ρ m = traceMoment t v ρ .east m := rfl

theorem southMoment_eq (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ m : ℕ) :
    southMoment t v ρ m = traceMoment t v ρ .south m := rfl

theorem northMoment_eq (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ m : ℕ) :
    northMoment t v ρ m = traceMoment t v ρ .north m := rfl

/-! ### One-variable coefficient sums -/

theorem eb_sum (t i : ℕ) (hi : i + 2 ≤ t) : ∑ e ∈ range (t + 1), ebCoeff i e = 0 := by
  simp only [ebCoeff, sum_sub_distrib, sum_ite_eq', mem_range, if_pos (show i + 1 < t + 1 by omega),
    if_pos (show i + 2 < t + 1 by omega), sub_self]

theorem eb_zero (i : ℕ) : ebCoeff i 0 = 0 := by
  simp only [ebCoeff, if_neg (show 0 ≠ i + 1 by omega), if_neg (show 0 ≠ i + 2 by omega), sub_self]

theorem lowHat_sum (t : ℕ) (ht : 1 ≤ t) : ∑ e ∈ range (t + 1), lowHat e = 0 := by
  simp only [lowHat, sum_sub_distrib, sum_ite_eq', mem_range, if_pos (show 0 < t + 1 by omega),
    if_pos (show 1 < t + 1 by omega), sub_self]

theorem highHat_sum (t : ℕ) (ht : 1 ≤ t) : ∑ e ∈ range (t + 1), highHat e = 1 := by
  simp only [highHat, sum_ite_eq', mem_range, if_pos (show 1 < t + 1 by omega)]

theorem lowHat_zero : lowHat 0 = 1 := by simp [lowHat]

theorem highHat_zero : highHat 0 = 0 := by simp [highHat]

/-- `∫₀¹ sᵐ s^(i+1)(1-s) ds = bw m i` from the coefficients, for `i + 2 ≤ t`. -/
theorem eb_moment (t i m : ℕ) (hi : i + 2 ≤ t) :
    ∑ y ∈ range (t + 1), ebCoeff i y / ((m : ℚ) + y + 1) = bw m i := by
  simp only [ebCoeff, sub_div, ite_div, one_div, zero_div, sum_sub_distrib, sum_ite_eq', mem_range,
    if_pos (show i + 1 < t + 1 by omega), if_pos (show i + 2 < t + 1 by omega), bw]
  push_cast
  ring

/-! ### Traces of the lifts and bubbles -/

theorem liftCoeff_trace (t : ℕ) (σ' σ : Side) (i x : ℕ) (hi : i + 2 ≤ t) :
    traceCoeff t σ' (liftCoeff σ i) x = if σ' = σ then ebCoeff i x else 0 := by
  cases σ' <;> cases σ <;>
    simp [traceCoeff, liftCoeff, ← sum_mul, ← mul_sum, eb_sum t i hi, lowHat_sum t (by omega),
      highHat_sum t (by omega), eb_zero, lowHat_zero, highHat_zero]

theorem bubble_trace (t : ℕ) (σ : Side) (i j x : ℕ) (hi : i + 2 ≤ t) (hj : j + 2 ≤ t) :
    traceCoeff t σ (bubbleCoeff i j) x = 0 := by
  cases σ <;> simp [traceCoeff, bubbleCoeff, ← sum_mul, ← mul_sum, eb_sum t i hi, eb_sum t j hj,
    eb_zero]

theorem traceCoeff_congr (t : ℕ) (σ : Side) (G G' : ℕ → ℕ → ℚ) (x : ℕ) (hx : x < t + 1)
    (h : ∀ e < t + 1, ∀ d < t + 1, G e d = G' e d) : traceCoeff t σ G x = traceCoeff t σ G' x := by
  cases σ
  · exact h 0 (by omega) x hx
  · exact sum_congr rfl fun e he => h e (mem_range.mp he) x hx
  · exact h x hx 0 (by omega)
  · exact sum_congr rfl fun d hd => h x hx d (mem_range.mp hd)

theorem traceCoeff_add (t : ℕ) (σ : Side) (G G' : ℕ → ℕ → ℚ) (x : ℕ) :
    traceCoeff t σ (fun e d => G e d + G' e d) x = traceCoeff t σ G x + traceCoeff t σ G' x := by
  cases σ <;> simp [traceCoeff, sum_add_distrib]

theorem traceCoeff_zero (t : ℕ) (σ : Side) (x : ℕ) : traceCoeff t σ (fun _ _ => 0) x = 0 := by
  cases σ <;> simp [traceCoeff]

theorem edgeLift_traceCoeff (t : ℕ) (ρ0 : Fin 6) (σ : Side) (i : Fin (t - 1)) (ρ : ℕ) (σ' : Side)
    (x : ℕ) (hρ : ρ < 6) (hx : x < t + 1) :
    traceCoeff t σ' (fun e d => sc (edgeLift t ρ0 σ i) ρ e d) x =
      if ρ = ρ0.val ∧ σ' = σ then ebCoeff i x else 0 := by
  have hi : i.val + 2 ≤ t := by have := i.isLt; omega
  rw [traceCoeff_congr t σ' _ (fun e d => if ρ = ρ0.val then liftCoeff σ i e d else 0) x hx
    fun e he d hd => sc_scalarOf t _ ρ e d hρ he hd]
  by_cases h : ρ = ρ0.val
  · simp only [h, if_true, true_and]
    exact liftCoeff_trace t σ' σ i x hi
  · simp only [h, if_false, false_and]
    exact traceCoeff_zero t σ' x

theorem bubbleTest_traceCoeff (t : ℕ) (ρ0 : Fin 6) (i j : Fin (t - 1)) (ρ : ℕ) (σ : Side) (x : ℕ)
    (hρ : ρ < 6) (hx : x < t + 1) :
    traceCoeff t σ (fun e d => sc (bubbleTest t ρ0 i j) ρ e d) x = 0 := by
  have hi : i.val + 2 ≤ t := by have := i.isLt; omega
  have hj : j.val + 2 ≤ t := by have := j.isLt; omega
  rw [traceCoeff_congr t σ _ (fun e d => if ρ = ρ0.val then bubbleCoeff i j e d else 0) x hx
    fun e he d hd => sc_scalarOf t _ ρ e d hρ he hd]
  by_cases h : ρ = ρ0.val
  · simp only [h, if_true]
    exact bubble_trace t σ i j x hi hj
  · simp only [h, if_false]
    exact traceCoeff_zero t σ x

theorem edgeLift_traceMoment (t : ℕ) (ρ0 : Fin 6) (σ : Side) (i : Fin (t - 1)) (ρ : ℕ) (σ' : Side)
    (m : ℕ) (hρ : ρ < 6) :
    traceMoment t (edgeLift t ρ0 σ i) ρ σ' m = if ρ = ρ0.val ∧ σ' = σ then bw m i else 0 := by
  have hi : i.val + 2 ≤ t := by have := i.isLt; omega
  unfold traceMoment
  rw [sum_congr rfl fun y hy => by rw [edgeLift_traceCoeff t ρ0 σ i ρ σ' y hρ (mem_range.mp hy)]]
  split_ifs
  · exact eb_moment t i m hi
  · simp

theorem bubbleTest_traceMoment (t : ℕ) (ρ0 : Fin 6) (i j : Fin (t - 1)) (ρ : ℕ) (σ : Side) (m : ℕ)
    (hρ : ρ < 6) : traceMoment t (bubbleTest t ρ0 i j) ρ σ m = 0 := by
  unfold traceMoment
  exact sum_eq_zero fun y hy => by
    rw [bubbleTest_traceCoeff t ρ0 i j ρ σ y hρ (mem_range.mp hy), zero_div]

theorem bubbleTest_cellMoment (t : ℕ) (ρ0 : Fin 6) (i j : Fin (t - 1)) (ρ a b : ℕ) (hρ : ρ < 6) :
    cellMoment t (bubbleTest t ρ0 i j) ρ a b = if ρ = ρ0.val then bw a i * bw b j else 0 := by
  have hi : i.val + 2 ≤ t := by have := i.isLt; omega
  have hj : j.val + 2 ≤ t := by have := j.isLt; omega
  unfold cellMoment bubbleTest
  rw [sum_congr rfl fun e he => sum_congr rfl fun d hd => by
    rw [sc_scalarOf t _ ρ e d hρ (mem_range.mp he) (mem_range.mp hd)]]
  split_ifs
  · rw [← eb_moment t i a hi, ← eb_moment t j b hj, sum_mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun d _ => by rw [bubbleCoeff, div_mul_div_comm]
  · simp

theorem traceMoment_add (t : ℕ) (v w : Fin (scalarSize 6 t) → ℚ) (ρ : ℕ) (σ : Side) (m : ℕ) :
    traceMoment t (v + w) ρ σ m = traceMoment t v ρ σ m + traceMoment t w ρ σ m := by
  unfold traceMoment
  simp only [sc_add, traceCoeff_add, add_div, sum_add_distrib]

theorem vfaceLift_traceMoment (t : ℕ) (L R : Fin 6) (i : Fin (t - 1)) (ρ : ℕ) (σ : Side) (m : ℕ)
    (hρ : ρ < 6) : traceMoment t (vfaceLift t L R i) ρ σ m =
      (if ρ = L.val ∧ σ = .east then bw m i else 0) + (if ρ = R.val ∧ σ = .west then bw m i else 0) := by
  rw [vfaceLift, traceMoment_add, edgeLift_traceMoment t L .east i ρ σ m hρ,
    edgeLift_traceMoment t R .west i ρ σ m hρ]

theorem hfaceLift_traceMoment (t : ℕ) (B A : Fin 6) (i : Fin (t - 1)) (ρ : ℕ) (σ : Side) (m : ℕ)
    (hρ : ρ < 6) : traceMoment t (hfaceLift t B A i) ρ σ m =
      (if ρ = B.val ∧ σ = .north then bw m i else 0) +
        (if ρ = A.val ∧ σ = .south then bw m i else 0) := by
  rw [hfaceLift, traceMoment_add, edgeLift_traceMoment t B .north i ρ σ m hρ,
    edgeLift_traceMoment t A .south i ρ σ m hρ]

/-! ### Membership in `T_t` -/

theorem six_vface_spec : ∀ f ∈ six.vfaces, f.1 < 6 ∧ f.2.1 < 6 ∧ f.1 ≠ f.2.1 := by decide

theorem six_hface_spec : ∀ f ∈ six.hfaces, f.1 < 6 ∧ f.2 < 6 ∧ f.1 ≠ f.2 := by decide

/-- A broken scalar whose east and west traces agree on every vertical face, and whose north and
south traces agree on every horizontal face, lies in `T_t`. -/
theorem mem_T (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : ∀ f ∈ six.vfaces, ∀ m < t + 1, traceCoeff t .east (fun e d => sc v f.1 e d) m =
      traceCoeff t .west (fun e d => sc v f.2.1 e d) m)
    (hh : ∀ f ∈ six.hfaces, ∀ m < t + 1, traceCoeff t .north (fun e d => sc v f.1 e d) m =
      traceCoeff t .south (fun e d => sc v f.2 e d) m) :
    v ∈ LinearMap.ker (continuityMatrix t).mulVecLin := by
  have hrows : ∀ row ∈ continuityRows t, ∑ ρ ∈ range 6, ∑ e ∈ range (t + 1), ∑ d ∈ range (t + 1),
      row.entry ρ e d * sc v ρ e d = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      obtain ⟨hL, hR, hLR⟩ := six_vface_spec f hf
      have := hv f hf m (List.mem_range.mp hm')
      simp only [ScalarRow.entry]
      rw [scalar_cslice v f.1 f.2.1 m hL hR hLR (List.mem_range.mp hm')]
      simp only [traceCoeff] at this
      rw [this, sub_self]
    · obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp h2
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      obtain ⟨hB, hA, hBA⟩ := six_hface_spec f hf
      have := hh f hf m (List.mem_range.mp hm')
      simp only [ScalarRow.entry]
      rw [scalar_hslice v f.1 f.2 m hB hA hBA (List.mem_range.mp hm')]
      simp only [traceCoeff] at this
      rw [this, sub_self]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  rw [Pi.zero_apply, ← hrows _ (List.get_mem (continuityRows t) i)]
  exact sum_scalar 6 t ((continuityRows t).get i).entry v

theorem bubbleTest_mem (t : ℕ) (ρ0 : Fin 6) (i j : Fin (t - 1)) :
    bubbleTest t ρ0 i j ∈ LinearMap.ker (continuityMatrix t).mulVecLin := by
  apply mem_T
  · intro f hf m hm
    obtain ⟨hL, hR, _⟩ := six_vface_spec f hf
    rw [bubbleTest_traceCoeff t ρ0 i j _ _ m hL hm, bubbleTest_traceCoeff t ρ0 i j _ _ m hR hm]
  · intro f hf m hm
    obtain ⟨hB, hA, _⟩ := six_hface_spec f hf
    rw [bubbleTest_traceCoeff t ρ0 i j _ _ m hB hm, bubbleTest_traceCoeff t ρ0 i j _ _ m hA hm]

private theorem ext_vfaces : ∀ (σ : Side) (ρ0 : Fin 6), (ρ0.val, σ) ∈ six.exterior →
    ∀ f ∈ six.vfaces, ¬ (f.1 = ρ0.val ∧ Side.east = σ) ∧ ¬ (f.2.1 = ρ0.val ∧ Side.west = σ) := by
  intro σ; cases σ <;> decide

private theorem ext_hfaces : ∀ (σ : Side) (ρ0 : Fin 6), (ρ0.val, σ) ∈ six.exterior →
    ∀ f ∈ six.hfaces, ¬ (f.1 = ρ0.val ∧ Side.north = σ) ∧ ¬ (f.2 = ρ0.val ∧ Side.south = σ) := by
  intro σ; cases σ <;> decide

/-- A one-sided lift on an exterior segment lies in `T_t`. -/
theorem edgeLift_mem (t : ℕ) (ρ0 : Fin 6) (σ : Side) (i : Fin (t - 1))
    (hext : (ρ0.val, σ) ∈ six.exterior) :
    edgeLift t ρ0 σ i ∈ LinearMap.ker (continuityMatrix t).mulVecLin := by
  apply mem_T
  · intro f hf m hm
    obtain ⟨hL, hR, _⟩ := six_vface_spec f hf
    obtain ⟨h1, h2⟩ := ext_vfaces σ ρ0 hext f hf
    rw [edgeLift_traceCoeff t ρ0 σ i _ _ m hL hm, edgeLift_traceCoeff t ρ0 σ i _ _ m hR hm,
      if_neg h1, if_neg h2]
  · intro f hf m hm
    obtain ⟨hB, hA, _⟩ := six_hface_spec f hf
    obtain ⟨h1, h2⟩ := ext_hfaces σ ρ0 hext f hf
    rw [edgeLift_traceCoeff t ρ0 σ i _ _ m hB hm, edgeLift_traceCoeff t ρ0 σ i _ _ m hA hm,
      if_neg h1, if_neg h2]

private theorem vface_match : ∀ L R : Fin 6, (L.val, R.val, (none : Option ℕ)) ∈ six.vfaces →
    ∀ f ∈ six.vfaces, (f.1 = L.val ↔ f.2.1 = R.val) := by decide

private theorem hface_match : ∀ B A : Fin 6, (B.val, A.val) ∈ six.hfaces →
    ∀ f ∈ six.hfaces, (f.1 = B.val ↔ f.2 = A.val) := by decide

theorem traceCoeff_sum (t : ℕ) (v w : Fin (scalarSize 6 t) → ℚ) (ρ : ℕ) (σ : Side) (x : ℕ) :
    traceCoeff t σ (fun e d => sc (v + w) ρ e d) x =
      traceCoeff t σ (fun e d => sc v ρ e d) x + traceCoeff t σ (fun e d => sc w ρ e d) x := by
  simp only [sc_add, traceCoeff_add]

/-- The lift across a vertical face of the six rectangles lies in `T_t`. -/
theorem vfaceLift_mem (t : ℕ) (L R : Fin 6) (i : Fin (t - 1))
    (hf0 : (L.val, R.val, (none : Option ℕ)) ∈ six.vfaces) :
    vfaceLift t L R i ∈ LinearMap.ker (continuityMatrix t).mulVecLin := by
  apply mem_T
  · intro f hf m hm
    obtain ⟨hL, hR, _⟩ := six_vface_spec f hf
    have hiff := vface_match L R hf0 f hf
    rw [vfaceLift, traceCoeff_sum, traceCoeff_sum, edgeLift_traceCoeff t L .east i _ _ m hL hm,
      edgeLift_traceCoeff t R .west i _ _ m hL hm, edgeLift_traceCoeff t L .east i _ _ m hR hm,
      edgeLift_traceCoeff t R .west i _ _ m hR hm]
    by_cases h : f.1 = L.val
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  · intro f hf m hm
    obtain ⟨hB, hA, _⟩ := six_hface_spec f hf
    rw [vfaceLift, traceCoeff_sum, traceCoeff_sum, edgeLift_traceCoeff t L .east i _ _ m hB hm,
      edgeLift_traceCoeff t R .west i _ _ m hB hm, edgeLift_traceCoeff t L .east i _ _ m hA hm,
      edgeLift_traceCoeff t R .west i _ _ m hA hm]
    simp

/-- The lift across a horizontal face of the six rectangles lies in `T_t`. -/
theorem hfaceLift_mem (t : ℕ) (B A : Fin 6) (i : Fin (t - 1))
    (hf0 : (B.val, A.val) ∈ six.hfaces) :
    hfaceLift t B A i ∈ LinearMap.ker (continuityMatrix t).mulVecLin := by
  apply mem_T
  · intro f hf m hm
    obtain ⟨hL, hR, _⟩ := six_vface_spec f hf
    rw [hfaceLift, traceCoeff_sum, traceCoeff_sum, edgeLift_traceCoeff t B .north i _ _ m hL hm,
      edgeLift_traceCoeff t A .south i _ _ m hL hm, edgeLift_traceCoeff t B .north i _ _ m hR hm,
      edgeLift_traceCoeff t A .south i _ _ m hR hm]
    simp
  · intro f hf m hm
    obtain ⟨hB, hA, _⟩ := six_hface_spec f hf
    have hiff := hface_match B A hf0 f hf
    rw [hfaceLift, traceCoeff_sum, traceCoeff_sum, edgeLift_traceCoeff t B .north i _ _ m hB hm,
      edgeLift_traceCoeff t A .south i _ _ m hB hm, edgeLift_traceCoeff t B .north i _ _ m hA hm,
      edgeLift_traceCoeff t A .south i _ _ m hA hm]
    by_cases h : f.1 = B.val
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
