import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentCover

/-! # Quantizing occupied relative boxes

A ball of radius 2R where each selected root has gap at least R
needs at most 2^(3(L+g+23)) transverse cells of depth g. This
geometric step costs exponentially in L, even when the underlying
moment estimate only charges a logarithmic determinant loss.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGrid

open SplitScale HeightMomentBox Finset

set_option autoImplicit false
noncomputable section

variable {L g n : ℕ} {x y c : Space} {R : ℝ}

def width (L g : ℕ) (R : ℝ) := R / (2:ℝ)^(L+g+21)

abbrev Grid (L g : ℕ) := Fin 3 → Fin (2^(L+g+23))

def box (c : Space) (R : ℝ) (w : Grid L g) (x : Space) :=
  ∀ i, ((w i).val:ℝ) * width L g R ≤ x i - c i + 2*R ∧
    x i - c i + 2*R < ((w i).val+1:ℝ) * width L g R

theorem find (L g : ℕ) (pos : 0 < R) (hit : dist x c < 2*R) :
    ∃ w : Grid L g, box c R w x := by
  let z (i : Fin 3) := x i - c i + 2*R
  have side (i) : 0 < z i ∧ z i < 4*R := by
    have small : |x i - c i| < 2*R := by
      rw [← PiLp.sub_apply,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans_lt (dist_eq_norm x c ▸ hit)
    unfold z
    constructor <;> linarith [(abs_lt.mp small).1,(abs_lt.mp small).2]
  let δ := width L g R
  have dp : 0 < δ := by unfold δ width; positivity
  have limit : 4*R = (2:ℝ)^(L+g+23)*δ := by
    unfold δ width
    rw [show L+g+23 = (L+g+21)+2 by omega,pow_add]
    field_simp
    ring
  have low (i) : 0 ≤ z i / δ := div_nonneg (side i).1.le dp.le
  have bound (i) : ⌊z i / δ⌋₊ < 2^(L+g+23) := by
    rw [Nat.floor_lt (low i),div_lt_iff₀ dp]
    push_cast
    exact (side i).2.trans_eq limit
  refine ⟨fun i => ⟨_,bound i⟩,fun i => ?_⟩
  exact ⟨(le_div_iff₀ dp).mp (Nat.floor_le (low i)),
    (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)⟩

theorem diameter {w : Grid L g} (pos : 0 < R)
    (hx : box c R w x) (hy : box c R w y) :
    dist x y ≤ 2 * width L g R := by
  let δ := width L g R
  have dp : 0 < δ := by unfold δ width; positivity
  have cmp (i) : ((x-y) i)^2 ≤ δ^2 := by
    rw [PiLp.sub_apply,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold δ
    rw [abs_le]
    constructor <;> linarith [(hx i).1,(hx i).2,(hy i).1,(hy i).2]
  have low := sum_le_sum (s := univ) fun i _ => cmp i
  rw [← EuclideanSpace.real_norm_sq_eq,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at low
  rw [dist_eq_norm]
  change ‖x-y‖ ≤ 2*δ
  nlinarith [sq_nonneg δ]

theorem discount [NeZero n] {p : Fin n → Space} {w : Grid L g} {D : ℕ} (pos : 0 < R)
    (hx : box c R w x) (hy : box c R w y) (low : (2:ℝ)^D * R ≤ gap p x) :
    near p x (L+D) g y := by
  apply le_trans (mul_le_mul_of_nonneg_left (diameter pos hx hy) (by positivity))
  rw [width, radius, show L+g+21 = (L+20)+g+1 by omega, pow_succ,pow_add,
    show L+D+20 = L+20+D by omega,pow_add _ (L+20) D]
  field_simp
  linarith only [low]

theorem close [NeZero n] {p : Fin n → Space} {w : Grid L g} (pos : 0 < R)
    (hx : box c R w x) (hy : box c R w y) (low : R ≤ gap p x) :
    near p x L g y :=
  discount (D := 0) pos hx hy (by simpa only [pow_zero,one_mul] using low)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGrid
