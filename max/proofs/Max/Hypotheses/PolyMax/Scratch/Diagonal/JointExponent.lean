import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScreen

/-! # An exponential menu chosen before the direction

At precision L one can afford up to 2^L signed transport plans.
No bound on edges per plan or on the heights of the coefficients
enters the fee. For linear L the residual angular exception has area
at most 2^(-L), with a uniform loss of n + 2·2^(6L) starts. The extra power
pays for simultaneous derivative tests on all transport plans.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent

open SignSpread JointScreen JointTransport Filter MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal

variable {n c L d b : ℕ}

theorem initial (pos : 0 < n) (hl : L ≤ n) (small : c ≤ 2^L) (b : ℕ) :
    RayFoldZone.price n L b + RayClusterLine.price n L + (2^L)^2 * fee n c ≤
      2 * RayFoldPrice.constant b * n^11 * 2^(3*L) := by
  let M := RayFoldPrice.constant b
  have free : RayDipoleMenu.price n ≤ M*n^11 := by
    have h := RayFoldPrice.polynomial pos (Nat.zero_le n) b
    simp only [RayFoldBuy.price,RayFoldBuy.base,pow_zero,mul_zero,one_pow,one_mul,mul_one] at h
    unfold M
    omega
  have extra : (2^L)^2 * (c * RayDipoleMenu.price n) ≤ M*n^11 * 2^(3*L) := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul small free)).trans_eq
    rw [mul_comm 3 L,pow_mul]
    ring
  have a := Nat.add_le_add (RayFoldPrice.polynomial pos hl b) extra
  rw [fee,mul_add,← add_assoc]
  exact a.trans_eq (by unfold M; ring)

def leading (b : ℕ) := 2 * RayFoldPrice.constant b + RayFoldPrice.constant shift

theorem polynomial (pos : 0 < n) (hl : L ≤ n) (small : c ≤ 2^L) (b : ℕ) :
    cost n L b c ≤ leading b * n^11 * 2^(4*L) := by
  have core := initial pos hl small b
  have extra : RayFoldZone.price n L shift ≤ RayFoldPrice.constant shift * n^11 * 2^(3*L) := by
    apply le_trans _ (RayFoldPrice.polynomial pos hl shift)
    rw [RayFoldBuy.price]
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*L ≤ 4*L by omega)
  have a := core.trans (Nat.mul_le_mul_left _ power)
  have h := Nat.mul_le_mul small extra
  rw [mul_left_comm,← pow_add,show L+3*L=4*L by omega] at h
  exact (Nat.add_le_add a h).trans_eq (by unfold leading; ring)

def bits (n d : ℕ) := Rates.depth n d / 32

theorem eventually_small (hd : 0 < d) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ bits n d ∧ n ≤ 2^(bits n d) ∧
      ∀ c ≤ 2^(bits n d), cost n (bits n d) b c ≤ 2^(5*bits n d) := by
  have h : 0 < 64*d*32 := by omega
  filter_upwards [Rate.poly (leading b) (64*d*32) 11 h,
    Rate.poly 1 (64*d*32) 1 h,eventually_ge_atTop (2*(64*d*32))] with n pay small hn
  have eq : bits n d = n/(64*d*32) := Nat.div_div_eq_div_mul ..
  rw [← eq] at pay small
  refine ⟨by rw [eq]; exact (Nat.le_div_iff_mul_le h).mpr hn,by simpa using small,?_⟩
  intro c size
  apply (polynomial (by omega : 0 < n) (eq.le.trans (Nat.div_le_self ..)) size b).trans
  exact (Nat.mul_le_mul_right _ pay).trans_eq (by
    rw [← pow_add,show bits n d + 4 * bits n d = 5*bits n d by omega])

theorem removed (pos : 2 ≤ bits n d) (small : n ≤ 2^(bits n d)) :
    2^(bits n d) * (n + 2 * 2^(6*bits n d)) ≤ 2^(Rates.depth n d/4) := by
  let L := bits n d
  have q : n ≤ 2^(6*L) := small.trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  have c : 3 ≤ 2^L := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) pos)
  change 2^L*(n + 2*2^(6*L)) ≤ _
  calc
    _ ≤ 2^L*(3*2^(6*L)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2^L*(2^L*2^(6*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c)
    _ = 2^(8*L) := by rw [← pow_add,← pow_add,show L+(L+6*L)=8*L by omega]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold L bits; omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent
