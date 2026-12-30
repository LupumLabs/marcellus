import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveNodes
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube

/-! # A sharp sample for the signed moment argument

All observations are on the first axis at distance at most 1/4 from
the origin. Both unused transverse coordinates vanish identically.
At each anchor, multiplying by its diagonal determinant and zero on
other rows costs at most one on the full space of signed moments.
The determinants are realized by a harmonic polynomial below. They
are not asserted to be normalized Coulomb determinants.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProfile

open HeightAdaptiveNodes BranchFlatCost BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {d : ℕ}

def rows (d : ℕ) (i : Fin (d+1)) : Space := EuclideanSpace.single 0 (node d i)

def determinant (d i : ℕ) := slope d i * (-1-slope d i)

theorem axis (i : Fin (d+1)) : rows d i 0 = node d i := by simp [rows]

theorem transverse (i : Fin (d+1)) {k : Fin 3} (nz : k ≠ 0) :
    rows d i k = 0 := by simp [rows,nz]

theorem injected (hd : 0 < d) : Function.Injective (rows d) := by
  intro i j eq
  exact Fin.ext (unique hd (by rw [← axis,← axis,eq]))

theorem radius (hd : 0 < d) (i : Fin (d+1)) : ‖rows d i‖ ≤ 1/4 := by
  have h := small hd (Nat.le_of_lt_succ i.isLt)
  simpa only [rows,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem unit (hd : 0 < d) : UnitBox (rows d) := by
  intro i j
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans ((radius hd i).trans (by norm_num))

theorem large (hd : 0 < d) (i : Fin (d+1)) :
    1 ≤ (2:ℝ)^(10*d+1)*|determinant d i| := by
  have a := lower hd (Nat.le_of_lt_succ i.isLt)
  have b := abs_le.mp (upper hd (Nat.le_of_lt_succ i.isLt))
  have low : 1 ≤ 2*|-1-slope d i| := by linarith [neg_le_abs (-1-slope d i)]
  rw [determinant,abs_mul,pow_succ]
  refine a.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right low (by positivity :
    (0:ℝ) ≤ 2^(10*d)*|slope d i.val|)]

theorem products (hd : 0 < d) (S : Finset ℕ) (sub : S ⊆ range (d+1)) :
    Cost (rows d) (fun i => ∏ j ∈ S, (rows d i 0 - node d j)) (2^S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using constant 1 (rows d)
  | @insert j S fresh ih =>
    have s := small hd (mem_range_succ_iff.mp (sub (mem_insert_self ..)))
    have leaf : Cost (rows d) (fun i => rows d i 0 - node d j) 2 := by
      refine ((coord _ _).sub (constant _ _)).mono ?_
      rw [abs_of_nonneg s.1]
      linarith [s.2]
    simp only [prod_insert fresh,card_insert_of_notMem fresh,pow_succ']
    exact leaf.mul (ih ((subset_insert ..).trans sub))

theorem cost (hd : 0 < d) (i : Fin (d+1)) :
    Cost (rows d) (fun j => if j = i then determinant d i else 0) 1 := by
  let A := (-1-slope d i)*(4:ℝ)⁻¹^d
  have h := (products hd (rest d i) (erase_subset ..)).scale A
  have amp : |A| * 2^(rest d i).card ≤ 1 := by
    have hi := Nat.le_of_lt_succ i.isLt
    have bound : |-1-slope d i| ≤ 2 := (abs_sub ..).trans (by
      norm_num
      linarith only [upper hd hi])
    rw [show A = _ from rfl,abs_mul,abs_of_pos (by positivity : 0 < (4:ℝ)⁻¹^d),
      HeightAdaptiveNodes.card hi,mul_assoc,← mul_pow]
    have dec := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4⁻¹ * 2)
      (by norm_num : (4:ℝ)⁻¹ * 2 ≤ 1) hd
    exact (mul_le_mul bound dec (by positivity) (by norm_num)).trans (by norm_num)
  refine (h.mono amp).congr fun j => ?_
  rw [axis]
  split
  · subst j
    unfold A determinant HeightAdaptiveNodes.slope
    ring
  rename_i ne
  have mem : j.val ∈ rest d i :=
    mem_erase.mpr ⟨fun e => ne (Fin.ext e),mem_range.mpr j.isLt⟩
  rw [prod_eq_zero mem (sub_self _),mul_zero]

theorem isolate (hd : 0 < d) {M : ℝ} {u : Fin (d+1) → ℝ}
    (mp : 0 ≤ M) (profile : Profile (rows d) u M) (i : Fin (d+1)) :
    |u i| * |determinant d i| ≤ M := by
  have h := (cost hd i).control mp profile 0
  simpa [moment,mon_zero,abs_mul] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProfile
