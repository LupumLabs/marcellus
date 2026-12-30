import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayIntegral
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusQuotient

/-! # A terminal fiber priced by the rank of its sampled square laws

The cost uses only the dimension b of the binary quotient, even if
the number of given identities is exponential. At n,b,d ≤ 2^h the
upper bound is nK + 2^(b+41+18h). The K exceptions per generator
may include vanishing denominators or arbitrary numerical failures
of the cleared equations. No original frame is an input.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPrice

open Electrostatics Diagonal Diagonal.RaySurface Diagonal.RayAngle
open HeightApolloniusRelax HeightApolloniusRayTrace HeightApolloniusBasis
open HeightApolloniusFormulaSystem HeightApolloniusRayAmount Set

set_option autoImplicit false
noncomputable section

variable {n b d h K N : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Plane} {S : Set Space}

def cost (n b d K : ℕ) := n*K + price n b (degree n d)

theorem mono {u v : ℕ} (le : u ≤ v) : price n u d ≤ price n v d := by
  unfold price HeightApolloniusFormulaPrice.bound cap HeightApolloniusFormulaCount.price limit
  gcongr
  norm_num

theorem fiber (ok : RayDirection.Good p q (dir a)) (ev : ∀ y ∈ S, Event p q a y)
    (low : rank p S d K ≤ b) : S.encard ≤ cost n b d K := by
  obtain ⟨_,F,T,_,_,_,sub,small,law⟩ := build (fun y hy => (ev y hy).1.1.1) d K
  have bound := isolated (RayAngle.live a) (F := F) (S := T) (q := q)
    (fun y hy => (HeightApolloniusRayRate.lane_of_arrival (arrival ok (ev y (sub hy)))).2.1)
    (fun _ h => (law _ h).1) (fun _ h => (law _ h).2)
  have cover : S ⊆ (S \ T) ∪ T := fun _ h => or_iff_not_imp_right.mpr fun no => ⟨h,no⟩
  rw [cost,Nat.cast_add]
  exact (encard_mono cover).trans ((encard_union_le ..).trans
    (add_le_add small (bound.trans (Nat.cast_le.mpr (mono low)))))

theorem leading (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    price n b (degree n d) ≤ 2^b * (2^41*N^18) := by
  have up : N ≤ N^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have big := Nat.pow_le_pow_right one (show 2 ≤ 3 by decide)
  have dg : degree n d ≤ 5*N^2 := by
    have high := Nat.mul_le_mul hn (Nat.add_le_add hd (Nat.mul_le_mul_left 2 hn))
    unfold degree
    rw [show N*(N+2*N) = 3*N^2 by ring] at high
    omega
  have nd : n*degree n d ≤ 5*N^3 :=
    (Nat.mul_le_mul hn dg).trans_eq (by ring)
  have nb : n*b ≤ N^2 := (Nat.mul_le_mul hn hb).trans_eq (sq _).symm
  have low : 4*n*degree n d+6 ≤ 26*N^3 := by rw [mul_assoc]; omega
  have high : 7*b+6*limit n b (degree n d) (15*n+6)+1 ≤ 494*N^3 := by
    unfold limit
    rw [mul_add n]
    omega
  have ref : b ≤ 2^b*N^18 := hb.trans
    ((show N ≤ N^18 by simpa using Nat.pow_le_pow_right one (show 1 ≤ 18 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  unfold price HeightApolloniusFormulaPrice.bound HeightApolloniusPattern.chambers cap
    HeightApolloniusFormulaCount.price
  refine (Nat.add_le_add ref (Nat.mul_le_mul (Nat.pow_le_pow_left low 3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 3)))).trans ?_
  calc
    _ = 2^b*((1+26^3*494^3)*N^18) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))

theorem bits (hn : n ≤ 2^h) (hb : b ≤ 2^h) (hd : d ≤ 2^h) :
    cost n b d K ≤ n*K + 2^(b+41+18*h) := by
  unfold cost
  refine Nat.add_le_add_left ((leading Nat.one_le_two_pow hn hb hd).trans_eq ?_) _
  rw [← pow_mul,mul_comm h 18]
  simp only [pow_add,mul_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPrice
