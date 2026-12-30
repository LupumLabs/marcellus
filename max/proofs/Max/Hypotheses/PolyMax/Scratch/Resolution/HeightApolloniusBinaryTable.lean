import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRich

/-! # Physical square-law obstructions at starts and attained folds

The index j chooses the initial observations or one whole column
of attained ordinary folds. Every row is billed once on that column.
The independent label set may depend on j. A separate assertion
applies to any sufficiently large collection of occupied positions,
even when selected using several moving-strength labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTable

open HeightApolloniusBinaryRich HeightApolloniusPanel HeightApolloniusRate
open SignSpread SignSpread.DeleteWitness SignSpread.Rates SignSpread.ArcColumn
open Set Filter

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {d m : ℕ} {D : ℕ → ℕ}

theorem occupied_set (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ S : Finset Space, (S : Set Space) ⊆ occupied A →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → 2^(u+2) < S.card →
        Rich A.p S (D n) m u (S.card/(2*n)) := by
  filter_upwards [HeightApolloniusBinaryRich.finite sub hd hm] with n get
  intro inst A hard S inc u lo hi many
  exact get A.p A.q none S
    (fun x hx => HeightApolloniusTrackOccupied.rows hard _ (inc hx)) u lo hi many

theorem columns (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ j ∈ cols A, Rich A.p (layer A j) (D n) m (depth n d - 2) (A.T.card/(2*n)) := by
  filter_upwards [occupied_set sub hd hm,room sub hd] with n get enough
  intro inst A hard j hj
  let S := A.T.image (read A j)
  have eq : (S : Set Space) = layer A j := Finset.coe_image
  have len : S.card = A.T.card := Finset.card_image_of_injOn (injective hard hj)
  have big := enough.1
  have many : 2^(depth n d-2+2) < S.card := by
    rw [len,Nat.sub_add_cancel (by omega : 2 ≤ depth n d)]
    exact hard.2.2.2.1
  have h := get A hard S (by rw [eq]; exact member hj) _ (by omega) (by omega) many
  rwa [eq,len] at h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTable
