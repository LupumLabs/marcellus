import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryShared
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTable

/-! # One binary test space on every attained column

A single sample index can denote the whole static panel or any
of its layers, or observations at one chosen bias direction. In
the physical application each layer contains exactly the original
number of rows. Neither angles nor strengths must be shared between
different sample indices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFamily

open HeightApolloniusBinaryShared HeightApolloniusBinaryCode HeightApolloniusRate
open HeightApolloniusRayMix HeightApolloniusPanel SignSpread SignSpread.DeleteWitness
open SignSpread.Rates SignSpread.ArcColumn Set Filter

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {m d : ℕ} {D : ℕ → ℕ}

theorem finite (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (J : Finset ι) (p : Fin n → Space) (q : Fin n → ℝ)
      (a : ι → Option Space) (S : ι → Finset Space),
      J.Nonempty → (∀ j ∈ J, ∀ x ∈ S j, lane p q (a j) x) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → (∀ j ∈ J, 2^(u+2) < (S j).card) →
      ∀ k l, J.card ≤ 2^l → m*(k+l) ≤ (m-1)*u+m →
      ∃ C : Code n, dim C = k ∧ ∀ j ∈ J, Reject p (S j) (D n) ((S j).card/(2*n)) C := by
  filter_upwards [joint sub hd hm] with n get
  intro ι J p q a S nz seen u lo hi big k l few budget
  refine get J (fun _ => p) (fun _ => q) (fun j => {a j}) (fun j => S j)
    (fun j => (S j).card/(2*n)) nz (fun j hj x hx => ⟨_,Finset.mem_singleton_self _,
      seen j hj x hx⟩) u lo hi ?_ k l few budget
  intro j hj
  have many := big j hj
  rw [encard_coe_eq_coe_finsetCard,Nat.cast_lt,Finset.card_singleton,one_mul]
  have pay := Nat.mul_div_le (S j).card (2*n)
  rw [mul_assoc] at pay
  rw [pow_succ] at many
  omega

theorem table (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ k l, (cols A).card ≤ 2^l → m*(k+l) ≤ (m-1)*(depth n d-2)+m →
      ∃ C : Code n, dim C = k ∧ ∀ j ∈ cols A,
        Reject A.p (layer A j) (D n) (A.T.card/(2*n)) C := by
  filter_upwards [joint sub hd hm,
    HeightApolloniusBinaryRich.room sub hd] with n get enough
  intro inst A h k l few budget
  let J := cols A
  have nz : J.Nonempty := ⟨none,by simp [J,cols]⟩
  have large := enough.1
  refine get J (fun _ => A.p) (fun _ => A.q) (fun _ => {none}) (layer A)
    (fun _ => A.T.card/(2*n)) nz ?_ (depth n d-2) (by omega) (by omega) ?_ k l few budget
  · intro j hj x hx
    exact ⟨none,Finset.mem_singleton_self _,
      HeightApolloniusTrackOccupied.rows h x (member hj hx)⟩
  intro j hj
  have eq : layer A j = (↑(A.T.image (read A j)) : Set Space) := Finset.coe_image.symm
  rw [eq,encard_coe_eq_coe_finsetCard,Finset.card_image_of_injOn (injective h hj),
    Nat.cast_lt,Finset.card_singleton,one_mul]
  have many : 2^(depth n d-2+2) < A.T.card := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ depth n d)]
    exact h.2.2.2.1
  have pay := Nat.mul_div_le A.T.card (2*n)
  rw [mul_assoc] at pay
  rw [pow_succ] at many
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFamily
