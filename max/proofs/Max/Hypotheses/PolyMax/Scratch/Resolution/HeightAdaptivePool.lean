import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRows

/-! # A shared chart after one polynomial population loss

For any finite nonempty set S off an n-site array, any b and L, a
subsample T satisfies

  (b+1) |S| ≤ n (34n+b+1) 2^(3L+75) |T|.

Either one ball of relative radius 2^(−L−22) covers T or all rows of
T lie in one narrow annular cone with the same two reciprocal scales.
In the cone, at most 2b labels are exceptional across the entire sample.
In particular b = 0 is allowed. No determinant or derivative hypothesis
is required, and sites may coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePool

open Electrostatics SplitScale HeightAdaptiveRows HeightAdaptiveZone HeightAnnulusBands Finset

set_option autoImplicit false
noncomputable section

variable {n b K L : ℕ} [NeZero n] {p : Fin n → Space} {c : Space} {S : Finset Space}

def overhead (n b L : ℕ) := (34*n+b+1)*2^(3*L+75)

theorem fixed (lim : Limit p b L K S)
    (rad : ∀ x ∈ S, gap p x = dist x c) (pos : ∀ x ∈ S, 0 < dist x c) :
    (b+1)*S.card ≤ overhead n b L * K := by
  let P := fun x => b < (middle p c x).card
  let U := S.filter P
  let V := S.filter fun x => ¬ P x
  have u : U ⊆ S := filter_subset ..
  have v : V ⊆ S := filter_subset ..
  have h := heavy (lim.mono u) (fun x hx => rad x (u hx)) (fun x hx => pos x (u hx))
    (fun _ hx => (mem_filter.mp hx).2)
  have z := light (lim.mono v) (fun x hx => pos x (v hx))
    (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := S) P,mul_add]
  refine (Nat.add_le_add h (Nat.mul_le_mul_left (b+1) z)).trans ?_
  have bins : (b+1)*(n/(b+1)+1) ≤ n+b+1 := by
    rw [mul_add,mul_one]
    have := Nat.mul_div_le n (b+1)
    omega
  rw [← mul_assoc (b+1),show 3*(L+25) = 3*L+75 by omega]
  have x := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 75 (3*L))
  refine (Nat.add_le_add_left (Nat.mul_le_mul bins (Nat.mul_le_mul_right K x)) _).trans_eq ?_
  unfold overhead
  ring

theorem bound (lim : Limit p b L K S) (off : ∀ x ∈ S, ∀ i, x ≠ p i) :
    (b+1)*S.card ≤ n * overhead n b L * K := by
  classical
  let T (i) := S.filter fun x => gap p x = dist x (p i)
  have sub (i) : T i ⊆ S := filter_subset ..
  have cap (i) : (b+1)*(T i).card ≤ overhead n b L * K :=
    fixed (lim.mono (sub i)) (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => dist_pos.mpr (off x (sub i hx) i))
  have incl : S ⊆ univ.biUnion T := by
    intro x hx
    obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card incl).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ => cap i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem select (off : ∀ x ∈ S, ∀ i, x ≠ p i) (ne : S.Nonempty) (b L : ℕ) :
    ∃ T ⊆ S, T.Nonempty ∧ Shared p b L T ∧
      (b+1)*S.card ≤ n * overhead n b L * T.card := by
  classical
  obtain ⟨x,hx⟩ := ne
  have singleton : Shared p b L {x} := by
    refine .inl ⟨x,mem_singleton_self _,?_⟩
    intro y hy
    obtain rfl := mem_singleton.mp hy
    rw [HeightMomentBox.near,dist_self,mul_zero]
    exact (HeightMomentBox.positive (off _ hx) L).le
  let choices := S.powerset.filter (Shared p b L)
  have first : {x} ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),singleton⟩
  obtain ⟨T,hT,best⟩ := exists_max_image choices Finset.card ⟨_,first⟩
  obtain ⟨mem,common⟩ := mem_filter.mp hT
  have lim : Limit p b L T.card S :=
    fun U inc shared => best U (mem_filter.mpr ⟨mem_powerset.mpr inc,shared⟩)
  exact ⟨T,mem_powerset.mp mem,card_pos.mp ((card_pos.mpr (singleton_nonempty x)).trans_le
    (best _ first)),common,bound lim off⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePool
