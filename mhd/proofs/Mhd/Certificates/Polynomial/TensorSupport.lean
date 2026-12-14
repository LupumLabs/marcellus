import Mhd.Certificates.Polynomial.Tensor

/-!
# Contact on a product of selected shells

Choose two letters in each coordinate, then retain only the shells of
a minimum-mass rule in each changed block. Testing just these points
already gives the full pattern optimum. At the optimum every retained
point is a contact, and any two optimizers agree on the retained points.
The alphabets outside this binary subgrid play no role in the proof.
-/

namespace Mhd.Certificates.Polynomial.Product
noncomputable section

open Finset _root_.Polynomial Mhd.Certificates.Polynomial.SignedMoments

section Block

variable {n k : ℕ} {α : Fin n → Type*} {z y x : ∀ i, α i} {B : ℝ}

/-- A support is chosen once for the whole function class. When the
budget covers the block, retain all its nonzero binary shells. -/
structure ShellSupport (n k : ℕ) where
  shells : Finset (Fin n)
  card : shells.card = min n (k+1)
  optimum : k < n → (mass (Exchange.rule sample shells))⁻¹ = blockError n k

theorem shellSupport_nonempty (n k : ℕ) : Nonempty (ShellSupport n k) := by
  classical
  by_cases h : k < n
  · have hm : blockError n k ∈ shellErrors n k := max'_mem _ _
    rcases mem_insert.mp hm with he | he
    · exact (h.not_ge (blockError_eq_zero_iff.mp he)).elim
    obtain ⟨s,hs,he⟩ := mem_image.mp he
    exact ⟨s, by rw [min_eq_right h]; exact (mem_powersetCard.mp hs).2, fun _ => he⟩
  exact ⟨univ,by rw [min_eq_left (by omega),card_univ,Fintype.card_fin],fun hk => (h hk).elim⟩

/-- The input uses the chosen pair of letters and a retained shell size. -/
def ShellSupport.Test (S : ShellSupport n k) (z y x : ∀ i, α i) : Prop :=
  ∃ i ∈ S.shells, ∃ t ∈ (univ : Finset (Fin n)).powersetCard (i.val+1),
    x = (fun j => if j ∈ t then y j else z j)

theorem ShellSupport.Test.ne {S : ShellSupport n k} (ht : S.Test z y x)
    (hy : ∀ i, y i ≠ z i) : x ≠ z := by
  obtain ⟨i,_,t,ht,rfl⟩ := ht
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.card by rw [(mem_powersetCard.mp ht).2]; omega)
  exact Function.ne_iff.mpr ⟨j,by simpa [hj] using hy j⟩

/-- If every shell is retained, every changed input belongs to some
test after choosing the second letters of the binary subgrid. -/
theorem ShellSupport.exists_test [∀ i, Nontrivial (α i)] (S : ShellSupport n k)
    (hk : n ≤ k+1) (hx : x ≠ z) :
    ∃ y, (∀ i, y i ≠ z i) ∧ S.Test z y x := by
  classical
  choose a ha using fun i => exists_ne (z i)
  let t := univ.filter fun i => x i ≠ z i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : t.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ t
  have hall : S.shells = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [S.card,min_eq_left hk,card_univ,Fintype.card_fin])
  refine ⟨fun j => if j ∈ t then x j else a j,fun j => ?_,⟨t.card-1,by omega⟩,
    by rw [hall]; exact mem_univ _,t,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · dsimp only
    split
    · next hj => exact (mem_filter.mp hj).2
    exact ha j
  · exact (Nat.sub_add_cancel hp).symm
  funext j
  by_cases h : x j = z j <;> simp [t,h]

private theorem shell_contact {ι : Type*} {s : Finset ι} {g : ι → ℝ} {u : ℝ}
    (hs : 0 < s.card) (he : ∑ i ∈ s, g i = (s.card : ℝ) * u)
    (hb : ∀ i ∈ s, |g i| ≤ B) :
    |u| ≤ B ∧ (|u| = B → ∀ i ∈ s, |g i| = B) := by
  have ha := abs_sum_le_sum_abs g s
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ha
  have h := ha.trans (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul] at h
  refine ⟨le_of_mul_le_mul_left h (by exact_mod_cast hs),fun hu => ?_⟩
  apply (sum_eq_sum_iff_of_le hb).mp
  rw [sum_const,nsmul_eq_mul,← hu]
  exact le_antisymm (by simpa [sum_const,nsmul_eq_mul,hu] using sum_le_sum hb) ha

/-- Bounding all points in the chosen shells forces the sharp lower
bound. Equality forces saturation point by point, even before averaging. -/
theorem Interaction.support_bound {f : (∀ i, α i) → ℝ} (hf : Interaction k f)
    (S : ShellSupport n k) (z y : ∀ i, α i) (hB : 0 ≤ B)
    (hb : ∀ x, S.Test z y x → |f x| ≤ B) :
    blockError n k * |f z| ≤ B ∧
      (blockError n k * |f z| = B → ∀ x, S.Test z y x → |f x| = B) := by
  by_cases hk : n ≤ k
  · rw [blockError_eq_zero_iff.mpr hk,zero_mul]
    exact ⟨hB,fun h x hx => le_antisymm (hb x hx) (h ▸ abs_nonneg _)⟩
  have hd := lt_of_not_ge hk
  obtain ⟨p,hp,he⟩ := hf.shell z y
  have hz : f z = p.eval 1 := by simpa using he 0
  let g (t : Finset (Fin n)) := f (fun j => if j ∈ t then y j else z j)
  have hs (i) (hi : i ∈ S.shells) :
      |p.eval (sample i)| ≤ B ∧ (|p.eval (sample i)| = B →
        ∀ t ∈ (univ : Finset (Fin n)).powersetCard (i.val+1), |g t| = B) := by
    apply shell_contact
    · rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_pos i.isLt
    · rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact he _
    exact fun t ht => hb _ ⟨i,hi,t,ht,rfl⟩
  let w := Exchange.weight sample S.shells
  have hw (i) : w i ≠ 0 := Exchange.weight_ne_zero sample_injective sample_ne_one
  have hsum (i) (hi : i ∈ S.shells) : |w i| * |p.eval (sample i)| ≤ |w i| * B :=
    mul_le_mul_of_nonneg_left (hs i hi).1 (abs_nonneg _)
  have hdeg : p.degree < S.shells.card := by
    rw [S.card,min_eq_right hd]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have ha : |f z| ≤ ∑ i ∈ S.shells, |w i| * |p.eval (sample i)| := by
    rw [hz,Exchange.eval_rule sample_injective hdeg]
    simpa only [abs_mul,w,Exchange.weight] using abs_sum_le_sum_abs
      (fun i => w i * p.eval (sample i)) S.shells
  have hm : mass (Exchange.rule sample S.shells) = ∑ i ∈ S.shells, |w i| := by
    simpa [mass,Exchange.cost,w] using
      (Exchange.rule_cost (x := sample) (s := S.shells) (c := fun _ => 1))
  have hpos : 0 < ∑ i ∈ S.shells, |w i| :=
    sum_pos (fun i _ => abs_pos.mpr (hw i)) (card_pos.mp (by rw [S.card]; omega))
  rw [← S.optimum hd,hm,inv_mul_le_iff₀ hpos,sum_mul]
  refine ⟨ha.trans (sum_le_sum hsum),?_⟩
  rintro h x ⟨i,hi,t,ht,rfl⟩
  have h' : |f z| = ∑ i ∈ S.shells, |w i| * B := by
    rw [← sum_mul,← h,mul_inv_cancel_left₀ hpos.ne']
  have heq := le_antisymm (sum_le_sum hsum) (h'.symm.trans_le ha)
  exact (hs i hi).2 (mul_left_cancel₀ (abs_pos.mpr (hw i)).ne'
    ((sum_eq_sum_iff_of_le hsum).mp heq i hi)) t ht


end Block

section Patterns

variable {ι : Type*} {n k : ι → ℕ} {α : (i : ι) → Fin (n i) → Type*}
  {S : ∀ i, ShellSupport (n i) (k i)} {z y x : ∀ i j, α i j}
  {s : Finset ι} {f g : (∀ i j, α i j) → ℝ} {B : ℝ}

/-- Test only the selected binary shells in each changed block. -/
def Panel (S : ∀ i, ShellSupport (n i) (k i)) (z y x : ∀ i j, α i j) (s : Finset ι) : Prop :=
  (∀ i ∈ s, (S i).Test (z i) (y i) (x i)) ∧ ∀ i ∉ s, x i = z i

theorem Panel.pattern (hx : Panel S z y x s) (hy : ∀ i j, y i j ≠ z i j) :
    Pattern z x s := fun i =>
  ⟨fun hi => (hx.1 i hi).ne (hy i),fun h => by by_contra hi; exact h (hx.2 i hi)⟩

variable [DecidableEq ι]

private theorem panel_insert_iff {i : ι} (hi : i ∉ s) :
    Panel S z y x (insert i s) ↔
      (S i).Test (z i) (y i) (x i) ∧ Panel S (Function.update z i (x i)) y x s := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha i (mem_insert_self _ _),fun j hj => ?_,fun j hj => ?_⟩
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      exact ha j (mem_insert_of_mem hj)
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
    rw [Function.update_of_ne h]
    exact hb j (by simp [hj,h])
  rintro ⟨ht,ha,hb⟩
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ht
    have h := ha j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] at h
    exact h
  intro j hj
  simp only [mem_insert,not_or] at hj
  exact (hb j hj.2).trans (Function.update_of_ne hj.1 _ _)

/-- An error bound on the panel alone forces the product lower bound.
Equality forces contact at every point of that same panel. -/
theorem Separate.panel_bound (hf : Separate k f) (S : ∀ i, ShellSupport (n i) (k i))
    (z y : ∀ i j, α i j) (s : Finset ι) (hB : 0 ≤ B)
    (hb : ∀ x, Panel S z y x s → |f x| ≤ B) :
    (∏ i ∈ s, blockError (n i) (k i)) * |f z| ≤ B ∧
      ((∏ i ∈ s, blockError (n i) (k i)) * |f z| = B →
        ∀ x, Panel S z y x s → |f x| = B) := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [prod_empty,one_mul]
    refine ⟨hb z (by simp [Panel]),fun h x hx => ?_⟩
    rw [show x = z from funext fun i => hx.2 i (notMem_empty _),h]
  | @insert i s hi ih =>
    let D := ∏ j ∈ s, blockError (n j) (k j)
    have hD : 0 ≤ D := prod_nonneg fun _ _ => blockError_nonneg
    have hnext (u) (hu : (S i).Test (z i) (y i) u) :=
      ih (Function.update z i u) (fun x hx => hb x (by
        have h : x i = u := (hx.2 i hi).trans (Function.update_self _ _ _)
        apply (panel_insert_iff hi).mpr
        rw [h]
        exact ⟨hu,hx⟩))
    have he (u) : |f (Function.update z i u) * D| = D * |f (Function.update z i u)| := by
      rw [abs_mul,abs_of_nonneg hD,mul_comm]
    have hc := ((hf i z).mul (Interaction.const (k := 0) D)).support_bound
      (S i) (z i) (y i) hB (fun u hu => (he u).trans_le (hnext u hu).1)
    simp only [he] at hc
    simp only [Function.update_eq_self] at hc
    rw [prod_insert hi,mul_assoc]
    refine ⟨hc.1,fun h x hx => ?_⟩
    obtain ⟨ht,hx⟩ := (panel_insert_iff hi).mp hx
    exact (hnext _ ht).2 (hc.2 h _ ht) x hx

/-- Two normalized optimizers agree on every panel point, including
the sign. This does not assert uniqueness on unsampled shells. -/
theorem Separate.panel_rigidity (hf : Separate k f) (hg : Separate k g)
    (S : ∀ i, ShellSupport (n i) (k i)) (z y : ∀ i j, α i j) (s : Finset ι)
    (hz : f z = 1) (hz' : g z = 1)
    (hb : ∀ x, Panel S z y x s → |f x| ≤ ∏ i ∈ s, blockError (n i) (k i))
    (hb' : ∀ x, Panel S z y x s → |g x| ≤ ∏ i ∈ s, blockError (n i) (k i)) :
    ∀ x, Panel S z y x s → f x = g x := by
  let E := ∏ i ∈ s, blockError (n i) (k i)
  have hE : 0 ≤ E := prod_nonneg fun _ _ => blockError_nonneg
  have ha : Separate k (fun x => f x + g x) := fun i x => (hf i x).add (hg i x)
  have hsum := ha.panel_bound S z y s (add_nonneg hE hE)
    (fun x hx => (abs_add_le _ _).trans (add_le_add (hb x hx) (hb' x hx)))
  intro x hx
  have h1 := (hf.panel_bound S z y s hE hb).2 (by rw [hz,abs_one,mul_one]) x hx
  have h2 := (hg.panel_bound S z y s hE hb').2 (by rw [hz',abs_one,mul_one]) x hx
  rcases abs_eq_abs.mp (h1.trans h2.symm) with h | h
  · exact h
  have h3 := hsum.2 (by rw [hz,hz',abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1+1),
    mul_add,mul_one]) x hx
  rw [h,neg_add_cancel,abs_zero] at h3
  have h0 : g x = 0 := abs_eq_zero.mp (h2.trans (by linarith only [h3]))
  rw [h,h0,neg_zero]

omit [DecidableEq ι] in
theorem panel_nonempty (S : ∀ i, ShellSupport (n i) (k i)) (z y : ∀ i j, α i j)
    (s : Finset ι) (hs : ∀ i ∈ s, 0 < n i) : ∃ x, Panel S z y x s := by
  classical
  have h (i : ι) (hi : i ∈ s) : ∃ u, (S i).Test (z i) (y i) u := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S i).shells.card by
      rw [(S i).card]
      exact lt_min (hs i hi) (Nat.succ_pos _))
    obtain ⟨t,ht⟩ := powersetCard_nonempty.mpr
      (show j.val+1 ≤ (univ : Finset (Fin (n i))).card by simp)
    exact ⟨_,j,hj,t,ht,rfl⟩
  choose u hu using h
  refine ⟨fun i => if hi : i ∈ s then u i hi else z i,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [dif_pos hi] using hu i hi
  simp [hi]

/-- An input witnessing the lower bound can always be taken from the
fixed panel. In particular this tests strict bounds at their endpoint. -/
theorem Separate.panel_lower (hf : Separate k f) (S : ∀ i, ShellSupport (n i) (k i))
    (z y : ∀ i j, α i j) (s : Finset ι) (hs : ∀ i ∈ s, 0 < n i) :
    ∃ x, Panel S z y x s ∧ (∏ i ∈ s, blockError (n i) (k i)) * |f z| ≤ |f x| := by
  by_contra! h
  have he := hf.panel_bound S z y s
    (mul_nonneg (prod_nonneg fun _ _ => blockError_nonneg) (abs_nonneg _))
    (fun x hx => (h x hx).le)
  obtain ⟨x,hx⟩ := panel_nonempty S z y s hs
  exact (h x hx).ne (he.2 rfl x hx)

/-- Any downward-closed constraints, including arbitrary mixtures of
weak and strict caps, have exactly the same feasibility on the panels
as on all inputs. The two witnesses need not be the same function. -/
theorem panel_iff [Fintype ι] (S : ∀ i, ShellSupport (n i) (k i))
    (z y : ∀ i j, α i j) (hy : ∀ i j, y i j ≠ z i j)
    (P : Finset ι → ℝ → Prop) (hP : ∀ s, Antitone (P s)) :
    (∃ f, Separate k f ∧ f z = 1 ∧ ∀ (s : Finset ι) x, Panel S z y x s → P s |f x|) ↔
      ∃ f, Separate k f ∧ f z = 1 ∧ ∀ (s : Finset ι) x, Pattern z x s → P s |f x| := by
  constructor
  · rintro ⟨f,hf,hz,h⟩
    obtain ⟨g,hg,hg',hb⟩ := pattern_minimizer z k
    refine ⟨g,hg,hg',fun s x hx => ?_⟩
    obtain ⟨u,hu,he⟩ := hf.panel_lower S z y s hx.pos
    rw [hz,abs_one,mul_one] at he
    exact hP s ((hb s x hx).trans he) (h s u hu)
  rintro ⟨f,hf,hz,h⟩
  exact ⟨f,hf,hz,fun s x hx => h s x (hx.pattern hy)⟩

/-- Bounds known only where all blocks have changed extend to arbitrary
inputs. Each block still at its target costs one inverse error factor
when that factor is finite. -/
theorem Separate.extension_bound [Fintype ι] [∀ i j, Nontrivial (α i j)]
    (hf : Separate k f) (hn : ∀ i, 0 < n i)
    (hb : ∀ u, (∀ i, u i ≠ z i) → |f u| ≤ B) (hx : Pattern z x s) :
    (∏ i ∈ sᶜ, blockError (n i) (k i)) * |f x| ≤ B := by
  obtain ⟨u,hu,he⟩ := hf.pattern_lower x sᶜ (fun i _ => hn i)
  refine he.trans (hb u fun i => ?_)
  by_cases hi : i ∈ s
  · have h : u i = x i := by
      by_contra h
      exact (mem_compl.mp ((hu i).mpr h)) hi
    exact h ▸ (hx i).mp hi
  have h : x i = z i := by by_contra h; exact hi ((hx i).mpr h)
  rw [← h]
  exact (hu i).mp (mem_compl.mpr hi)

/-- One below the full interaction order in every block, the optimum
on the all-changed pattern specifies the entire function uniquely. -/
theorem unique_full_pattern [Fintype ι] [∀ i j, Nontrivial (α i j)]
    (z : ∀ i j, α i j) (hk : ∀ i, n i = k i + 1) :
    ∃! f, Separate k f ∧ f z = 1 ∧ ∀ x, (∀ i, x i ≠ z i) →
      |f x| ≤ ∏ i, blockError (n i) (k i) := by
  classical
  obtain ⟨f,hf,hz,hb⟩ := pattern_minimizer z k
  refine ⟨f,⟨hf,hz,fun x hx => hb univ x (fun i => by simp [hx i])⟩,?_⟩
  rintro g ⟨hg,hz',hb'⟩
  let S (i) := Classical.choice (shellSupport_nonempty (n i) (k i))
  have hall (x) (hx : ∀ i, x i ≠ z i) : g x = f x := by
    choose y hy ht using fun i => (S i).exists_test (hk i).le (hx i)
    refine hg.panel_rigidity hf S z y univ hz' hz (fun u hu => ?_)
      (fun u hu => hb _ _ (hu.pattern hy)) x ⟨fun i _ => ht i, by simp⟩
    exact hb' u fun i => (hu.pattern hy i).mp (mem_univ _)
  have hd : Separate k (fun x => g x - f x) := by
    intro i x
    have hsub (a b : ℝ) : a - b = a + b * (-1) := by ring
    simp only [hsub]
    exact (hg i x).add ((hf i x).mul (Interaction.const (k := 0) (-1)))
  funext x
  let s := univ.filter fun i => x i ≠ z i
  have hx : Pattern z x s := fun i => by simp [s]
  have he := hd.extension_bound (fun i => by rw [hk]; omega)
    (B := 0) (fun u hu => by rw [hall u hu,sub_self,abs_zero]) hx
  have hp : 0 < ∏ i ∈ sᶜ, blockError (n i) (k i) := by
    refine prod_pos fun i _ => blockError_nonneg.lt_of_ne (fun h => ?_)
    have := blockError_eq_zero_iff.mp h.symm
    rw [hk] at this
    omega
  exact eq_of_abs_sub_nonpos (le_of_mul_le_mul_left (he.trans_eq (mul_zero _).symm) hp)

end Patterns

end
end Mhd.Certificates.Polynomial.Product
