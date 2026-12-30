import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Closest
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Coefficients

/-! # Attaining four on the real-position lifts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {i o : Fin n} {e : Equiv.Perm (Fin n)}
  {s : Finset (Fin n)} {B : ℝ} (d : Fin n → ℕ)

private def factors (t : Fin n → ℝ) (v : Finset (Fin n)) := ∏ j ∈ v, t j

private theorem real_product {a : Fin n → ℂ} {z : Point n} (hz : system p a z = 0)
    (real : RealPosition z) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (t : Fin n → ℝ) :
    (test e s (factors t) z).re = ∏ j ∈ s, (1 + t j * (edge e (radii z) j).re) := by
  rw [real_test hz real,prod_one_add]
  exact sum_congr rfl fun v _ => (prod_mul_distrib).symm

private def gain (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n)) (B : ℝ)
    (k : ℕ) (j : Fin n) := (B * weight p i o e k j)⁻¹

private theorem positive (gp : General p) (near : Closest p o i) (hn : 2 ≤ n)
    (inc : ∀ j ∈ s, Incident e i j) (big : 1 < B) :
    ∀ᶠ k in atTop, Positive p (input d o k) e s (factors (gain p i o e B k)) := by
  filter_upwards [s.eventually_all.mpr fun j hj =>
    Closest.edge_bound d gp near hn (inc j hj) big,eventually_gt_atTop 0] with k le pk
  intro z hz real
  rw [real_product hz real]
  refine prod_nonneg fun j hj => ?_
  have w := weight_pos gp.injective near.1 hn pk e j
  have pos := zero_lt_one.trans big
  rw [gain,← div_eq_inv_mul,← neg_le_iff_add_nonneg',le_div_iff₀ (by positivity),neg_one_mul]
  exact (abs_le.mp (le j hj z hz real)).1

private theorem realize (gp : General p) (near : Closest p o i) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) {R : ℝ} (high : R < (1 + 1/B)^s.card) :
    ∀ᶠ k in atTop, ∃ z ∈ positiveFiber p (ray d o k),
      R < (test e s (factors (gain p i o e B k)) z).re := by
  let u := fun _ : Fin n => true
  obtain ⟨z,hz,w,uniq⟩ := cube d gp.injective near.1 hn e u
  have lim (j) : Tendsto (fun k =>
      1 + gain p i o e B k j * (edge e (radii (z k)) j).re) atTop (𝓝 (1 + 1/B)) := by
    have conv := (w j).div_const B
    rw [show parity e u j = 1 by simp [parity,polarity,u]] at conv
    apply (conv.const_add 1).congr'
    filter_upwards with k
    simp only [gain,div_eq_mul_inv,mul_inv]
    ring
  have prod : Tendsto (fun k => ∏ j ∈ s, (1 + gain p i o e B k j *
      (edge e (radii (z k)) j).re)) atTop (𝓝 ((1 + 1/B)^s.card)) := by
    rw [← prod_const]
    exact tendsto_finsetProd s fun j _ => lim j
  filter_upwards [ray_full d gp o,hz,uniq,dominant_signs d gp.injective o u,
    prod.eventually (lt_mem_nhds high),eventually_gt_atTop 0]
    with k full ⟨root,real⟩ cover dom large pk
  refine ⟨z k,?_,(real_product root real e s _).symm ▸ large⟩
  obtain ⟨x,hx,eq,_⟩ := dom.unique near.1 (mul_ne_zero (polarity_ne _) (ray_pos d pk _).ne')
  rw [← cover x hx eq]
  have same : charges (ray d o k) u = ray d o k := by ext; simp [charges,polarity,u]
  have lift : signed p u x = physical p x := by
    funext j
    cases j <;> simp [u]
  rw [lift,(Full.positive (q := ray d o k) full)]
  exact ⟨x,same ▸ eq,rfl⟩

private theorem slack {ε : ℝ} (pe : 0 < ε) : ∃ B : ℝ, 1 < B ∧ 4 - ε < (1 + 1/B)^2 := by
  have cont : ContinuousAt (fun x : ℝ => (1 + 1/x)^2) 1 := by fun_prop (disch := norm_num)
  have lim : Tendsto (fun x : ℝ => (1 + 1/x)^2) (𝓝[>] 1) (𝓝 4) := by
    convert cont.continuousWithinAt.tendsto using 2
    norm_num
  have gt : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (gt.and (lim.eventually (lt_mem_nhds (sub_lt_self 4 pe)))).exists

/-- For any cyclic order use the two edges at one closest weak site.
The positivity requirement here is only on lifts at real positions. -/
theorem sharp (gp : General p) (o : Fin n) (hn : 3 ≤ n)
    (e : Equiv.Perm (Fin n)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, ∃ s : Finset (Fin n), s ≠ univ ∧ s.card = 2 ∧
      ∃ b, b ∅ = 1 ∧ Positive p (input d o k) e s b ∧
        ∃ z ∈ positiveFiber p (ray d o k), 4 - ε < (test e s b z).re := by
  have two : 2 ≤ n := by omega
  have some : (univ.erase o).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ o),card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,hi,best⟩ := exists_min_image (univ.erase o) (fun l => dist (p l) (p o)) some
  have close : Closest p o i :=
    ⟨(mem_erase.mp hi).1,fun l ne => best l (mem_erase.mpr ⟨ne,mem_univ _⟩)⟩
  let a := e.symm i
  let b := (finRotate n).symm a
  let s : Finset (Fin n) := {a,b}
  have back : finRotate n b = a := (finRotate n).apply_symm_apply _
  have diff : a ≠ b := fun eq => edge_ne two e b (by rw [back,eq])
  have sz : s.card = 2 := card_pair diff
  have cut : s ≠ univ := by
    intro eq
    rw [eq,card_univ,Fintype.card_fin] at sz
    omega
  have inc : ∀ j ∈ s, Incident e i j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact .inl (e.apply_symm_apply _)
    rw [mem_singleton.mp hj]
    exact .inr (by rw [back]; exact e.apply_symm_apply _)
  obtain ⟨B,big,high⟩ := slack pe
  have high' : 4 - ε < (1 + 1/B)^s.card := by rw [sz]; exact high
  filter_upwards [positive d gp close two inc big,realize d gp close two e s high']
    with k pos gain
  exact ⟨s,cut,sz,_,prod_empty,pos,gain⟩

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
