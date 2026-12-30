import Max.Hypotheses.PolyMax.Bidegree.Truncated.Basic

/-! # Splitting off a factor at the current bidegree -/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set

set_option autoImplicit false
noncomputable section

variable {α β : Type} {a b : Row α β} {S T : Rows α β} {d e : Degree} {k l : ℕ}

namespace ReducesAt

private theorem peel (eq : a.d + e = d)
    (left : ReducesAt (insert a S) d k) (right : ReducesAt T e l)
    (transfer : ∀ V : Submodule ℝ (Form α β), Contains V d S →
      Contains (V.comap (LinearMap.mulLeft ℝ a.f)) e T) :
    ReducesAt S d (k+l) := by
  classical
  obtain ⟨F,hF,first⟩ := left
  obtain ⟨G,hG,second⟩ := right
  refine ⟨F ∪ G.image (a.f * ·), (Finset.card_union_le _ _).trans
    (Nat.add_le_add hF (Finset.card_image_le.trans hG)),fun V rel all => ?_⟩
  have next : level α β e ≤ V.comap (LinearMap.mulLeft ℝ a.f) :=
    second _ (transfer V rel) fun g hg =>
      all _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hg)))
  refine first V ?_ fun f hf => all _ (Finset.mem_union.mpr (.inl hf))
  rintro r (rfl|hr) c le g hg
  · rw [← eq] at le
    have sub : c ≤ e := ⟨Nat.le_of_add_le_add_left le.1,Nat.le_of_add_le_add_left le.2⟩
    exact next (Bidegree.mono sub hg)
  exact rel r hr c le g hg

private theorem carry (eq : a.d + e = d) {V : Submodule ℝ (Form α β)}
    (rel : Contains V d S) :
    Contains (V.comap (LinearMap.mulLeft ℝ a.f)) e S := by
  intro c hc r le g hg
  change a.f * (c.f * g) ∈ V
  rw [mul_left_comm]
  exact rel c hc _ (by
    rw [← eq,add_left_comm]
    exact add_le_add_right le _) _ (mul a.mem hg)

/-- Cut by an additional affine equation and pay separately for its multiples. -/
theorem cut (eq : a.d + e = d)
    (left : ReducesAt (insert a S) d k) (right : ReducesAt S e l) :
    ReducesAt S d (k+l) := peel eq left right fun _ => carry eq

/-- If the product is already an equation, the second budget may use
the other factor. -/
theorem split (eq : a.d + e = d) (prod : a.times b ∈ S)
    (left : ReducesAt (insert a S) d k) (right : ReducesAt (insert b S) e l) :
    ReducesAt S d (k+l) := by
  refine peel eq left right fun V rel => ?_
  rintro c (rfl|hc) r le g hg
  · change a.f * (c.f * g) ∈ V
    rw [← mul_assoc]
    exact rel _ prod r (by
      change a.d + c.d + r ≤ _
      rw [← eq,add_assoc]
      exact add_le_add_right le _) g hg
  exact carry eq rel c hc r le g hg

/-- A repeated factor. Only the last copy can be taken at degree zero. -/
theorem copies {n : ℕ} (prod : a.power (n+1) ∈ S)
    (start : d = e + n • a.d)
    (bound : ∀ c : Degree, e ≤ c → c ≤ d → ReducesAt (insert a S) c k) :
    ReducesAt S d ((n+1)*k) := by
  induction n generalizing d S with
  | zero =>
    rw [show a.power (0+1) = a by cases a; simp [Row.power]] at prod
    rw [zero_add,one_mul,← insert_eq_of_mem prod]
    exact bound d (by simpa only [zero_smul,add_zero] using start.ge) le_rfl
  | succ n ih =>
    have eq : a.d + (e + n • a.d) = d := by rw [start,succ_nsmul]; ac_rfl
    have le : e ≤ e + n • a.d := le_self_add
    have top : e + n • a.d ≤ d := eq ▸ le_add_self
    rw [Row.power_succ, show (a.power (n+1)).times a = a.times (a.power (n+1)) by
      simp [Row.times,add_comm,mul_comm]] at prod
    rw [Nat.succ_mul,add_comm]
    apply split eq prod (bound d (le.trans top) le_rfl)
    apply ih (mem_insert _ _) rfl
    intro c lo hi
    have old := bound c lo (hi.trans top)
    obtain ⟨N,s,cov⟩ := old
    refine ⟨N,s,fun V rel => cov _ ?_⟩
    rintro r (rfl|hr)
    · exact rel _ (mem_insert _ _)
    exact rel _ (mem_insert_of_mem _ (mem_insert_of_mem _ hr))

end ReducesAt
end
end Max.Hypotheses.PolyMax.Bidegree
