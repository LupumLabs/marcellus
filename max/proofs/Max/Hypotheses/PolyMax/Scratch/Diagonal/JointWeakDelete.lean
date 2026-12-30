import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBits
import Max.Hypotheses.PolyMax.SignSpread.DeleteStart

/-! # Uniform deletion on the original weak starts

Choose a single signed transfer before the error, tolerance,
cone and starting position. It applies to all weak starts even
without a derivative bound. With an individual gain margin,
a distinct regular root of the merged array is strictly closer
to that old start than to any other old equilibrium.

At a record jump, a positive fraction of the maximizing sample
cannot claim any new root. Each such weak start necessarily fails
the displayed gain bound. This does not prove that most weak
starts have such a bound or that the number of failures is small.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDelete

open Electrostatics Conditioned Resolution.SplitScale Challenge SignSpread Finset Filter
open JointWeakDeletePair JointWeakDeleteMerge JointWeakDeleteError JointWeakDeleteGain
open JointWeakDeleteClaim JointWeakDeleteBits JointExponent JointBitBudget JointWeak
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d K L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x : Space} {i j : Fin n} {δ τ : ℝ} {T : Finset Space}

theorem compare (best : Best p q i j) (hp : Function.Injective p)
    (active : ∃ i, q i ≠ 0) (dp : 0 < δ) (le : δ ≤ 1)
    (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (root : Equilibrium p q x) (dim : x ∈ weak p q τ d) :
    Error p q (merge q i j) x δ :=
  JointWeakDeleteError.error best hp root.1 dp
    (cheap best hp active dp le tn tol root dim)

theorem shared (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∃ i, q i ≠ 0) :
    ∃ i j, Best p q i j ∧ merge q i j i = 0 ∧ (∑ a, merge q i j a) = ∑ a, q a ∧
      ∀ δ, 0 < δ → δ ≤ 1 → ∀ τ, 0 ≤ τ → τ ≤ JointWeakDeleteGuard.cost n δ →
        ∀ d x, Equilibrium p q x → x ∈ weak p q τ d →
          Error p q (merge q i j) x δ ∧
            (∀ L, Gain p q x L → Safe L δ → Claimed p q (merge q i j) x) := by
  obtain ⟨i,j,best⟩ := JointWeakDeletePair.choose hn p q
  refine ⟨i,j,best,zero q best.ne,net q i j,?_⟩
  intro δ dp le τ tn tol d x root dim
  have e := compare best hp active dp le tn tol root dim
  exact ⟨e,fun _ g s => certified active root g dp s e⟩

omit [NeZero n] in
theorem losses (hn : 2 ≤ n) (zero : ∃ i, Q i = 0) (roots : ∀ x ∈ T, Equilibrium p q x) :
    T.card - maxCount (n-1) ≤ (T.filter fun x => ¬ Claimed p q Q x).card := by
  have high : (T.filter (Claimed p q Q)).card ≤ maxCount (n-1) :=
    JointWeakDeleteClaim.count hn zero fun _ h =>
      ⟨roots _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have := card_filter_add_card_filter_not (s := T) (Claimed p q Q)
  omega

theorem expense (best : Best p q i j) (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (root : Equilibrium p q x) (lost : ¬ Claimed p q (merge q i j) x)
    (dim : x ∈ weak p q (inverse K) d) (budget : bitsFor n (2*L+28) ≤ K) :
    ¬Gain p q x L := by
  intro g
  have e := compare best hp active (pos _) (one _) (pos K).le
    (affordable (NeZero.pos n) budget) root dim
  exact lost (certified active root g (pos _) (by
    rw [Safe,inverse,mul_one_div,div_self (by positivity)]) e)

theorem schedule (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ},
      Function.Injective p → (∃ i, q i ≠ 0) →
      ∃ i j, Best p q i j ∧
        ∀ k x, Equilibrium p q x → x ∈ weak p q (inverse (cut (bits n d))) k →
          Error p q (merge q i j) x (inverse (errorBits (bits n d))) ∧
          (Gain p q x (margin (bits n d)) → Claimed p q (merge q i j) x) := by
  filter_upwards [JointWeakDeleteBits.eventual hd,eventually_ge_atTop 2] with n pay hn
  intro inst p q hp active
  obtain ⟨i,j,b,_,_,h⟩ := shared hn hp active
  refine ⟨i,j,b,fun k x root dim => ?_⟩
  obtain ⟨err,ok⟩ := h _ (pos _) (one _) _ (pos _).le pay k x root dim
  exact ⟨err,fun g => ok _ g (safe _)⟩

omit [NeZero n] in
theorem record (jump : DeleteRate.Jump n d) (hn : 2 ≤ n) (best : Best p q i j)
    (full : T.card = maxCount n) (roots : ∀ x ∈ T, Equilibrium p q x) :
    T.card < 4*d*(T.filter fun x => ¬ Claimed p q (merge q i j) x).card := by
  have many := losses hn (Q := merge q i j) ⟨i,zero q best.ne⟩ roots
  rw [full] at many ⊢
  exact jump.2.trans_le (Nat.mul_le_mul_left _ many)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDelete
