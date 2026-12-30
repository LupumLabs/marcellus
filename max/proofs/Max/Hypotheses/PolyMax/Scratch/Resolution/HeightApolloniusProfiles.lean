import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusShape

/-! # At least half the source profiles are distinct

Normalize each distance function by its value at one observation.
The normalization eliminates exactly the positive constant factors.
Past the quadratic chart price every fiber has at most two labels.
This lower bound on the number of distinct distance profiles
alone gives no count of roots, rank estimate or lower bound on the cost
of arbitrary interpolation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProfiles

open Finset HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusStretch
open scoped Classical

set_option autoImplicit false
noncomputable section

def profile (S : Set Space) (x p : Space) (y : S) := dist y.val p / dist x p

variable {ι : Type*} {S : Set Space} {K : ℕ} {x u v : Space} {p : ι → Space} {s : Finset ι}

theorem normalized (hx : x ∈ S) (xu : x ≠ u) (xv : x ≠ v) :
    profile S x u = profile S x v ↔
      ∃ d : ℝ, 0 < d ∧ ∀ y ∈ S, dist y u = d*dist y v := by
  have a := dist_pos.mpr xu
  have b := dist_pos.mpr xv
  constructor
  · intro h
    refine ⟨dist x u / dist x v,div_pos a b,fun y hy => ?_⟩
    have eq : dist y u / dist x u = dist y v / dist x v := congrFun h ⟨y,hy⟩
    rw [div_mul_eq_mul_div,eq_div_iff b.ne',mul_comm (dist x u)]
    exact (div_eq_div_iff a.ne' b.ne').mp eq
  rintro ⟨d,hd,h⟩
  funext y
  rw [profile,profile,h y y.property,h x hx,mul_div_mul_left _ _ hd.ne']

theorem repeated (hx : x ∈ S) (xu : x ≠ u) (xv : x ≠ v)
    (same : profile S x u = profile S x v) :
    ∃ t : ℝ, ∀ y ∈ S, dist y u^2 = t * dist y v^2 := by
  obtain ⟨d,_,hd⟩ := (normalized hx xu xv).mp same
  exact ⟨d^2,fun y hy => by rw [hd y hy,mul_pow]⟩

theorem fiber (price : Limited S K) (many : K < S.encard) (hx : x ∈ S)
    (off : ∀ i ∈ s, x ≠ p i) (inj : Set.InjOn p s)
    (f : S → ℝ) : (s.filter fun i => profile S x (p i) = f).card ≤ 2 := by
  let T := s.filter fun i => profile S x (p i) = f
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  have aux (j) (hj : j ∈ T.erase i) :
      j ∈ s ∧ p j ≠ p i ∧
      ∃ a : ℝ, ∀ y ∈ S, dist y (p j)^2 = a * dist y (p i)^2 := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp mem
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨hj,fun e => ne (inj hj hi e),
      repeated hx (off j hj) (off i hi) (hj'.trans hi'.symm)⟩
  have one : (T.erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨mj,ne,_,l⟩ := aux j hj
    obtain ⟨mk,nk,_,r⟩ := aux k hk
    exact inj mj mk (matching price many ne nk l r)
  rw [← card_erase_add_one hi]
  exact Nat.succ_le_succ one

theorem count (price : Limited S K) (many : K < S.encard) (hx : x ∈ S)
    (off : ∀ i ∈ s, x ≠ p i) (inj : Set.InjOn p s) :
    s.card ≤ 2 * (s.image fun i => profile S x (p i)).card :=
  card_le_mul_card_image s 2 fun f _ => fiber price many hx off inj f

theorem labels {n : ℕ} {p : Fin n → Space} (price : Limited S K)
    (many : K < S.encard) (hx : x ∈ S) (off : ∀ i, x ≠ p i) (inj : Function.Injective p) :
    n ≤ 2 * (univ.image fun i => profile S x (p i)).card := by
  simpa only [card_univ,Fintype.card_fin] using
    count price many hx (s := univ) (fun i _ => off i) inj.injOn

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProfiles
