import Orient.Swap.Finite

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete
open LJ.Local (eu)

private lemma regularity_nonneg (a : Params) (i : ℕ) (X T : Patch) :
    0 ≤ regularity a i X T := by
  have list {α : Type} (L : List α) (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
      0 ≤ (L.map f).prod := by
    refine List.prod_nonneg fun y hy => ?_
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact h x
  unfold regularity
  dsimp only
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · exact prod_nonneg fun _ _ => (Swap.step_range _).1
  · refine prod_nonneg fun _ _ => ?_
    split
    · exact (Swap.step_range _).1
    exact zero_le_one
  · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => list _ _ fun _ => (Swap.step_range _).1
  · exact prod_nonneg fun _ _ => list _ _ fun _ => (Swap.step_range _).1

theorem channel_one {a : Params} {l : ℕ → ℝ} {i : ℕ} {p : Period}
    {z : Plane} {Y A : Cloud} {P F : Patch}
    (sub : A ⊆ keepBits (a.topBit i) Y)
    (mem : P ∈ completions a i p (z,keepBits (a.topBit i) Y \ A,F) A true)
    (inside : ∀ v ∈ (patch (a.R i) true).filter (· ∈ band a i),
      cap (K₀ a*a.R i) ‖P v-z‖ = 1)
    (stars : ∀ v ∈ patch (a.R i) true, Concrete.star (support p (keepBits (a.topBit i) Y))
      (l i) (a.τ/2) a.τ 1.3 (P v) (fun k => P (v+eu k)) = 1)
    (reg : regularity a i P (motion (a.R i) (l i) p (z,keepBits (a.topBit i) Y \ A,F)) = 1)
    (det : detect a i (l i) p (z,keepBits (a.topBit i) Y \ A,F) (keepBits (a.topBit i) Y) = 1) :
    1 ≤ prelim a l i p z Y := by
  let W := keepBits (a.topBit i) Y
  let C := W \ A
  have hF : F ∈ labels a i C := mem.2.2.1
  have eq : C ∪ A = W := sdiff_union_of_subset sub
  refine le_trans ?_ (single_le_sum (f := fun B => ∑' f : labels a i (W \ B),
    weight a l i p (z,W \ B,f) B true) (fun _ _ => tsum_nonneg fun _ => le_max_left _ _)
    (mem_powerset.mpr sub))
  have := Swap.finite_labels a i C
  let _ := Fintype.ofFinite (labels a i C)
  rw [tsum_fintype]
  refine le_trans ?_ (single_le_sum (f := fun f : labels a i C =>
    weight a l i p (z,C,f) A true) (fun _ _ => le_max_left _ _) (mem_univ ⟨F,hF⟩))
  let _ : Fintype (completions a i p (z,C,F) A true) :=
    fintypeOfFinsetCardLe _ Swap.completion_count
  change 1 ≤ weight a l i p (z,C,F) A true
  unfold weight
  dsimp only
  rw [eq,det]
  simp only [↓reduceIte,mul_one,tsum_fintype]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (single_le_sum ?_ (mem_univ (⟨P,mem⟩ : completions a i p (z,C,F) A true)))
  · rw [prod_eq_one inside,prod_eq_one stars,reg,mul_one,mul_one]
  · intro Q _
    exact mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => (Swap.step_range _).1)
      (prod_nonneg fun _ _ => (Swap.star_range ..).1)) (regularity_nonneg ..)

end Orient.Rec
