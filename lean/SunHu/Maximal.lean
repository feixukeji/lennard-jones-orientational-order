import SunHu.Dominated

/-! Weak (1,1) inequality for centred integer squares. It is enough to
deduce Ruelle temperedness from the finite second local count moment. -/
open Finset
open scoped Classical
noncomputable section
namespace SunHu.Maximal

abbrev Site := ℤ × ℤ
def box (x : Site) (n : ℕ) :=
  Icc (x.1-n) (x.1+n) ×ˢ Icc (x.2-n) (x.2+n)

theorem center (x : Site) (n : ℕ) : x ∈ box x n := by
  simp only [box,mem_product,mem_Icc]; omega

theorem size (x : Site) (n : ℕ) : (box x n).card = (2*n+1)^2 := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc,sq]
  congr 1 <;> omega

theorem expand (x : Site) (n : ℕ) : ((box x (2*n)).card:ℝ) ≤ 4*(box x n).card := by
  rw [size,size]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem meet {x y u : Site} {i j : ℕ} (e : i ≤ j) (a : u ∈ box x i)
    (b : u ∈ box y j) : x ∈ box y (2*j) := by
  simp only [box,mem_product,mem_Icc] at *
  omega

theorem nested {x y u : Site} {i j : ℕ} (e : i ≤ j) (a : x ∈ box y j)
    (b : u ∈ box x i) : u ∈ box y (2*j) := by
  simp only [box,mem_product,mem_Icc] at *
  omega

def heavy (u : Site → ℝ) (C : ℝ) (x : Site) (n : ℕ) :=
  C*(box x n).card < ∑ y ∈ box x n, u y

theorem packing {C : ℝ} (hc : 0 ≤ C) {u : Site → ℝ} (hu : ∀ x, 0 ≤ u x)
    (r : Site → ℕ) (S B : Finset Site) (sub : ∀ x ∈ S, box x (r x) ⊆ B)
    (h : ∀ x ∈ S, heavy u C x (r x)) :
    C*S.card ≤ 4*∑ y ∈ B, u y := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · rw [e,card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => hu _)
    obtain ⟨x,hx,m⟩ := exists_max_image S r e
    let A := box x (r x)
    let E := box x (2*r x)
    have sm : S \ E ⊂ S := by
      refine ⟨sdiff_subset,fun a => ?_⟩
      exact (mem_sdiff.mp (a hx)).2 (center _ _)
    have inc : ∀ y ∈ S \ E, box y (r y) ⊆ B \ A := by
      intro y hy z hz
      obtain ⟨i,j⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨sub _ i hz,fun e' => j (meet (m _ i) hz e')⟩
    have g := ih _ sm _ inc (fun y hy => h _ (mem_sdiff.mp hy).1)
    have a : C*(A.card:ℝ) < ∑ y ∈ A, u y := h x hx
    have l : ((S ∩ E).card:ℝ) ≤ 4*(A.card:ℝ) :=
      (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (expand x (r x))
    have k := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_inter S E)
    rw [Nat.cast_add] at k
    rw [←k,←sum_sdiff (show A ⊆ B from sub x hx)]
    linarith [mul_le_mul_of_nonneg_left l hc]

def exceeds (u : Site → ℝ) (C : ℝ) (n : ℕ) (x : Site) := ∃ i ≤ n, heavy u C x i

theorem count {C : ℝ} (hc : 0 ≤ C) {u : Site → ℝ} (hu : ∀ x, 0 ≤ u x) (n : ℕ) :
    C*((((box 0 n).filter (exceeds u C n)).card):ℝ) ≤
      4*∑ y ∈ box 0 (2*n), u y := by
  let S := (box 0 n).filter (exceeds u C n)
  have e : ∀ x : Site, ∃ i ≤ n, x ∈ S → heavy u C x i := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨i,k,a⟩ := (mem_filter.mp h).2
      exact ⟨i,k,fun _ => a⟩
    · exact ⟨0,Nat.zero_le _,fun a => (h a).elim⟩
  choose r b t using e
  exact packing hc hu r S _ (fun x h _ y => nested (b x) (mem_filter.mp h).1 y) t

end SunHu.Maximal

