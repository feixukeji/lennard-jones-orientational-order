import Order.IndexWalls
import Order.WallIndex

noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete

lemma family_rotation {α : Type} (s : ℕ) (a : Fin 6) (Y : α → Patch) :
    ((tests s).map (fun f x => f (Y x ∘ turn a false))).Perm
      ((tests s).map (fun f x => f (Y x))) := by
  have rot (x : α) (k : Fin 6) (b : Bool) :
      (Y x ∘ turn a false) ∘ turn k b = Y x ∘ turn (a+k) b :=
    funext fun v => congrArg (Y x) (Rec.Fibre.turn_turn a k b v)
  have row_eq (k : Fin 6) :
      (Rec.Fibre.row s k).map (fun f x => f (Y x ∘ turn a false)) =
        (Rec.Fibre.row s (a+k)).map (fun f x => f (Y x)) := by
    by_cases h : s = 1 <;> simp [Rec.Fibre.row,Rec.Fibre.block,h,rot,Rec.Fibre.turn_turn]
  have perm : ((List.finRange 6).map (a+·)).Perm (List.finRange 6) := by
    fin_cases a <;> decide
  change (((List.finRange 6).flatMap (Rec.Fibre.row s)).map _).Perm
    (((List.finRange 6).flatMap (Rec.Fibre.row s)).map _)
  rw [List.map_flatMap,List.map_flatMap]
  simp_rw [row_eq]
  let g := fun k => (Rec.Fibre.row s k).map (fun f x => f (Y x))
  have rows : (((List.finRange 6).map (a+·)).flatMap g).Perm ((List.finRange 6).flatMap g) :=
    perm.flatMap (fun _ _ => .refl _)
  rw [List.flatMap_map] at rows
  exact rows

lemma family_align {α : Type} {s : ℕ} (hs : 1 ≤ s)
    (X Y : α → Patch) (a : Fin 6)
    (hit : ∀ x, ∃ z, ∀ v ∈ ball (4*s), X x v = Y x (turn a false v) + z)
    (price : Plane × Plane → ℝ≥0∞) (F : (α → ℝ≥0∞) → ℕ) :
    (∑ d : Fin (tests s).length, F (fun x => price ((tests s).get d (X x)))) =
      ∑ d : Fin (tests s).length, F (fun x => price ((tests s).get d (Y x))) := by
  have same : (tests s).map (fun f x => f (X x)) =
      (tests s).map (fun f x => f (Y x ∘ turn a false)) := by
    refine List.map_congr_left fun f hf => ?_
    funext x
    obtain ⟨z,hz⟩ := hit x
    exact Rec.Fibre.test_shift (Y := Y x ∘ turn a false) (z := z) hs hz hf
  have perm := family_rotation s a Y
  rw [← same] at perm
  have sums := (perm.map (fun g => F (fun x => price (g x)))).sum_eq
  have indexed {β : Type} (l : List β) (f : β → ℕ) :
      (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map f) (List.ofFn_get l)).symm.trans List.map_ofFn)
  simpa only [List.map_map,Function.comp_def,indexed] using sums

end Orient.Vib.Pinned
