import Order.VolumeStarDefs
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! The reflection interchanges the two blocks in every row of tests.
Permuting the lists, including all copies, preserves their products. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.StarTransport
open Concrete

lemma axis_inv (b : Bool) (v : Lattice) : axis b (axis b v) = v := by
  cases b <;> rfl

lemma axis_add (b : Bool) (v w : Lattice) : axis b (v+w) = axis b v + axis b w := by
  cases b <;> rfl

lemma axis_zero (b : Bool) : axis b 0 = 0 := by cases b <;> rfl

lemma axis_eu (b : Bool) (i : Fin 6) : axis b (eu i) = eu (spoke b i) := by
  cases b <;> fin_cases i <;> decide

lemma axis_ball (b : Bool) {v : Lattice} {n : ℕ} :
    axis b v ∈ Concrete.ball n ↔ v ∈ Concrete.ball n := by
  rw [Rec.Fibre.in_ball,Rec.Fibre.in_ball]
  cases b with
  | false => rfl
  | true =>
    change hex v.swap ≤ n ↔ _
    simp only [hex,rad,Prod.fst_swap,Prod.snd_swap,max_comm v.2.natAbs v.1.natAbs,
      add_comm v.2 v.1]

private lemma flip_turn (i : Fin 6) (b : Bool) (v : Lattice) :
    axis true (turn i b v) = turn (1-i) (!b) v := by
  have sm (t : ℤ) (w : Lattice) : axis true (t • w) = t • axis true w := rfl
  unfold turn
  rw [axis_add,sm,sm,axis_eu,axis_eu]
  cases b <;> fin_cases i <;> rfl

open Rec.Fibre (row block) in
private lemma reflection_perm (s : ℕ) (X : Patch) :
    ((tests s).map (fun f => f (X ∘ axis true))).Perm ((tests s).map (fun f => f X)) := by
  have rot (i : Fin 6) (b : Bool) :
      (X ∘ axis true) ∘ turn i b = X ∘ turn (1-i) (!b) :=
    funext fun v => congrArg X (flip_turn i b v)
  have block_eq (i : Fin 6) (b : Bool) :
      (block s i b).map (fun f => f (X ∘ axis true)) =
        (block s (1-i) (!b)).map (fun f => f X) := by
    by_cases h : s = 1 <;> simp [Rec.Fibre.block,h,rot,flip_turn,axis_zero]
  have row_perm (i : Fin 6) :
      ((row s i).map (fun f => f (X ∘ axis true))).Perm
        ((row s (1-i)).map (fun f => f X)) := by
    simp only [row,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      block_eq,Bool.not_false,Bool.not_true]
    exact List.perm_append_comm
  have t : ((List.finRange 6).map (fun i => 1-i)).Perm (List.finRange 6) := by decide
  let g := fun i => (row s i).map (fun f => f X)
  have p := t.flatMap_right g
  rw [List.flatMap_map] at p
  change (((List.finRange 6).flatMap (row s)).map _).Perm
    (((List.finRange 6).flatMap (row s)).map _)
  rw [List.map_flatMap,List.map_flatMap]
  exact (List.Perm.flatMap_left _ fun i _ => row_perm i).trans p

private lemma affine_tests (e : Plane ≃ᵢ Plane) (X : Patch) {s : ℕ} (hs : 1 ≤ s) :
    ((tests s).map (fun f => frob (f (e ∘ X)))).Perm
      ((tests s).map (fun f => frob (f X))) := by
  refine Vib.contrast_perm e.symm.toRealLinearIsometryEquiv hs _ _ 0 (-e.symm 0) ?_
  intro v _
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,Function.comp_apply,
    e.symm_apply_apply,Rec.Fibre.turn_id,sub_eq_add_neg]

lemma test_perm (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) {s : ℕ} (hs : 1 ≤ s) :
    ((tests s).map (fun f => frob (f (e ∘ X ∘ axis b)))).Perm
      ((tests s).map (fun f => frob (f X))) := by
  refine (affine_tests e (X ∘ axis b) hs).trans ?_
  cases b with
  | false => exact .refl _
  | true => simpa only [List.map_map,Function.comp_def] using (reflection_perm s X).map frob

end Orient.Evo.Volume.StarTransport
