import Order.PatchMark

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {S : Finset Lattice} {η δ : ℝ} {U : Correction} {z : Patch} {r : ℕ}

private def enumeration (S : Finset Lattice) (i : Fin S.card) := (S.equivFin.symm i).val

private lemma enum_inj (S : Finset Lattice) : Function.Injective (enumeration S) :=
  fun _ _ e => S.equivFin.symm.injective (Subtype.ext e)

private lemma enum_all (S : Finset Lattice) : univ.image (enumeration S) = S := by
  ext i
  exact mem_image.trans ⟨fun ⟨j,_,e⟩ => e ▸ (S.equivFin.symm j).property,
    fun hi => ⟨S.equivFin ⟨i,hi⟩,mem_univ _,by simp [enumeration]⟩⟩

private lemma by_label {k : ℕ} (ι : Fin k → Lattice) (hi : Function.Injective ι)
    (U : Correction) (l : List (Op k)) (z : Patch) (A : Finset (Fin k)) :
    mixed l (sector none U (fun _ => ∅)) (z ∘ ι) A =
      applyMarks (l.map (fun o => (ι o.1,o.2))) (listed U) z (A.image ι) := by
  induction l generalizing z A with
  | nil => simp only [mixed,List.map_nil,applyMarks,listed,image_image]; rfl
  | cons o l ih =>
    rcases o with ⟨i,_|d⟩
    · simp only [mixed,List.map_cons,applyMarks,ih,image_erase hi]
    simp only [mixed,List.map_cons,applyMarks]
    congr 1
    funext t
    have e : Function.update (z ∘ ι) i ((z ∘ ι) i + t • EuclideanSpace.single d 1) =
        vary z (ι i) d t ∘ ι := by
      funext j
      rcases eq_or_ne j i with rfl|ne
      · simp [vary]
      simp [vary,Function.update_of_ne ne,Function.update_of_ne (hi.ne ne)]
    rw [e,ih]

theorem patch_bound (h : PlaneNorm η U δ) (sep : Apart η z S)
    (o : Fin r → Mark) (lo : 1 ≤ r) (hi : r ≤ 6)
    (mem : ∀ i, (o i).1 ∈ S)
    (ok : ∀ i j, i ≠ j → (o i).1 = (o j).1 → (o i).2 ≠ none) :
    |applyMarks (List.ofFn o) (listed U) z S| ≤
      δ*markWeight (fun i => z (o i).1) := by
  let f : Fin r → Op S.card := fun i => (S.equivFin ⟨(o i).1,mem i⟩,(o i).2)
  have pos (i) : enumeration S (f i).1 = (o i).1 := by simp [f,enumeration]
  have a : allowed η none (z ∘ enumeration S) f := by
    refine ⟨fun i j ne => sep _ (S.equivFin.symm i).property _ (S.equivFin.symm j).property
      ((enum_inj S).ne ne),fun i j ne e => ok i j ne ?_⟩
    rw [← pos i,← pos j,e]
  have d := h r lo hi _ _ (fun _ => ∅) _ a
  have e : (fun t : Op S.card => (enumeration S t.1,t.2)) ∘ f = o :=
    funext fun i => Prod.ext (pos i) rfl
  rw [by_label _ (enum_inj S),enum_all,List.map_ofFn,e,tree_marks] at d
  simpa only [Function.comp_apply,pos] using d

end Orient.Vib
