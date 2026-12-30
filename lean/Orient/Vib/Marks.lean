import Orient.Records
import Orient.Design.Energy

/-! Transfer the insertion part of the labelled plane norm to unordered
root lists. Only distinct labels are marked, even for the second difference. -/
noncomputable section
open LJ Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib

lemma tree_one {k : ℕ} {p : Option Period} (x : Fin k → Plane) (o : Fin 1 → Op k) :
    tree p x o = 1 := by
  have h (f : Fin 1 → Fin 1) : ∀ i, (i.val = 0 → f i = i) ∧ (f^[1] i).val = 0 := by
    intro i
    exact ⟨fun _ => Subsingleton.elim _ _,by omega⟩
  simp [tree,h]

lemma tree_two {k : ℕ} (x : Fin k → Plane) (o : Fin 2 → Op k) :
    tree none x o = ((1+‖x (o 1).1-x (o 0).1‖)^6)⁻¹ := by
  let f : Fin 2 → Fin 2 := fun _ => 0
  have hf (i : Fin 2) : (i.val = 0 → f i = i) ∧ (f^[2] i).val = 0 := by
    fin_cases i <;> decide
  unfold tree
  rw [sum_eq_single f]
  · rw [ite_eq_left hf,Fin.prod_univ_two]
    simp [f,sepDist]
  · intro g _ hn
    apply ite_eq_right
    intro h
    apply hn
    funext i
    fin_cases i
    · exact (h 0).1 rfl
    have u := (h 1).2
    change (g (g 1)).val = 0 at u
    have : g 1 = 0 ∨ g 1 = 1 := by omega
    rcases this with a|a
    · exact a
    rw [a,a] at u
    contradiction
  · simp

def listed (U : Correction) (z : Patch) (S : Finset Lattice) :=
  U none (S.image fun i => (z i,(∅:Bits)))

def rootDiff (U : Correction) (z : Patch) (S : Finset Lattice) :=
  U none (insert (0,∅) (S.image fun i => (z i,∅))) - listed U z S

lemma rootDiff_eq {z : Patch} (hz : z 0 = 0) (U : Correction) (S : Finset Lattice) :
    rootDiff U z S = listed U z (insert 0 S) - listed U z S := by
  simp [rootDiff,listed,hz]

def Apart (η : ℝ) (z : Patch) (S : Finset Lattice) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → η < ‖z i-z j‖

private def label (S : Finset Lattice) (i : Fin S.card) :=
  (S.equivFin.symm i).val

private lemma injective (S : Finset Lattice) : Function.Injective (label S) :=
  fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)

private lemma rename (U : Correction) (z : Patch) (S : Finset Lattice)
    (A : Finset (Fin S.card)) :
    sector none U (fun _ => ∅) (z ∘ label S) A = listed U z (A.image (label S)) := by
  rw [listed,image_image]; rfl

private lemma all_labels (S : Finset Lattice) : univ.image (label S) = S := by
  ext i
  rw [mem_image]
  exact ⟨fun ⟨j,_,h⟩ => h ▸ (S.equivFin.symm j).property,
    fun h => ⟨S.equivFin ⟨i,h⟩,mem_univ _,by simp [label]⟩⟩

variable {η δ : ℝ} {U : Correction} {z : Patch}

lemma root_bound (h : PlaneNorm η U δ) (hz : z 0 = 0)
    {S : Finset Lattice} (hs : 0 ∉ S) (sep : Apart η z (insert 0 S)) :
    |rootDiff U z S| ≤ δ := by
  let T := insert (0:Lattice) S
  let i := T.equivFin ⟨0,mem_insert_self _ _⟩
  have e : label T i = 0 := by simp [label,i]
  let o : Fin 1 → Op T.card := fun _ => (i,none)
  have a : allowed η none (z ∘ label T) o := by
    refine ⟨fun j k ne => sep _ (T.equivFin.symm j).property _ (T.equivFin.symm k).property
      ((injective T).ne ne),fun j k ne => (ne (Subsingleton.elim _ _)).elim⟩
  have b := h 1 le_rfl (by decide) _ _ (fun _ => ∅) _ a
  rw [tree_one,mul_one,List.ofFn_succ,List.ofFn_zero] at b
  simp only [o,mixed,rename,image_erase (injective T),all_labels,e] at b
  rw [rootDiff_eq hz]
  simpa only [T,erase_insert hs] using b

lemma root_change (h : PlaneNorm η U δ) (hz : z 0 = 0)
    {S : Finset Lattice} {v : Lattice} (hv : v ≠ 0) (hs : 0 ∉ S) (hm : v ∉ S)
    (sep : Apart η z (insert 0 (insert v S))) :
    |rootDiff U z (insert v S)-rootDiff U z S| ≤ δ*((1+‖z v‖)^6)⁻¹ := by
  let T := insert (0:Lattice) (insert v S)
  let i := T.equivFin ⟨0,mem_insert_self _ _⟩
  let j := T.equivFin ⟨v,mem_insert_of_mem (mem_insert_self _ _)⟩
  have ei : label T i = 0 := by simp [label,i]
  have ej : label T j = v := by simp [label,j]
  have hij : j ≠ i := fun a => hv (ej.symm.trans ((congrArg (label T) a).trans ei))
  let o : Fin 2 → Op T.card := ![(i,none),(j,none)]
  have a : allowed η none (z ∘ label T) o := by
    refine ⟨fun r k ne => sep _ (T.equivFin.symm r).property _ (T.equivFin.symm k).property
      ((injective T).ne ne),?_⟩
    intro r k
    fin_cases r <;> fin_cases k <;> simp [o,hij,hij.symm]
  have b := h 2 (by decide) (by decide) _ _ (fun _ => ∅) _ a
  rw [tree_two,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at b
  have t : T.erase 0 = insert v S := erase_insert (by simp [hv.symm,hs])
  have t' : T.erase v = insert 0 S := by rw [show T = insert 0 (insert v S) from rfl,
    erase_insert_of_ne hv.symm,erase_insert hm]
  simp only [o,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.succ_zero_eq_one,mixed,rename,
    image_erase (injective T),all_labels,Function.comp_apply,ei,ej,hz,sub_zero,t,t',erase_insert hm] at b
  rw [rootDiff_eq hz,rootDiff_eq hz]
  unfold T at b
  convert b using 2
  ring

end Orient.Vib
