import Orient.Vib.Complete

/-! The complete energy, with all its walls, is invariant under translations
in displacement space. -/
noncomputable section
open LJ Orient.Concrete
namespace Orient.Vib

def shift {ι : Type} (X : ι → Plane) (d : Plane) := fun v => X v + d

lemma cell_shift (X : Patch) (d : Plane) (v : Lattice) :
    cell (shift X d) v = cell X v := by simp only [cell,shift,add_sub_add_right_eq_sub]

lemma grad_shift (X : Patch) (d : Plane) (s : ℕ) (v : Lattice) :
    grad (shift X d) s v = grad X s v := by simp only [grad,cell_shift]

lemma test_shift (s : ℕ) {f : Patch → Plane × Plane} (hf : f ∈ tests s)
    (X : Patch) (d : Plane) : f (shift X d) = f X := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨k,_,b,_,g⟩ := hf
  rcases g with ⟨v,_,rfl⟩|g
  · dsimp only
    rw [show shift X d ∘ turn k b = shift (X ∘ turn k b) d from rfl,grad_shift,grad_shift]
  · split at g
    · obtain rfl := List.mem_singleton.mp g
      simp only [Function.comp_apply,shift,add_sub_add_right_eq_sub]
    · contradiction

lemma scaled_shift (a : Params) (X : Patch) (d : Plane) (v : Lattice) (k : ℕ) :
    scaled a (shift X d) v k = scaled a X v k := by
  unfold scaled lengths
  congr 1
  apply List.map_congr_left
  intro f hf
  exact congrArg frob (test_shift _ hf (fun i => X (v+i)) d)

lemma periodic_shift {M : ℕ} (u : Field M) (d : Plane) (i : Fin M × Fin M) :
    periodic (shift u d) i = shift (periodic u i) d := by
  have h : 0 < M := Nat.zero_le _ |>.trans_lt i.1.isLt
  funext v
  simp only [periodic,h,↓reduceDIte,shift]

lemma smooth_shift (a : Params) (U : Correction) (l : ℝ) {M : ℕ} (u : Field M) (d : Plane) :
    smoothEnergy a U l (shift u d) = smoothEnergy a U l u := by
  unfold smoothEnergy
  simp only [periodic_shift]
  simp only [shift,add_sub_add_right_eq_sub]

theorem energy_shift (a : Params) (U : Correction) (k : ℕ) (l : ℝ)
    {M : ℕ} (u : Field M) (d : Plane) :
    convexEnergy a U k l M (shift u d) = convexEnergy a U k l M u := by
  simp only [convexEnergy,smooth_shift,periodic_shift,scaled_shift]

end Orient.Vib
