import Orient.Vib.Gra.Actual

/-! Full-translate cancellation on the complete lattice. The cells may
carry an affine background and all twelve choices in `Concrete.tests`
are covered, including the consecutive-face contrast at the unit scale. -/
noncomputable section
open LJ Finset Orient.Concrete
namespace Orient.Vib

def AffinePatch (X : Patch) := ∀ i j, X (i+j) = X i + (X j-X 0)

namespace AffinePatch
variable {X : Patch} (h : AffinePatch X)
include h

lemma turn_patch (k : Fin 6) (b : Bool) : AffinePatch (X ∘ turn k b) := by
  intro i j
  simp only [Function.comp_apply,turn,Prod.fst_add,Prod.snd_add,Prod.fst_zero,
    Prod.snd_zero,zero_smul,add_zero,add_smul]
  rw [add_add_add_comm,h]

lemma cell_eq (i : Lattice) : cell X i = cell X 0 := by
  have a := h (i+(1,0)) (0,1)
  have b := h (i+(0,1)) (1,0)
  rw [add_assoc,show ((1,0):Lattice)+(0,1) = (1,1) by decide] at a
  rw [add_assoc,show ((0,1):Lattice)+(1,0) = (1,1) by decide] at b
  have eq1 : X (i+(1,0))-X i+(X (i+(1,1))-X (i+(0,1))) =
      X (1,0)-X 0+(X (1,1)-X (0,1)) := by
    rw [b,h i (1,0),show X (1,1) = _ from h (0,1) (1,0)]
    abel
  have eq2 : X (i+(0,1))-X i+(X (i+(1,1))-X (i+(1,0))) =
      X (0,1)-X 0+(X (1,1)-X (1,0)) := by
    rw [a,h i (0,1),show X (1,1) = _ from h (1,0) (0,1)]
    abel
  simp only [cell,eq1,eq2,zero_add]

lemma grad_eq {s : ℕ} (hs : 0 < s) (i : Lattice) : grad X s i = cell X 0 := by
  have w : 0 < (s:ℝ)^2 := by positivity
  simp only [grad,h.cell_eq,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,← pow_two,inv_mul_cancel₀ w.ne',one_smul]

theorem vanish {s : ℕ} {w : Patch → Plane × Plane} (hw : w ∈ tests s) : w X = 0 := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hw
  obtain ⟨k,_,b,_,g⟩ := hw
  have e := h.turn_patch k b
  rcases g with ⟨v,_,rfl⟩|g
  · dsimp only
    rcases Nat.eq_zero_or_pos s with rfl|hs
    · simp [grad]
    rw [e.grad_eq hs,e.grad_eq (by positivity),sub_self]
  split at g
  · obtain rfl := List.mem_singleton.mp g
    let Y := X ∘ turn k b
    have d : Y (0,1) = Y (1,0) + (Y (-1,1)-Y 0) := by
      simpa only [show ((1,0):Lattice)+(-1,1) = (0,1) by decide] using e (1,0) (-1,1)
    have c : Y (0,1)-Y 0-(Y (-1,1)-Y 0) = Y (1,0)-Y 0 := by rw [d]; abel
    dsimp only
    rw [c,sub_self]
  contradiction

end AffinePatch

theorem test_bulk {ι : Type} [Fintype ι] (Y : ι → Patch) (h : AffinePatch (∑ i, Y i))
    {s : ℕ} {w : Patch → Plane × Plane} (hw : w ∈ tests s)
    (F : Plane × Plane →ₗ[ℝ] ℝ) :
    ∑ i, F (w (Y i)) = 0 := by
  change ∑ i, F (testMap hw (Y i)) = _
  rw [← map_sum,← map_sum,show testMap hw (∑ i, Y i) = 0 from h.vanish hw,map_zero]

lemma complete_translates {M : ℕ} (X : Field M) (z : Lattice) :
    ∑ i, periodic X i z = ∑ i, X i := by
  rcases Nat.eq_zero_or_pos M with rfl|h
  · simp
  have e (i) : periodic X i z = X ((torus h X).tr z i) := by
    rw [periodic,dite_eq_left h]; rfl
  exact (sum_congr rfl (fun i _ => e i)).trans (Equiv.sum_comp _ X)

lemma complete_affine {M : ℕ} (X : Field M) (l : ℝ) :
    AffinePatch (∑ i, (triPoint l + periodic X i : Patch)) := by
  intro i j
  simp only [Finset.sum_apply,Pi.add_apply]
  simp only [sum_add_distrib,complete_translates,
    triPoint_add,triPoint_zero,zero_add,sum_const]
  abel

theorem wall_bulk {M : ℕ} (X : Field M) (l : ℝ)
    {s : ℕ} {w : Patch → Plane × Plane} (hw : w ∈ tests s)
    (F : Vec 4 →L[ℝ] ℝ) :
    ∑ i, F (fourCoords (w (triPoint l + periodic X i))) = 0 :=
  test_bulk _ (complete_affine X l) hw (F.toLinearMap.comp fourCoords)

lemma complete_offsets {M : ℕ} (X : Field M) (z : Lattice) :
    ∑ i, relative i X z = 0 := by
  simp only [relative,sum_sub_distrib,complete_translates,sub_self]

end Orient.Vib
