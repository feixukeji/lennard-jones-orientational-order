import Orient.Evo.Low.Lists

/-! Finite insertion differences, in the two instances needed for (A.1). -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

variable {ι : Type} {U : Correction} {L η b : ℝ}

def sampleAt (p : Option Period) (x : ι → Plane) (S : Finset ι) : Cloud :=
  S.image fun i => (rep p (x i),∅)

def increment [DecidableEq ι] (p : Option Period) (U : Correction) (x : ι → Plane) (i : ι) (S : Finset ι) :=
  U p (sampleAt p x (insert i S)) - U p (sampleAt p x S)

lemma sample_eq (S : Finset ι) (x : ι → Plane) (p : Option Period)
    (T : Finset S) (I : Finset ι) (e : T.image Subtype.val = I) :
    T.image (fun i => (rep p (x i.val),(∅:Bits))) = sampleAt p x I := by
  rw [sampleAt,← e,Finset.image_image]
  rfl

lemma enumerate_set [DecidableEq ι] (S : Finset ι) :
    ∃ f : Fin S.card → ι, Function.Injective f ∧ Finset.univ.image f = S := by
  let e := S.equivFin.symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  exact ⟨fun h => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (e i).property,fun h => Finset.mem_image.mpr ⟨e.symm ⟨x,h⟩,Finset.mem_univ _,by simp⟩⟩

lemma tree_two {n : ℕ} (p : Option Period) (x : Fin n → Plane) (i j : Fin n) :
    tree p x ![(i,none),(j,none)] = ((1 + sepDist p (x j) (x i))^6)⁻¹ := by
  let z : Fin 2 → Fin 2 := fun _ => 0
  have e : ∀ f : Fin 2 → Fin 2,
      (∀ i, (i.val = 0 → f i = i) ∧ (f^[2] i).val = 0) ↔ f = z := by
    unfold z
    decide
  unfold tree
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp [Fin.prod_univ_two,z]

lemma second [DecidableEq ι] (h : opBound η L U 2 b) (p : Option Period)
    (hp : ∀ q, p = some q → L ≤ q.L) (x : ι → Plane) (A : Finset ι) (i j : ι)
    (ne : i ≠ j) (hi : i ∉ A) (hj : j ∉ A)
    (sep : ∀ k ∈ insert i (insert j A), ∀ l ∈ insert i (insert j A),
      k ≠ l → η < sepDist p (x k) (x l)) :
    |increment p U x i (insert j A) - increment p U x i A| ≤
      b * ((1+sepDist p (x j) (x i))^6)⁻¹ := by
  let S := insert i (insert j A)
  obtain ⟨f,inj,e⟩ := enumerate_set S
  have mem (k : Fin S.card) : f k ∈ S := by
    have t := Finset.mem_image_of_mem f (Finset.mem_univ k)
    rwa [e] at t
  obtain ⟨u,_,iu⟩ := Finset.mem_image.mp (show i ∈ Finset.univ.image f by rw [e]; simp [S])
  obtain ⟨v,_,iv⟩ := Finset.mem_image.mp (show j ∈ Finset.univ.image f by rw [e]; simp [S])
  have uv : u ≠ v := fun a => ne (iu.symm.trans ((congrArg f a).trans iv))
  let y := x ∘ f
  let o : Fin 2 → Op S.card := ![(u,none),(v,none)]
  have ok : allowed η p y o := by
    refine ⟨fun i j n => sep _ (mem i) _ (mem j) (inj.ne n),?_⟩
    intro i j n eq
    exfalso
    fin_cases i <;> fin_cases j <;>
      first | exact n rfl | exact uv eq | exact uv eq.symm
  have a := h p (by cases p with
    | none => rfl
    | some q => exact hp q rfl) _ y (fun _ => ∅) o ok
  have t (B : Finset (Fin S.card)) :
      sector p U (fun _ => ∅) y B = U p (sampleAt p x (B.image f)) := by
    rw [sector,sampleAt,Finset.image_image]; rfl
  unfold o at a
  rw [tree_two] at a
  have ei : S.erase i = insert j A := Finset.erase_insert (by simp [ne,hi])
  have ej : S.erase j = insert i A := by
    unfold S
    rw [Finset.insert_comm,Finset.erase_insert (by simp [ne.symm,hj])]
  change |mixed [(u,none),(v,none)] (sector p U (fun _ => ∅)) y Finset.univ| ≤ _ at a
  simp only [mixed,t,Finset.image_erase inj,e,iu,iv,ei,ej,Finset.erase_insert hj] at a
  simp only [y,Function.comp_apply,iu,iv] at a
  unfold increment
  rw [sub_sub_sub_comm]
  exact a

lemma volume_compare [DecidableEq ι] {p : Period} (hp : L ≤ p.L) (h : volBound η L U b)
    (x : ι → Plane) (A : Finset ι) (i : ι) (hi : i ∉ A)
    {R : ℝ} (fit : 8*R ≤ p.L) (rad : ∀ j ∈ insert i A, ‖x j-x i‖ ≤ R)
    (sep : ∀ k ∈ insert i A, ∀ l ∈ insert i A, k ≠ l → η < ‖x k-x l‖) :
    |increment p U x i A - increment none U x i A| ≤ b / (1+R)^4 := by
  let S := insert i A
  obtain ⟨f,inj,e⟩ := enumerate_set S
  have mem (k : Fin S.card) : f k ∈ S := by
    have t := Finset.mem_image_of_mem f (Finset.mem_univ k)
    rwa [e] at t
  have mi : i ∈ Finset.univ.image f := by rw [e]; simp [S]
  obtain ⟨u,_,iu⟩ := Finset.mem_image.mp mi
  have a := h p hp (x i) R fit _ (x ∘ f) (fun _ => ∅) (u,none)
    (fun j => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact rad _ (mem j)))
    (fun i j n => sep _ (mem i) _ (mem j) (inj.ne n))
  have t (q : Option Period) (B : Finset (Fin S.card)) :
      sector q U (fun _ => ∅) (x ∘ f) B = U q (sampleAt q x (B.image f)) := by
    rw [sector,sampleAt,Finset.image_image]; rfl
  simpa only [increment,mixed,t,Finset.image_erase inj,e,Function.comp_apply,iu,S,
    Finset.erase_insert hi,sub_self,norm_zero,sub_zero] using a

end Orient.Evo.Low
