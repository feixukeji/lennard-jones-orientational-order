import Order.FlowFaceDefs
import Orient.Rec.Period

/-! Locality of mixed operations and their weights on a labelled face. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Flow.Restrict
open Thin

variable {p : Period} {k m n : ℕ} {σ : Fin k → Bits} {x y : Args k}
  {I J B C : Finset (Fin k)} {A : Cloud} {l : List (Op k)} {V : Correction}

lemma erase_eq (e : I ∩ B = J ∩ C) (i : Fin k) : I ∩ B.erase i = J ∩ C.erase i := by
  ext j
  have h : j ∈ I ∩ B ↔ j ∈ J ∩ C := by rw [e]
  simp only [mem_inter,mem_erase] at h ⊢
  tauto

lemma depend (e : I ∩ B = J ∩ C) (a : ∀ i ∈ I ∩ B, x i = y i) (l : List (Op k)) :
    mixed l (face p σ I A V) x B = mixed l (face p σ J A V) y C := by
  induction l generalizing x y B C with
  | nil =>
    simp only [mixed,face,sites,← e]
    have h : (I ∩ B).image (fun i => (p.wrap (x i),σ i)) =
        (I ∩ B).image (fun i => (p.wrap (y i),σ i)) :=
      image_congr fun i hi => by rw [a i hi]
    rw [h]
  | cons o l ih =>
    rcases o with ⟨i,_|d⟩
    · simp only [mixed]
      exact congrArg₂ (· - ·) (ih e a) (ih (erase_eq e i) fun j hj =>
        a j (inter_subset_inter (Finset.Subset.refl _) (erase_subset _ _) hj))
    simp only [mixed]
    refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => ih e ?_)
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self,Function.update_self,a i hj]
    rw [Function.update_of_ne h,Function.update_of_ne h,a j hj]

lemma focus (p : Period) (σ : Fin k → Bits) (I : Finset (Fin k)) (A : Cloud)
    (V : Correction) (x : Args k) (B : Finset (Fin k)) (l : List (Op k)) :
    mixed l (face p σ I A V) x B = mixed l (face p σ (I ∩ B) A V) x univ :=
  depend (by simp) (fun _ _ => rfl) l

-- No differentiability assumption is needed: the missed operation
-- sees either equal faces or a constant coordinate line.
lemma missing (miss : ∃ o ∈ l, o.1 ∉ J) (p : Period) (σ : Fin k → Bits) (A : Cloud)
    (V : Correction) (x : Args k) (B : Finset (Fin k)) :
    mixed l (face p σ J A V) x B = 0 := by
  induction l generalizing x B with
  | nil => simp at miss
  | cons o l ih =>
    obtain ⟨a,ha,ne⟩ := miss
    rcases List.mem_cons.mp ha with rfl|ha
    · rcases a with ⟨i,_|d⟩
      · change i ∉ J at ne
        rw [mixed,sub_eq_zero]
        refine depend ?_ (fun _ _ => rfl) _
        ext j
        by_cases h : j = i <;> simp [h,ne]
      change i ∉ J at ne
      have e (t : ℝ) : mixed l (face p σ J A V)
          (Function.update x i (x i+t • EuclideanSpace.single d (1:ℝ))) B =
          mixed l (face p σ J A V) x B := by
        refine depend rfl (fun j hj => ?_) _
        exact Function.update_of_ne (show j ≠ i from fun h =>
          ne (h ▸ (mem_inter.mp hj).1)) _ _
      simp only [mixed,e,deriv_const]
    have h := ih ⟨a,ha,ne⟩
    rcases o with ⟨i,_|d⟩ <;> simp [mixed,h]

lemma tree_positions (p : Period) (y : Args m) (o : Fin n → Op m) :
    tree p y o = flowTree p (List.ofFn fun i => y (o i).1) := by
  let W := fun v : Σ n, Fin n → Plane => tree p v.2 (fun i : Fin v.1 => (i,none))
  let t : Σ n, Fin n → Plane := ⟨n,fun i => y (o i).1⟩
  exact congrArg W (List.equivSigmaTuple.apply_symm_apply t).symm

def admissible (o : Fin n → Op m) :=
  ∀ i j, i ≠ j → (o i).1 = (o j).1 → (o i).2 ≠ none

lemma prepend {o : Fin n → Op m} (h : admissible o)
    {a : Fin m} (ha : ∀ i, (o i).1 ≠ a) : admissible (Fin.cons (a,none) o) := by
  intro i j ne e
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => exact (ha j e.symm).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (ha i e).elim
    | succ j => exact h i j (fun eq => ne (congrArg Fin.succ eq)) e

lemma legal_cons (hl : legal l) {i : Fin k} (miss : ∀ o ∈ l, o.1 ≠ i) :
    legal ((i,none)::l) := by
  have h := prepend (o := l.get) hl (a := i) (fun j => miss _ (l.get_mem j))
  have e : ((i,none)::l).get = Fin.cons (i,none) l.get := by
    funext j
    cases j using Fin.cases <;> rfl
  unfold legal
  rw [e]
  exact h

lemma old_sep {η : ℝ} (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j)) :
    separated p η (sites p σ x I ∪ ∅) := by
  rw [union_empty]
  intro a ha b hb ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact (hx i j (by rintro rfl; contradiction)).trans_eq (p.sep_wrap _ _).symm

end Orient.Evo.Flow.Restrict
