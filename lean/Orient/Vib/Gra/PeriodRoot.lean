import Orient.Vib.Gra.Lift

/-! Periodic insertion differences. Each root may choose a different
lift of the entire list. Only the short sublist enters the volume bound. -/
noncomputable section
open LJ Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib

lemma wrap_add (p : Period) (x : Plane) (v : Lattice) :
    p.wrap (x+p.shift v) = p.wrap x := by
  let F (x z : Plane) := z ∈ p.domain ∧ ∃ w, x = z+p.shift w
  have hx : ∃ z, F x z := ⟨_,wrap_spec p x⟩
  have hy : ∃ z, F (x+p.shift v) z := ⟨_,wrap_spec p _⟩
  have e : F (x+p.shift v) = F x := by
    funext z
    apply propext
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨w-v,?_⟩
      rw [show p.shift (w-v) = p.shift w-p.shift v by
        simp only [Period.shift,← triPoint_sub,map_sub]]
      linear_combination (norm := abel) hw
    · rintro ⟨w,rfl⟩
      exact ⟨w+v,by simp only [Period.shift,triPoint_add,map_add,add_assoc]⟩
  have same (A B : Plane → Prop) (a : ∃ z, A z) (b : ∃ z, B z) (h : A = B) :
      a.choose = b.choose := by subst B; rfl
  rw [Period.wrap,Period.wrap,dite_eq_left hy,dite_eq_left hx]
  exact same _ _ hy hx e

lemma sep_le (p : Period) (x y : Plane) (v : Lattice) :
    sepDist p x y ≤ ‖x-y+p.shift v‖ := by
  rw [sepDist]
  exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ v

lemma sep_nn (p : Period) (x y : Plane) : 0 ≤ sepDist p x y := by
  rw [sepDist]
  exact le_ciInf fun _ => norm_nonneg _

lemma sep_le_wrap (p : Period) (x y : Plane) :
    sepDist p (p.wrap x) (p.wrap y) ≤ ‖x-y‖ := by
  obtain ⟨v,hv⟩ := (wrap_spec p x).2
  obtain ⟨w,hw⟩ := (wrap_spec p y).2
  refine (sep_le _ _ _ (v-w)).trans_eq ?_
  rw [show p.shift (v-w) = p.shift v-p.shift w by simp only [Period.shift,← triPoint_sub,map_sub],
    sub_add_sub_comm,← hv,← hw]

lemma sep_wrap (p : Period) (x y : Plane) :
    sepDist p (p.wrap x) (p.wrap y) ≤ sepDist p x y := by
  change _ ≤ ⨅ v, ‖x-y+p.shift v‖
  apply le_ciInf
  intro v
  have e := sep_le_wrap p (x+p.shift v) y
  rw [wrap_add,add_sub_right_comm] at e
  exact e

lemma close_copy (p : Period) (x y : Plane) {t : ℝ} (ht : 0 < t) :
    ∃ z, p.wrap z = p.wrap y ∧
      (sepDist p y x < t → ‖z-x‖ ≤ t) ∧ (y = x → z = x) := by
  by_cases h : y = x
  · subst y
    exact ⟨x,rfl,fun _ => by simpa using ht.le,fun _ => rfl⟩
  by_cases d : sepDist p y x < t
  · rw [sepDist] at d
    obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt d
    exact ⟨y+p.shift v,wrap_add _ _ _,fun _ => by rw [add_sub_right_comm]; exact hv.le,
      fun f => (h f).elim⟩
  exact ⟨y,rfl,fun a => (d a).elim,fun e => e⟩

namespace Root
variable {ι : Type} {p : Period} {η L δ t : ℝ} {U : Correction}

def eval (p : Option Period) (U : Correction) (x : ι → Plane) (S : Finset ι) :=
  U p (S.image fun i => (rep p (x i),∅))

def labels (S : Finset ι) (i : Fin S.card) := (S.equivFin.symm i).val

lemma inj (S : Finset ι) : Function.Injective (labels S) :=
  fun _ _ eq => S.equivFin.symm.injective (Subtype.ext eq)

lemma onto (S : Finset ι) : univ.image (labels S) = S := by
  ext x
  rw [mem_image]
  exact ⟨fun ⟨i,_,hi⟩ => hi ▸ (S.equivFin.symm i).property,
    fun h => ⟨S.equivFin ⟨x,h⟩,mem_univ _,by simp [labels]⟩⟩

lemma rename (p : Option Period) (U : Correction) (x : ι → Plane) (S : Finset ι)
    (A : Finset (Fin S.card)) :
    sector p U (fun _ => ∅) (x ∘ labels S) A = eval p U x (A.image (labels S)) := by
  rw [eval,image_image]; rfl

variable {x : ι → Plane} {i j : ι} {S : Finset ι}

lemma periodic_tree {k : ℕ} (p : Period) (x : Fin k → Plane) (o : Fin 2 → Op k) :
    tree p x o = ((1 + sepDist p (x (o 1).1) (x (o 0).1))^6)⁻¹ := by
  let f : Fin 2 → Fin 2 := fun _ => 0
  have h : ∀ i, (i.val = 0 → f i = i) ∧ (f^[2] i).val = 0 := by
    intro i; fin_cases i <;> simp [f]
  rw [tree,sum_eq_single f]
  · rw [ite_eq_left h,Fin.prod_univ_two]; simp [f]
  · intro g _ ne
    refine ite_eq_right fun h => ne ?_
    funext i
    fin_cases i
    · exact (h 0).1 rfl
    have u := (h 1).2
    change (g (g 1)).val = 0 at u
    rcases (show g 1 = 0 ∨ g 1 = 1 by omega) with e|e
    · exact e
    rw [e,e] at u
    contradiction
  · simp

lemma volume_difference (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hi : i ∉ S) (nearby : ∀ j ∈ insert i S, ‖x j-x i‖ ≤ t)
    (sep : ∀ j ∈ insert i S, ∀ k ∈ insert i S, j ≠ k → η < ‖x j-x k‖) :
    |delta (eval p U x) i S - delta (eval none U x) i S| ≤ δ/(1+t)^4 := by
  let T := insert i S
  let a := T.equivFin ⟨i,mem_insert_self _ _⟩
  have e : labels T a = i := by simp [labels,a]
  have z := h.2.1 p hp (x i) t r T.card (x ∘ labels T) (fun _ => ∅) (a,none)
    (fun k => mem_closedBall_iff_norm.mpr (nearby _ (T.equivFin.symm k).property))
    (fun j k ne => sep _ (T.equivFin.symm j).property _ (T.equivFin.symm k).property
      ((inj T).ne ne))
  simp only [mixed,rename,image_erase (inj T),onto,e,Function.comp_apply,sub_self,norm_zero,
    sub_zero] at z
  unfold T at z
  rw [erase_insert hi] at z
  exact z

lemma mixed_difference (h : small η L δ U) (hp : L ≤ p.L) (hij : j ≠ i)
    (hi : i ∉ S) (hj : j ∉ S)
    (sep : ∀ u ∈ insert i (insert j S), ∀ v ∈ insert i (insert j S),
      u ≠ v → η < sepDist p (x u) (x v)) :
    |delta (delta (eval p U x) i) j S| ≤ δ*((1+sepDist p (x j) (x i))^6)⁻¹ := by
  let T := insert i (insert j S)
  let a := T.equivFin ⟨i,mem_insert_self _ _⟩
  let b := T.equivFin ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
  have ea : labels T a = i := by simp [labels,a]
  have eb : labels T b = j := by simp [labels,b]
  have ne : b ≠ a := fun e => hij (eb.symm.trans ((congrArg (labels T) e).trans ea))
  let o : Fin 2 → Op T.card := ![(a,none),(b,none)]
  have w : allowed η p (x ∘ labels T) o := by
    refine ⟨fun j k hjk => sep _ (T.equivFin.symm j).property _
      (T.equivFin.symm k).property ((inj T).ne hjk),?_⟩
    intro u v
    fin_cases u <;> fin_cases v <;> simp [o,ne,ne.symm]
  have z := h.2.2 2 (by decide) (by decide) p hp _ _ (fun _ => ∅) o w
  rw [periodic_tree,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at z
  have e1 : T.erase i = insert j S := erase_insert (by simp [hij.symm,hi])
  have e2 : T.erase j = insert i S := by
    unfold T; rw [erase_insert_of_ne hij.symm,erase_insert hj]
  simp only [o,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.succ_zero_eq_one,mixed,rename,
    image_erase (inj T),onto,Function.comp_apply,ea,eb,e1,e2,erase_insert hj] at z
  unfold T at z
  unfold delta
  convert z using 2
  ring

end Root
end Orient.Vib
