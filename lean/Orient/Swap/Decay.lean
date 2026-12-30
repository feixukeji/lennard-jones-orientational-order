import Orient.Swap.Channel
import LJLocal.PackingExact

/-! §6.1 and §6.3. Mixed insertion costs and deletion of a distant
exterior. The constants are independent of the cardinality of the exterior. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap

variable {p : Option Period} {η b L R : ℝ} {U : Correction}
  {X C A F : Cloud} {x y : Plane × Bits}

lemma decay_sum (hη : 0 < η) (hr : η ≤ R) (hs : separated p η F)
    (z : Plane) (far : ∀ u ∈ F, R ≤ sepDist p u.1 z) :
    ∑ u ∈ F, ((1 + sepDist p u.1 z)^6)⁻¹ ≤ 2 / (η^2 * (R-η/2)^4) := by
  have approx : ∃ Y : Plane × Bits → Plane, Local.Sep η Y F ∧
      ∀ u ∈ F, R ≤ ‖Y u - z‖ ∧ ‖Y u - z‖ ≤ 1 + sepDist p u.1 z := by
    cases p with
    | none => exact ⟨Prod.fst,fun i h k g e => (hs i h k g e).le,
        fun i hi => ⟨far i hi,le_add_of_nonneg_left zero_le_one⟩⟩
    | some p =>
      have ex (u : Plane × Bits) : ∃ v : Lattice,
          ‖u.1-z+p.shift v‖ < 1 + sepDist p u.1 z :=
        exists_lt_of_ciInf_lt (lt_add_of_pos_left _ zero_lt_one)
      choose v hv using ex
      refine ⟨fun u => u.1 + p.shift (v u),fun i h k g e =>
        (lift_sep hs h g e _ _).le,fun u hu => ?_⟩
      rw [add_sub_right_comm]
      exact ⟨(far u hu).trans (sep_le ..),(hv u).le⟩
  obtain ⟨Y,hY,hh⟩ := approx
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (sum_inv_six_le hη hr F Y hY z fun i hi => (hh i hi).1)
  have h := (hη.trans_le hr).trans_le (hh i hi).1
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h.le (hh i hi).2 _)

lemma pair_tree {k : ℕ} (p : Option Period) (z : Fin k → Plane) (i l : Fin k) :
    tree p z ![(i,none),(l,none)] ≤ 4 * ((1+sepDist p (z l) (z i))^6)⁻¹ := by
  let d := ((1+sepDist p (z l) (z i))^6)⁻¹
  have h : 0 ≤ d := by unfold d; positivity
  unfold tree
  refine (Finset.sum_le_sum (g := fun _ => d) fun f _ => ?_).trans_eq ?_
  · split
    next hf =>
      have e : f 1 = 0 := by
        have v := (hf 1).2
        rw [Function.iterate_succ_apply,Function.iterate_one] at v
        by_contra g
        have t : f 1 = 1 := (show ∀ u : Fin 2, u ≠ 0 → u = 1 by decide) _ g
        simp [t] at v
      simp [Fin.prod_univ_two,e,d]
    exact h
  simp [d]

def Central (p : Option Period) (X : Cloud) := ∀ x ∈ X, rep p x.1 = x.1

lemma mixed_pair (sm : small η L b U) (hb : 0 ≤ b) (hp : ∀ q, p = some q → L ≤ q.L)
    (hs : separated p η X) (hc : Central p X) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    |(U p X - U p (X.erase y)) -
      (U p (X.erase x) - U p ((X.erase x).erase y))| ≤
        4*b*((1 + sepDist p y.1 x.1)^6)⁻¹ := by
  let e := X.equivFin.symm
  let f := fun i => (e i).val
  let z := fun i => (f i).1
  let σ := fun i => (f i).2
  let i := e.symm ⟨x,hx⟩
  let l := e.symm ⟨y,hy⟩
  have ei : f i = x := by simp [f,i]
  have el : f l = y := by simp [f,l]
  have diff : i ≠ l := fun g => ne (ei.symm.trans ((congrArg f g).trans el))
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have eq : Finset.univ.image f = X := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).property,
      fun h => ⟨e.symm ⟨w,h⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have eval (B) : sector p U σ z B = U p (B.image f) := by
    unfold sector
    congr 1
    exact Finset.image_congr fun k _ => Prod.ext (hc _ (e k).property) rfl
  have allow : allowed η p z ![(i,none),(l,none)] := by
    refine ⟨fun s t h => hs _ (e s).property _ (e t).property (inj.ne h),?_⟩
    intro u v
    fin_cases u <;> fin_cases v <;> simp [diff,diff.symm]
  have op := sm.2.2 2 (by decide) (by decide) p (by
    cases p with
    | none => rfl
    | some q => exact hp _ rfl) _ z σ _ allow
  have h := op.trans (mul_le_mul_of_nonneg_left (pair_tree p z i l) hb)
  simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one,Matrix.cons_val_zero,
    Matrix.cons_val_one,mixed,eval,Finset.image_erase inj,eq,ei,el] at h
  have zi : z i = x.1 := congrArg Prod.fst ei
  have zl : z l = y.1 := congrArg Prod.fst el
  rw [zi,zl] at h
  exact h.trans_eq (by ring)

def ValidCloud (p : Option Period) (η : ℝ) (X : Cloud) := separated p η X ∧ Central p X

lemma ValidCloud.mono (v : ValidCloud p η X) (sub : C ⊆ X) : ValidCloud p η C :=
  ⟨fun _ hx _ hy => v.1 _ (sub hx) _ (sub hy),fun _ hx => v.2 _ (sub hx)⟩

lemma mixed_insert (sm : small η L b U) (hb : 0 ≤ b)
    (hp : ∀ q, p = some q → L ≤ q.L) (v : ValidCloud p η (insert x (insert y C)))
    (hx : x ∉ insert y C) (hy : y ∉ C) :
    |(U p (insert x (insert y C)) - U p (insert y C)) -
      (U p (insert x C) - U p C)| ≤ 4*b*((1 + sepDist p y.1 x.1)^6)⁻¹ := by
  have ne : x ≠ y := fun h => hx (h.symm ▸ Finset.mem_insert_self _ _)
  have h := mixed_pair sm hb hp v.1 v.2 (Finset.mem_insert_self x _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self y C)) ne
  rw [Finset.erase_insert hx,Finset.erase_insert_of_ne ne,Finset.erase_insert hy] at h
  exact (le_of_eq (congrArg abs (by ring))).trans h

lemma omit_one (sm : small η L b U) (hb : 0 ≤ b) (hp : ∀ q, p = some q → L ≤ q.L)
    (v : ValidCloud p η (insert x (C ∪ F))) (hx : x ∉ C ∪ F)
    (hd : Disjoint C F) :
    |(U p (insert x (C ∪ F)) - U p (C ∪ F)) - (U p (insert x C) - U p C)| ≤
      4*b * ∑ y ∈ F, ((1 + sepDist p y.1 x.1)^6)⁻¹ := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert y F hy ih =>
    rw [Finset.union_insert] at v hx ⊢
    have d : Disjoint C F := hd.mono_right (Finset.subset_insert _ _)
    have ne : y ∉ C := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have sub := Finset.subset_insert y (C ∪ F)
    have prev := ih (v.mono (Finset.insert_subset_insert x sub)) (fun h => hx (sub h)) d
    have link := mixed_insert sm hb hp v hx (by simp [ne,hy])
    rw [Finset.sum_insert hy,mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add link prev)

lemma omit_far (sm : small η L b U) (hb : 0 ≤ b) (hp : ∀ q, p = some q → L ≤ q.L)
    (hη : 0 < η) (hr : η ≤ R) (v : ValidCloud p η (A ∪ (C ∪ F)))
    (hd : Disjoint C F) (ha : Disjoint A (C ∪ F))
    (far : ∀ x ∈ A, ∀ y ∈ F, R ≤ sepDist p y.1 x.1) :
    |(U p (A ∪ (C ∪ F)) - U p (C ∪ F)) - (U p (A ∪ C) - U p C)| ≤
      A.card * (4*b * (2 / (η^2 * (R-η/2)^4))) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have sub := Finset.subset_insert x A
    have d := ha.mono_left sub
    have notmem := Finset.disjoint_left.mp ha (Finset.mem_insert_self x A)
    have prev := ih (v.mono (Finset.union_subset_union sub (Finset.Subset.refl _))) d
      fun _ h => far _ (sub h)
    have df : Disjoint (A ∪ C) F :=
      Finset.disjoint_union_left.mpr ⟨d.mono_right Finset.subset_union_right,hd⟩
    have sep := (v.mono (show F ⊆ _ from Finset.subset_union_right.trans
      Finset.subset_union_right)).1
    have tail := decay_sum hη hr sep x.1 (far x (Finset.mem_insert_self _ _))
    rw [Finset.insert_union,← Finset.union_assoc] at v
    have nx : x ∉ A ∪ C ∪ F := by rw [Finset.union_assoc]; simp [notmem,hx]
    have one := (omit_one sm hb hp v nx df).trans (mul_le_mul_of_nonneg_left tail (by positivity))
    rw [Finset.union_assoc] at one
    rw [Finset.insert_union,Finset.insert_union,Finset.card_insert_of_notMem hx,Nat.cast_succ,
      add_mul,one_mul]
    refine (le_of_eq ?_).trans ((abs_add_le _ _).trans (add_le_add prev one))
    congr 1
    ring

end Orient.Swap
