import Orient.Thin.Prune

/-! Repeated operations at one retained label need only one edge to
the integrated tree. Remaining copies are connected at distance zero. -/
noncomputable section
open MeasureTheory Finset Function LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {r k : ℕ} {p : Period} {o : Fin r → Op k} {x : Args k}
  {T : Finset (Fin r)} {w : ℝ≥0∞}

def touched (l : List (Op k)) := (l.map Prod.fst).toFinset

lemma touched_ofFn (o : Fin r → Op k) :
    touched (List.ofFn o) = univ.image fun i => (o i).1 := by
  ext
  simp [touched,List.map_ofFn,List.mem_ofFn,Function.comp_def]

def Covers (o : Fin r → Op k) (T : Finset (Fin r)) :=
  ∀ i, ∃ j ∈ T, (o j).1 = (o i).1

lemma representatives (o : Fin r → Op k) : ∃ T, Covers o T ∧
    Set.InjOn (fun i => (o i).1) T := by
  let f := fun i => (o i).1
  let S := univ.image f
  have he (i : S) : ∃ j, f j = i.val := by
    obtain ⟨j,_,h⟩ := mem_image.mp i.property
    exact ⟨j,h⟩
  choose g hg using he
  refine ⟨univ.image g,fun i => ?_,?_⟩
  · let j : S := ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
    exact ⟨g j,mem_image_of_mem _ (mem_univ _),hg j⟩
  intro i hi j hj h
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  exact congrArg g (Subtype.ext ((hg u).symm.trans (h.trans (hg v))))

lemma bond_self (p : Period) (x : Plane) : bond p x x = 1 := by
  have hd := d_le p x x 0
  simp only [sub_self,p.shift_zero,add_zero,norm_zero] at hd
  simp [bond,K6,le_antisymm hd (d_nonneg _ _ _)]

lemma Covers.complete (hc : Covers o T) (h : Span p (fun i => x (o i).1) T w) :
    Span p (fun i => x (o i).1) univ w := by
  suffices h' : ∀ S : Finset (Fin r), Span p (fun i => x (o i).1) (S ∪ T) w by
    simpa only [union_eq_left.mpr (subset_univ T)] using h' univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    rw [insert_union]
    by_cases he : i ∈ S ∪ T
    · rwa [insert_eq_of_mem he]
    obtain ⟨j,hj,hij⟩ := hc i
    have h' := ih.add he (mem_union_right _ hj)
    rwa [hij,bond_self,one_mul] at h'

lemma Covers.image (h : Covers o T) : T.image (fun i => (o i).1) = touched (List.ofFn o) := by
  rw [touched_ofFn]
  refine Subset.antisymm (image_subset_image (subset_univ T)) ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr (h j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι} {f : ι → ι}

lemma pruned_repeats (hp : 4 < p.L) (hr : 0 < r) (x : Args k)
    (hc : Covers o T) (hf : Exit f (univ.erase a)) (g : Fin r → ι) :
    (∫⁻ y, branches p f (univ.erase a) (fun i => x (o i).1) g T y ∂productLaw p ι) ≤
      pruneCost r ^ Fintype.card ι * ENNReal.ofReal (tree (some p) x o) := by
  have h (j : ι) : j ∈ insert a (univ.erase a) := by simp
  obtain ⟨j,hj,_⟩ := hc ⟨0,hr⟩
  have h1 := prune hp hf (notMem_erase _ _) (fun j _ => h _)
    (g := g) (T := T) (fun _ _ => h _) (⟨j,hj⟩)
    (z := fun i => x (o i).1) (b := 1)
    (fun w hw => by rw [one_mul]; exact (hc.complete hw).tree_le hr) (0 : ι → Plane)
  rw [one_mul,insert_erase (mem_univ _),lmarginal_univ,card_erase_add_one (mem_univ _),
    card_univ,Fintype.card_fin] at h1
  exact h1

def reach (p : Period) (y : ι → Plane) (a : Plane) :=
  min 1 (∑ i, K6 p (y i) a)

omit [DecidableEq ι] in
lemma reach_pos [Nonempty ι] (p : Period) (y : ι → Plane) (a : Plane) : 0 < reach p y a :=
  lt_min one_pos (sum_pos (fun _ _ => K6_pos _ _ _) univ_nonempty)

omit [DecidableEq ι] in
lemma reach_le (p : Period) (y : ι → Plane) (a : Plane) : reach p y a ≤ 1 := min_le_left _ _

omit [DecidableEq ι] in
lemma reach_ge (p : Period) (y : ι → Plane) (a : Plane) (i : ι) :
    K6 p (y i) a ≤ reach p y a :=
  le_min (K6_le_one _ _ _) (single_le_sum (fun _ _ => (K6_pos _ _ _).le) (mem_univ i))

def marked (p : Period) (x : Args k) (l : List (Op k)) (a : ι) (y : ι → Plane) :=
  forestSum (kernel6 p y) {a} (univ.erase a) * ∏ i ∈ touched l, reach p y (x i)

lemma marked_nonneg (p : Period) (x : Args k) (l : List (Op k)) (a : ι) (y : ι → Plane) :
    0 ≤ marked p x l a y := by
  let _ : Nonempty ι := ⟨a⟩
  exact mul_nonneg (forest_nonneg (fun _ _ => (K6_pos _ _ _).le) _ _)
    (prod_nonneg fun _ _ => (reach_pos _ _ _).le)

set_option maxHeartbeats 600000 in
lemma reach_expand (hc : Covers o T) (hi : Set.InjOn (fun i => (o i).1) T)
    (p : Period) (x : Args k) (a : ι) (y : ι → Plane) :
    ENNReal.ofReal (marked p x (List.ofFn o) a y) ≤
      ∑ f ∈ forests {a} (univ.erase a), ∑ g : Fin r → ι,
        branches p f (univ.erase a) (fun i => x (o i).1) g T y := by
  let _ : Nonempty ι := ⟨a⟩
  let L := fun i : Fin r => if i ∈ T then reach p y (x (o i).1) else 1
  let M := fun (i : Fin r) j => if i ∈ T then K6 p (y j) (x (o i).1) else 1
  have hL (i) : 0 ≤ L i := by
    unfold L; split
    · exact (reach_pos _ _ _).le
    · exact zero_le_one
  have hM (i j) : 0 ≤ M i j := by
    unfold M; split
    · exact (K6_pos _ _ _).le
    · exact zero_le_one
  have h1 : (∏ i ∈ touched (List.ofFn o), reach p y (x i)) ≤ ∑ g : Fin r → ι, ∏ i, M i (g i) := by
    rw [← hc.image,prod_image hi,← Fintype.prod_sum M]
    have he : (∏ i, L i) = ∏ i ∈ T, reach p y (x (o i).1) := by
      simp only [L,← prod_filter,filter_mem_eq_inter,univ_inter]
    rw [← he]
    refine prod_le_prod₀ (fun i _ => hL i) fun i _ => ?_
    by_cases h : i ∈ T
    · simp only [L,M,ite_eq_left h]; exact min_le_right _ _
    exact (show L i = M i a by simp [L,M,h]).trans_le
      (single_le_sum (f := M i) (fun j _ => hM i j) (mem_univ a))
  have hF : ∀ i j, 0 ≤ kernel6 p y i j := fun _ _ => (K6_pos _ _ _).le
  rw [marked,ENNReal.ofReal_mul (forest_nonneg hF _ _)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _).trans ?_
  rw [forestSum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_nonneg fun _ _ => hF _ _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_nonneg fun _ _ => hM _ _),sum_mul_sum]
  refine le_of_eq (sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_)
  have he : (∏ i, M i (g i)) = ∏ i ∈ T, K6 p (y (g i)) (x (o i).1) := by
    simp only [M,← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [he,ENNReal.ofReal_prod_of_nonneg (fun _ _ => hF _ _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (K6_pos _ _ _).le)]
  rfl

end Orient.Thin.Cluster
