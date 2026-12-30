import Orient.Thin.Leaf

/-! Change of labels and the factorization over a component and its
complement. The component containing the distinguished vertex has one
more variable than its subset of ordinary vertices. -/
noncomputable section
open MeasureTheory Finset Filter LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {e : ι → κ}

lemma inv_image (he : Function.Injective e) (f : Finset κ → ℝ) (S : Finset ι) :
    invSeq (fun C => f (C.image e)) S = invSeq f (S.image e) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [invSeq_eq,invSeq_eq f,powerset_image,← Finset.image_erase (image_injective he),
      sum_image (image_injective he).injOn]
    refine congrArg₂ (· - ·) (by simp [unitSeq]) (sum_congr rfl fun C hc => ?_)
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    rw [ih C (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hc,hne⟩),image_sdiff _ _ he]

lemma rooted_image (he : Function.Injective e) (f : Finset κ → ℝ) (a : ι) (S : Finset ι) :
    rooted (fun C => f (C.image e)) a S = rooted f (e a) (S.image e) := by
  simp only [rooted,quotient,conv,powerset_image,sum_image (image_injective he).injOn,
    inv_image he,image_insert,image_sdiff _ _ he]

def evalSet (W : Sites → ℝ) (y : ι → Plane) (C : Finset ι) := W (C.image y)

def fullRoot [Fintype ι] (W : Sites → ℝ) (y : ι → Plane) (a : ι) :=
  rooted (evalSet W y) a (univ.erase a)

def fullWeight [Fintype ι] (W : Sites → ℝ) (y : ι → Plane) := evalSet W y univ

def massInt (p : Period) (W : Sites → ℝ) (n : ℕ) :=
  ∫ y, fullWeight W y ∂productLaw p (Fin n)

def rootInt (p : Period) (W : Sites → ℝ) (n : ℕ) :=
  ∫ y, fullRoot W y 0 ∂productLaw p (Fin (n+1))

omit [DecidableEq ι] in
lemma compose_eval (W : Sites → ℝ) (y : κ → Plane) (e : ι → κ) :
    evalSet W (y ∘ e) = fun C => evalSet W y (C.image e) := by
  funext C
  rw [evalSet,evalSet,Finset.image_image]

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
lemma fullRoot_comp (W : Sites → ℝ) (y : κ → Plane) (he : Function.Injective e) (a : ι) :
    fullRoot W (y ∘ e) a =
      rooted (evalSet W y) (e a) ((univ.image e).erase (e a)) := by
  rw [fullRoot,compose_eval,rooted_image he,Finset.image_erase he]

omit [DecidableEq ι] [DecidableEq κ] in
lemma relabel_integral (p : Period) (e : ι ≃ κ) (F : (κ → Plane) → ℝ) :
    (∫ y, F y ∂productLaw p κ) =
      ∫ z, F (MeasurableEquiv.piCongrLeft (fun _ => Plane) e z) ∂productLaw p ι :=
  ((measurePreserving_piCongrLeft (fun _ => row p) e).integral_comp' F).symm

lemma integral_fullRoot (p : Period) (W : Sites → ℝ) (a : ι) {n : ℕ}
    (h : Fintype.card ι = n+1) :
    (∫ y, fullRoot W y a ∂productLaw p ι) = rootInt p W n := by
  let f := (Fintype.equivFinOfCardEq h).symm
  let e := f.trans (Equiv.swap (f 0) a)
  have he : e 0 = a := Equiv.swap_apply_left _ _
  rw [rootInt,relabel_integral p e]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let y := MeasurableEquiv.piCongrLeft (fun _ => Plane) e z
  have hy : y ∘ e = z := funext fun i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Plane) e z i
  have h1 := fullRoot_comp W y e.injective 0
  rw [hy,he,image_univ_of_surjective e.surjective] at h1
  exact h1.symm

omit [DecidableEq ι] in
lemma integral_fullWeight (p : Period) (W : Sites → ℝ) {n : ℕ} (h : Fintype.card ι = n) :
    (∫ y, fullWeight W y ∂productLaw p ι) = massInt p W n := by
  let e := (Fintype.equivFinOfCardEq h).symm
  rw [massInt,relabel_integral p e]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let y := MeasurableEquiv.piCongrLeft (fun _ => Plane) e z
  have hy : y ∘ e = z := funext fun i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Plane) e z i
  have h1 := congrFun (compose_eval W y e) univ
  rw [hy,image_univ_of_surjective e.surjective] at h1
  exact h1.symm

lemma component_split (p : Period) (W : Sites → ℝ) {a : ι} {C : Finset ι}
    (hc : C ⊆ univ.erase a) :
    (∫ y, rooted (evalSet W y) a C * evalSet W y (univ.erase a \ C) ∂productLaw p ι) =
      rootInt p W C.card * massInt p W ((univ.erase a).card - C.card) := by
  let D := insert a C
  let P := fun i => i ∈ D
  let b : Subtype P := ⟨a,mem_insert_self _ _⟩
  let G := fun z : (Subtype P → Plane) × ({i // ¬P i} → Plane) => fullRoot W z.1 b * fullWeight W z.2
  have h1 : a ∉ C := fun h => notMem_erase _ _ (hc h)
  have hd : D.card = C.card+1 := card_insert_of_notMem h1
  have h3 : Fintype.card (Subtype P) = C.card+1 := by
    rw [Fintype.card_subtype]
    simpa [P] using hd
  have h2 : Fintype.card {i // ¬P i} = (univ.erase a).card - C.card := by
    rw [Fintype.card_subtype_compl,card_erase_of_mem (mem_univ _),card_univ]
    rw [h3]; omega
  rw [← integral_fullRoot p W b h3,← integral_fullWeight p W h2,← integral_prod_mul]
  have h4 := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => row p) P).integral_comp' G
  refine Eq.trans ?_ (h4.trans ?_)
  case refine_2 =>
    unfold productLaw G
    congr 3
    apply Subsingleton.elim
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change _ = fullRoot W (y ∘ (Subtype.val : Subtype P → ι)) b *
    fullWeight W (y ∘ (Subtype.val : {i // ¬ P i} → ι))
  have he : univ.image (Subtype.val : Subtype P → ι) = D := by ext; simp [P]
  have he' : univ.image (Subtype.val : {i // ¬P i} → ι) = univ.erase a \ C := by
    ext i; simp [P,D,not_or]
  rw [fullRoot_comp W _ Subtype.val_injective,he,show b.val = a from rfl,
    show D.erase a = C from erase_insert h1,fullWeight,compose_eval]
  simp only [he']

end Orient.Thin.Cluster
