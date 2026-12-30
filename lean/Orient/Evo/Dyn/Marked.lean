import Orient.Evo.Extension

/-! Labelled sectors with counting measure on bit words. A fixed subset of the
labels splits both the Lebesgue variables and the bit words. -/
noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

abbrev Word (k : ℕ) := Fin k → Bool
def bits {k : ℕ} (w : Word k) : Bits := (Finset.univ.filter fun b => w b).image Fin.val
def marks {ι : Type} [Fintype ι] {k : ℕ} (x : ι → Plane) (w : ι → Word k) : Cloud :=
  Finset.univ.image fun i => (x i,bits (w i))

def total (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (f : Cloud → ℝ≥0∞) (x : ι → Plane) :=
  ∑ w : ι → Word k, f (marks x w)

def labelled (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set Plane) (f : Cloud → ℝ≥0∞) :=
  ∫⁻ x in lb ι A, total k f x

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ} {A : Set Plane}

lemma marks_comp (x : κ → Plane) (w : κ → Word k) (e : ι ≃ κ) :
    marks (x ∘ e) (w ∘ e) = marks x w := by
  ext a
  simp only [marks,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨i,h⟩ => ⟨e.symm i,by simpa⟩⟩

variable [DecidableEq ι] [DecidableEq κ]

lemma total_comp (x : κ → Plane) (e : ι ≃ κ) (f : Cloud → ℝ≥0∞) :
    total k f (x ∘ e) = total k f x := by
  symm
  exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun w =>
    congrArg f (marks_comp x w e).symm

lemma labelled_congr (e : ι ≃ κ) (f : Cloud → ℝ≥0∞) :
    labelled k ι A f = labelled k κ A f := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Plane) e
  have act (x : ι → Plane) : E x ∘ e = x :=
    funext fun i => Equiv.piCongrLeft_apply_apply (P := fun _ : κ => Plane) e x i
  have s : E ⁻¹' lb κ A = lb ι A := by
    ext x
    rw [mem_preimage,mem_lb,mem_lb]
    have h (i) : E x (e i) = x i := congrFun (act x) i
    exact ⟨fun hx i => by rw [← h]; exact hx _,fun hx i => by
      obtain ⟨i,rfl⟩ := e.surjective i; rw [h]; exact hx _⟩
  have a := (volume_measurePreserving_piCongrLeft (fun _ : κ => Plane) e).setLIntegral_comp_preimage_emb
    E.measurableEmbedding (total k f) (lb κ A)
  refine Eq.trans ?_ a
  rw [s]
  refine lintegral_congr fun x => ?_
  simpa only [act] using total_comp (k := k) (E x) e f

lemma labelled_card (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set Plane) (f : Cloud → ℝ≥0∞) :
    labelled k ι A f = labelled k (Fin (Fintype.card ι)) A f :=
  labelled_congr (Fintype.equivFin ι) f

def Joint (k : ℕ) (F : Cloud → Cloud → ℝ≥0∞) :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (v : ι → Word k) (w : κ → Word k),
    Measurable fun z : (ι → Plane) × (κ → Plane) => F (marks z.1 v) (marks z.2 w)

variable {F : Cloud → Cloud → ℝ≥0∞}

lemma Joint.sum (h : Joint k F) :
    Measurable fun z : (ι → Plane) × (κ → Plane) =>
      total k (fun C => total k (F C) z.2) z.1 :=
  Finset.measurable_fun_sum _ fun v _ => Finset.measurable_fun_sum _ fun w _ => h ι κ v w

lemma Joint.outer (h : Joint k F) (A : Set Plane) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Measurable fun x : ι → Plane => total k (fun C => labelled k κ A (F C)) x := by
  refine Finset.measurable_fun_sum _ fun v _ => ?_
  exact Measurable.lintegral_prod_right'
    (ν := volume.restrict (lb κ A))
    (f := fun z : (ι → Plane) × (κ → Plane) => total k (F (marks z.1 v)) z.2)
    (Finset.measurable_fun_sum _ fun w _ => h ι κ v w)

lemma Joint.outer_integrate (h : Joint k F) (A : Set Plane) :
    Measurable fun x : ι → Plane => total k (fun C => integrate k A (F C)) x := by
  refine Finset.measurable_fun_sum _ fun v _ => Measurable.tsum fun n => ?_
  exact Measurable.const_mul (Measurable.lintegral_prod_right'
    (ν := volume.restrict (lb (Fin n) A))
    (f := fun z : (ι → Plane) × (Fin n → Plane) => total k (F (marks z.1 v)) z.2)
    (Finset.measurable_fun_sum _ fun w _ => h ι (Fin n) v w)) _

def sectionSum (k : ℕ) (F : Cloud → Cloud → ℝ≥0∞) (s : Finset ι) (x : ι → Plane) :=
  total k (fun C => total k (F C) (fun i : {i // i ∉ s} => x i)) (fun i : s => x i)

lemma Joint.meas_sectionSum (h : Joint k F) (s : Finset ι) :
    Measurable (Dyn.sectionSum k F s) := by
  have a : Measurable (fun x : ι → Plane => fun i : s => x i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have b : Measurable (fun x : ι → Plane => fun i : {i // i ∉ s} => x i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  unfold sectionSum total
  refine Finset.measurable_fun_sum _ fun v _ => Finset.measurable_fun_sum _ fun w _ => ?_
  exact (h s {i // i ∉ s} v w).comp (a.prodMk b)

lemma split_sector (h : Joint k F) (s : Finset ι) (A : Set Plane) :
    ∫⁻ x in lb ι A, sectionSum k F s x =
      labelled k s A fun C => labelled k {i // i ∉ s} A (F C) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Plane) (fun i => i ∈ s)
  let f := fun z : (s → Plane) × ({i // i ∉ s} → Plane) =>
    total k (fun C => total k (F C) z.2) z.1
  have p := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => Plane) (fun i => i ∈ s)
  have t := p.setLIntegral_comp_preimage_emb E.measurableEmbedding f (lb s A ×ˢ lb {i // i ∉ s} A)
  have e : E ⁻¹' (lb s A ×ˢ lb {i // i ∉ s} A) = lb ι A := by
    ext x
    rw [mem_preimage,mem_prod,mem_lb,mem_lb,mem_lb]
    refine ⟨fun h i => ?_,fun h => ⟨fun i => h i,fun i => h i⟩⟩
    by_cases m : i ∈ s
    · exact h.1 ⟨i,m⟩
    exact h.2 ⟨i,m⟩
  have z : ∫⁻ x in lb ι A, sectionSum k F s x =
      ∫⁻ y in lb s A ×ˢ lb {i // i ∉ s} A, f y ∂(volume.prod volume) := by
    rw [e,Measure.volume_eq_prod] at t
    convert t
    rfl
  rw [z,← Measure.prod_restrict,lintegral_prod _ (show Measurable f from h.sum).aemeasurable]
  unfold labelled
  refine lintegral_congr fun x => ?_
  have m (v : s → Word k) : Measurable fun y : {i // i ∉ s} → Plane => total k (F (marks x v)) y :=
    Finset.measurable_fun_sum _ fun w _ =>
      (h s {i // i ∉ s} v w).comp (measurable_const.prodMk measurable_id)
  exact lintegral_finsetSum (μ := volume.restrict (lb {i // i ∉ s} A)) Finset.univ (fun v _ => m v)

lemma sum_subsets {n : ℕ} {x : Fin n → Plane} (hx : Function.Injective x) :
    total k (fun X => ∑ D ∈ X.powerset, F (X \ D) D) x =
      ∑ s : Finset (Fin n), sectionSum k F s x := by
  have reindex (w : Fin n → Word k) :
      ∑ D ∈ (marks x w).powerset, F (marks x w \ D) D =
        ∑ s : Finset (Fin n), F (marks (fun i : s => x i) (fun i : s => w i))
          (marks (fun i : {i // i ∉ s} => x i) (fun i : {i // i ∉ s} => w i)) := by
    let a := fun i => (x i,bits (w i))
    have inj : Function.Injective a := fun _ _ h => hx (congrArg Prod.fst h)
    unfold marks
    rw [Finset.powerset_image,Finset.sum_image (Finset.image_injective inj).injOn,
      Finset.powerset_univ]
    let E : Equiv.Perm (Finset (Fin n)) := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
    refine Fintype.sum_equiv E _ _ fun s => ?_
    change F (Finset.univ.image a \ s.image a) _ = F _ _
    rw [← Finset.image_sdiff _ _ inj]
    congr 1
    · ext z
      simp [E,Finset.mem_image,Subtype.exists,a]
    · ext z
      simp [E,Finset.mem_image,Subtype.exists,a]
  unfold total
  simp only [reindex]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold sectionSum total
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Word k))
  intro w
  rfl

end Orient.Evo.Dyn
