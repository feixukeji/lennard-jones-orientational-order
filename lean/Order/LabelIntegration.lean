import Orient.Evo.Dyn.Reference
import Order.LabelVolume

noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def zeroLabels {ι : Type} [Fintype ι] (x : ι → Plane) : Cloud :=
  Finset.univ.image fun i => (x i,(∅ : Bits))

def cloudFamily {ι : Type} (H : Cloud → (ι → Plane) → ℝ≥0∞) :=
  ∀ (α : Type) [MeasurableSpace α] {C : α → Cloud} {X : α → ι → Plane},
    Evo.Dyn.Many C → Measurable X → Measurable fun z => H (C z) (X z)

namespace LabelIntegration
open Evo.Dyn

variable {ι : Type} [Fintype ι] {H : Cloud → (ι → Plane) → ℝ≥0∞}

private def orders (ι : Type) [Fintype ι] (D : Cloud) :=
  {x : ι → Plane | Function.Injective x ∧ zeroLabels x = D}

private def weight (H : Cloud → (ι → Plane) → ℝ≥0∞) (C D : Cloud) :=
  ∑' x : orders ι D, H C x.val

private lemma same_cloud {α : Type} [MeasurableSpace α] {C D : α → Cloud}
    (c : Many C) (d : Many D) : MeasurableSet {a | C a = D a} := by
  have eq (a) : C a = D a ↔ (∀ z ∈ C a, z ∈ D a) ∧ (∀ z ∈ D a, z ∈ C a) :=
    ⟨fun h => by rw [h]; exact ⟨fun _ m => m,fun _ m => m⟩,
      fun h => Finset.Subset.antisymm (fun z => h.1 z) (fun z => h.2 z)⟩
  simp only [eq]
  exact (c.list.all (P := fun a z => z ∈ D a) (fun z hz => d.list.item z hz)).inter
    (d.list.all (P := fun a z => z ∈ C a) (fun z hz => c.list.item z hz))

-- The cover can repeat tuples: Listed.tsum counts each distinct ordering once.
private lemma orders_listed {α : Type} [MeasurableSpace α] {D : α → Cloud}
    (d : Many D) : Listed fun a => orders ι (D a) := by
  constructor
  · intro x mx
    have coord (i : ι) := (measurable_pi_apply i).comp mx
    have inj : MeasurableSet {a | Function.Injective (x a)} := by
      simpa only [injOn_univ] using injective_meas (y := x) coord univ
    have z : Many fun a => zeroLabels (x a) :=
      Many.image (x := fun i a => (x a i,(∅:Bits))) fun i => (coord i).prodMk measurable_const
    exact inj.inter (same_cloud z d)
  obtain ⟨κ,c,z,m,cover⟩ := d.list.cover
  refine ⟨ι → κ,inferInstance,fun f a i => (z (f i) a).1,
    fun f => Measurable.of_eval fun i => (m (f i)).fst,?_⟩
  intro a x hx
  have hit (i) : ∃ j, z j a = (x i,(∅:Bits)) := by
    apply cover a
    rw [← hx.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  choose f hf using hit
  exact ⟨f,funext fun i => congrArg Prod.fst (hf i)⟩

private lemma joint (m : cloudFamily H) (k : ℕ) : Evo.Dyn.Joint k (weight H) := by
  intro α β _ _ v w
  let Z := (α → Plane) × (β → Plane)
  have d : Many (fun z : Z => marks z.2 w) := many_marks measurable_snd w
  exact (orders_listed (ι := ι) d).tsum (f := fun z x => H (marks z.1 v) x)
    fun _ mx => m _ (many_marks measurable_fst v) mx

private lemma subset_sum (H : Cloud → (ι → Plane) → ℝ≥0∞) (Y : Cloud) :
    ∑ D ∈ Y.powerset, weight H (Y \ D) D =
      ∑' x : ι → Plane, if Function.Injective x ∧ zeroLabels x ⊆ Y then
        H (Y \ zeroLabels x) x else 0 := by
  have expand (D) : weight H (Y \ D) D =
      ∑' x : ι → Plane, if Function.Injective x ∧ zeroLabels x = D then H (Y \ D) x else 0 := by
    refine (tsum_subtype (orders ι D) (H (Y \ D))).trans (tsum_congr fun x => ?_)
    by_cases h : Function.Injective x ∧ zeroLabels x = D
    · rw [Set.indicator_of_mem (show x ∈ orders ι D from h),ite_eq_left h]
    rw [Set.indicator_of_notMem (show x ∉ orders ι D from h),ite_eq_right h]
  simp only [expand]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun x => ?_
  by_cases h : Function.Injective x ∧ zeroLabels x ⊆ Y
  · rw [Finset.sum_eq_single_of_mem (zeroLabels x) (Finset.mem_powerset.mpr h.2),
      ite_eq_left h,ite_eq_left (And.intro h.1 rfl)]
    exact fun D _ ne => ite_eq_right fun eq => ne eq.2.symm
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun D hD => ite_eq_right fun eq => h ⟨eq.1,?_⟩
  rw [eq.2]
  exact Finset.mem_powerset.mp hD

private lemma labels_comp {κ : Type} [Fintype κ] (y : κ → Plane) (e : ι ≃ κ) :
    zeroLabels (y ∘ e) = zeroLabels y := by
  ext z
  simp only [zeroLabels,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa⟩⟩

private def orderEquiv {n : ℕ} {y : Fin n → Plane} (hy : Function.Injective y) :
    (ι ≃ Fin n) ≃ ↥(orders ι (zeroLabels y)) := by
  refine Equiv.ofBijective (fun e => ⟨y ∘ e,hy.comp e.injective,labels_comp y e⟩) ⟨?_,?_⟩
  · intro e f h
    exact Equiv.ext fun i => hy (congrFun (congrArg Subtype.val h) i)
  intro x
  have hit (i : ι) : ∃ j, y j = x.val i := by
    have sub : zeroLabels x.val ⊆ zeroLabels y := x.property.2.le
    have t : (x.val i,(∅:Bits)) ∈ zeroLabels y :=
      sub (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp t
    exact ⟨j,congrArg Prod.fst h⟩
  choose f hf using hit
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact x.property.1 ((hf i).symm.trans ((congrArg y h).trans (hf j)))
    intro j
    have t : (y j,(∅:Bits)) ∈ zeroLabels x.val := by
      rw [x.property.2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp t
    exact ⟨i,hy ((hf i).trans (congrArg Prod.fst h))⟩
  exact ⟨Equiv.ofBijective f bij,Subtype.ext (funext hf)⟩

private lemma sector_sum (k : ℕ) (H : Cloud → (ι → Plane) → ℝ≥0∞) (C : Cloud)
    {n : ℕ} {y : Fin n → Plane} (hy : Function.Injective y) :
    Evo.Dyn.total k (weight H C) y = ∑ e : ι ≃ Fin n, H C (y ∘ e) := by
  let blank : Fin n → Word k := fun _ _ => false
  have zero : marks y blank = zeroLabels y := by simp [marks,blank,bits,zeroLabels]
  rw [Evo.Dyn.total,Finset.sum_eq_single_of_mem blank (Finset.mem_univ _)]
  · rw [zero,weight,← (orderEquiv (ι := ι) hy).tsum_eq,tsum_fintype]
    rfl
  intro w _ ne
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  exfalso
  apply ne
  funext i b
  have t : (y i,bits (w i)) ∈ zeroLabels x.val := by
    rw [x.property.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨_,_,h⟩ := Finset.mem_image.mp t
  have empty : bits (w i) = ∅ := (congrArg Prod.snd h).symm
  change w i b = false
  by_contra! no
  have m : b.val ∈ bits (w i) := mem_bits.mpr ⟨b.isLt,by simpa using no⟩
  simp [empty] at m

private lemma sector_integral (k n : ℕ) (A : Set Plane) (m : cloudFamily H) (C : Cloud) :
    labelled k (Fin n) A (weight H C) =
      ∑ _ : ι ≃ Fin n, ∫⁻ x in lb ι A, H C x := by
  have meas (e : ι ≃ Fin n) : Measurable fun y : Fin n → Plane => H C (y ∘ e) :=
    m _ (Many.const C) (Measurable.of_eval fun i => measurable_pi_apply (e i))
  unfold labelled
  rw [lintegral_congr_ae (g := fun y => ∑ e : ι ≃ Fin n, H C (y ∘ e))
    ((ae_restrict_of_ae (Local.ae_injective n)).mono fun _ hy => sector_sum k H C hy),
    lintegral_finsetSum _ (fun e _ => meas e)]
  refine Finset.sum_congr rfl fun e _ => ?_
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) e
  have mp : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) e
  have pre : E ⁻¹' lb (Fin n) A = lb ι A :=
    Equiv.piCongrLeft_preimage_univ_pi (α := fun _ : Fin n => Plane) e (fun _ => A)
  rw [← mp.setLIntegral_comp_preimage_emb E.measurableEmbedding (fun y => H C (y ∘ e))
    (lb (Fin n) A),pre]
  refine lintegral_congr fun x => congrArg (H C) (funext fun i => ?_)
  exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => Plane) e x i

private lemma unordered (k : ℕ) (A : Set Plane) (m : cloudFamily H) (C : Cloud) :
    integrate k A (weight H C) = ∫⁻ x in lb ι A, H C x := by
  change (∑' n : ℕ, (n.factorial:ℝ≥0∞)⁻¹ * labelled k (Fin n) A (weight H C)) = _
  rw [tsum_eq_single (Fintype.card ι)]
  · rw [sector_integral k _ A m,Finset.sum_const,Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin ι),nsmul_eq_mul,
      ENNReal.inv_mul_cancel_left (by positivity) (by finiteness)]
  intro n ne
  rw [sector_integral k n A m]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
  exact (ne (by simpa using (Fintype.card_congr e).symm)).elim

private lemma commute (k : ℕ) (A : Set Plane) (m : cloudFamily H) :
    (∫⁻ x in lb ι A, integrate k A (fun C => H C x)) =
      integrate k A (fun C => ∫⁻ x in lb ι A, H C x) := by
  have point (x : ι → Plane) : Evo.Dyn.Borel fun C => H C x :=
    fun _ _ _ h => m _ h measurable_const
  have outer : Evo.Dyn.Borel fun C => ∫⁻ x in lb ι A, H C x := by
    intro α _ C h
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (lb ι A))
      (f := fun z : α × (ι → Plane) => H (C z.1) z.2)
      (m _ (h.comp measurable_fst) measurable_snd)
  rw [← reference_apply outer]
  simp only [← reference_apply (point _) k A]
  exact lintegral_lintegral_swap (f := fun x z => H (draw z) x)
    (m _ (draw_many.comp measurable_snd) measurable_fst).aemeasurable

end LabelIntegration

open LabelIntegration in
theorem label_integration {ι : Type} [Fintype ι] (k : ℕ) (A : Set Plane)
    {H : Cloud → (ι → Plane) → ℝ≥0∞} (m : cloudFamily H) :
    (∫⁻ x in lb ι A, integrate k A (fun C => H C x)) =
      integrate k A (fun Y => ∑' x : ι → Plane,
        if Function.Injective x ∧ zeroLabels x ⊆ Y then H (Y \ zeroLabels x) x else 0) := by
  rw [commute k A m,← funext (unordered k A m),← Evo.Dyn.integrate_split (joint m k) A]
  exact congrArg (integrate k A) (funext (subset_sum H))

end Orient.Swap.Str
