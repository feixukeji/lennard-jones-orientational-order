import Orient.Rec.Fibre.Borel

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω α ι : Type} [MeasurableSpace Ω]

lemma eqM : Family.Compares (Measurable (α := Ω) (β := Plane)) :=
  fun _ _ a b => measurableSet_eq_fun a b

lemma Family.prod {M : (Ω → α) → Prop} {s : Ω → Finset α} (m : Family M s)
    (c : Family.Compares M) {f : Ω → α → ℝ}
    (hf : ∀ a, M a → Measurable fun x => f x (a x)) :
    Measurable fun x => ∏ i ∈ s x, f x i := by
  apply m.eliminate (F := fun x A => ∏ i ∈ A, f x i) meas_glue measurable_const
  intro a t ha ht ih
  exact meas_glue.split (ht.mem c ha) ih ((hf a ha).mul ih)
    (fun x e => by rw [Finset.insert_eq_of_mem e]) (fun x e => Finset.prod_insert e)

lemma Family.sum {M : (Ω → α) → Prop} {s : Ω → Finset α} (m : Family M s)
    (c : Family.Compares M) {f : Ω → α → ℝ}
    (hf : ∀ a, M a → Measurable fun x => f x (a x)) :
    Measurable fun x => ∑ i ∈ s x, f x i := by
  apply m.eliminate (F := fun x A => ∑ i ∈ A, f x i) meas_glue measurable_const
  intro a t ha ht ih
  exact meas_glue.split (ht.mem c ha) ih ((hf a ha).add ih)
    (fun x e => by rw [Finset.insert_eq_of_mem e]) (fun x e => Finset.sum_insert e)

lemma Family.constants {M : (Ω → α) → Prop} (A : Finset α) (h : ∀ a, M fun _ => a) :
    Family M fun _ => A := by
  induction A using Finset.induction_on with
  | empty => exact .empty
  | insert _ _ _ ih => exact .insert (h _) ih

lemma Family.of_image [Countable ι] {A : Finset ι} {f : Ω → ι → α} {M : (Ω → α) → Prop}
    (m : Glue M) (hf : ∀ i, M fun x => f x i) :
    Family M fun x => A.image (f x) :=
  (Family.of_disc (Disc.const A)).image (fun _ hi => m.bind hi hf)

lemma coord {f : Ω → Plane} (hf : Measurable f) (i : Fin 2) :
    Measurable fun x => f x i := (continuous_coord i).measurable.comp hf

lemma uv (p : Period) : Measurable p.u ∧ Measurable p.v := by
  have m := (rotP p.angle).symm.continuous.measurable
  exact ⟨(coord m 0).sub ((coord m 1).div_const _), (measurable_const.mul (coord m 1)).div_const _⟩

lemma domain (p : Period) : MeasurableSet p.domain := by
  rw [show p.domain = {x | p.u x/p.L ∈ Ico (0:ℝ) 1} ∩
      {x | p.v x/p.L ∈ Ico (0:ℝ) 1} by ext x; exact p.mem_iff x]
  exact (((uv p).1.div_const _) measurableSet_Ico).inter (((uv p).2.div_const _) measurableSet_Ico)

lemma wrap (p : Period) : Measurable p.wrap := by
  refine meas_glue (fun i x => x-p.shift i ∈ p.domain) (fun i x => x-p.shift i) _
    (fun _ => (measurable_id.sub measurable_const) (domain _))
    (fun _ => measurable_id.sub measurable_const) ?_ ?_
  · intro x
    obtain ⟨i,hi⟩ := (p.wrap_spec x).2
    exact ⟨i,by rw [sub_eq_iff_eq_add.mpr hi]; exact (p.wrap_spec _).1⟩
  intro i x h
  simpa using p.wrap_shift h i

lemma lift (p : Period) (z : Plane) : Measurable (liftAt p z) := by
  let i (x) : Lattice := (⌊p.u (x-z)/p.L+1/2⌋,⌊p.v (x-z)/p.L+1/2⌋)
  have d : Disc i := (Disc.of_meas ((((uv p).1.comp (measurable_id.sub measurable_const)).div_const
    _ |>.add_const _).floor)).pair (Disc.of_meas ((((uv p).2.comp
      (measurable_id.sub measurable_const)).div_const _ |>.add_const _).floor))
  exact measurable_id.sub (meas_glue.bind (g := fun _ i => p.shift i) d (fun _ => measurable_const))

lemma cell_idx (p : Period) (n : ℕ) {f : Ω → Plane} (m : Measurable f) :
    Disc (fun x => Record.cellIndex p n (f x)) :=
  (Disc.of_meas (((measurable_const.mul ((uv p).1.comp m)).div_const _).floor)).pair
    (Disc.of_meas (((measurable_const.mul ((uv p).2.comp m)).div_const _).floor))

lemma gaugeM (p : Period) : Measurable (Code.gauge p) :=
  (continuous_abs.measurable.comp (uv p).1).max (continuous_abs.measurable.comp (uv p).2)

lemma sepM (p : Period) {f g : Ω → Plane} (a : Measurable f) (b : Measurable g) :
    Measurable (fun x => sepDist p (f x) (g x)) :=
  Measurable.iInf fun _ => ((a.sub b).add measurable_const).norm

lemma key_lt {f g : Ω → Plane} (a : Measurable f) (b : Measurable g) :
    Event fun x => key (f x) < key (g x) := by
  have l : Event fun x => f x 0 < g x 0 := measurableSet_lt (coord a _) (coord b _)
  have e : Event fun x => f x 0 = g x 0 := measurableSet_eq_fun (coord a _) (coord b _)
  have v : Event fun x => f x 1 < g x 1 := measurableSet_lt (coord a _) (coord b _)
  exact (l.or (e.and v)).cong fun _ => by rw [Prod.Lex.lt_iff]; rfl

structure Probes (S : Ω → Set Plane) (ι : Type) where
  val : ι → Ω → Plane
  m : ∀ i, Measurable (val i)
  onSite : ι → Ω → Prop
  active : ∀ i, Event (onSite i)
  spec : ∀ x y, y ∈ S x ↔ ∃ i, onSite i x ∧ val i x = y

namespace Probes
variable {S : Ω → Set Plane} [Countable ι] (h : Probes S ι)

def numbered (p : Period) {n : ℕ} (σ : Fin n → Bits) {X : Ω → Fin n → Plane}
    (m : ∀ i, Measurable fun x => X x i) :
    Probes (fun x => support p (Finset.univ.image fun i => (X x i,σ i))) (Fin n × Lattice) where
  val i x := p.shift i.2 + X x i.1
  m i := measurable_const.add (m _)
  onSite i x := X x i.1 ∈ p.domain
  active i := m i.1 (domain p)
  spec x y := by
    constructor
    · intro hy
      obtain ⟨z,⟨⟨a,ha,rfl⟩,hz⟩,v,rfl⟩ := mem_iUnion₂.mp hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(i,v),hz,rfl⟩
    rintro ⟨⟨i,v⟩,m,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,⟨⟨(X x i,σ i),Finset.mem_image_of_mem _ (Finset.mem_univ i),rfl⟩,m⟩,v,rfl⟩

include h

lemma ex {P : Ω → Plane → Prop} (m : ∀ f, Measurable f → Event fun x => P x (f x)) :
    Event fun x => ∃ y ∈ S x, P x y := by
  apply (Event.ex (p := fun x i => h.onSite i x ∧ P x (h.val i x)) fun i =>
    (h.active i).and (m _ (h.m i))).cong
  intro x
  simp only [h.spec]
  grind

lemma all {P : Ω → Plane → Prop} (m : ∀ f, Measurable f → Event fun x => P x (f x)) :
    Event fun x => ∀ y ∈ S x, P x y := by
  simpa only [not_exists,not_and,not_not] using (h.ex (P := fun x y => ¬P x y)
    fun f hf => (m f hf).neg).neg

lemma mem {f : Ω → Plane} (m : Measurable f) : Event fun x => f x ∈ S x := by
  simpa using h.ex (P := fun x i => i = f x) fun g mg => eqM _ _ mg m

lemma finite (fin : ∀ x, (S x).Finite) : Family Measurable fun x => (fin x).toFinset := by
  let A (t : Finset ι) (x : Ω) := t.image fun i => h.val i x
  have ma (t) : Family Measurable (A t) := by
    convert Family.of_image (A := t) (f := fun x i => h.val i x) meas_glue h.m using 1
    funext x; ext y; simp [A]
  have ok (t) : Event fun x => A t x = (fin x).toFinset := by
    refine (((ma t).all (P := fun x y => y ∈ S x) fun _ => h.mem).and
      (h.all (P := fun x y => y ∈ A t x) fun _ => (ma t).mem eqM)).cong fun x => ?_
    simp only [Finset.ext_iff,Set.Finite.mem_toFinset]; grind
  refine Family.glue _ A _ ok ma ?_ (fun _ _ e => e.symm)
  intro x
  rcases isEmpty_or_nonempty ι with a|a
  · refine ⟨∅,?_⟩
    ext y
    simp [A,h.spec]
  choose! f hf using fun y (hy : y ∈ S x) => (h.spec x y).mp hy
  refine ⟨(fin x).toFinset.image f,?_⟩
  unfold A
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun y hy => (hf y ((fin x).mem_toFinset.mp hy)).2)).trans
    Finset.image_id

end Probes
end Orient.Rec.Fibre
