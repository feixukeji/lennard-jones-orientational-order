import Order.FlowDensity

/-! A common labelled chart for every deletion face. A fixed transition
on a subcloud only reads the coordinates of that subcloud. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete SectorSpace SectorPartials Swap.Jet

variable {r : Run} {j k n : ℕ} {p : Period} {σ : Fin k → Bits} {x y : Sector k}
  {C D X : Cloud} {g : Fun} {K : ℝ}

lemma record_self (p : Period) (x : Sector k) : record p x x = id := by
  funext z
  simp [record]

lemma record_wrap (hx : Function.Injective (p.wrap ∘ x)) (y : Sector k) (i : Fin k) :
    p.wrap (record p x y (p.wrap (x i))) = p.wrap (y i) := by
  obtain ⟨v,hv⟩ := (p.wrap_spec (x i)).2
  rw [record_apply hx,show p.wrap (x i) + (y i-x i) = y i+p.shift (-v) by
    rw [p.shift_neg]
    nth_rw 2 [hv]
    abel]
  exact wrap_periodic ..

lemma record_ready (hx : Function.Injective (p.wrap ∘ x)) (hy : Function.Injective (p.wrap ∘ y))
    (σ : Fin k → Bits) : Ready p (SectorPartials.cloud p σ x) (record p x y) := by
  intro z hz w hw eq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
  simp only [Function.comp_apply,record_wrap hx] at eq
  rw [show i = l from hy eq]

lemma record_chain (hx : Function.Injective (p.wrap ∘ x)) (hy : Function.Injective (p.wrap ∘ y))
    (sub : X ⊆ SectorPartials.cloud p σ x) (v : Sector k) :
    ∀ z ∈ (Run.move p (record p x y) X).image Prod.fst,
      rebase p X (record p x y) (record p x v) z = record p y v z := by
  have h := (record_ready hx hy σ).sub sub
  rw [moved_positions]
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  rw [Function.comp_apply,rebase_point h hb]
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp (sub ha)
  rw [← e]
  simp only [record_wrap hx]
  rw [record_apply hy,record_apply hx,record_apply hx]
  abel

lemma words_large (ok : r.sectorOK j p C) (η : 0 < r.a.η) (read : Action.Reads C g)
    (jets : Action.RegularAt C n g K) (X : Cloud) :
    WordData X K n g := by
  have ready := (sector_near ok η).self_of_nhds.1
  have e := Swap.move_id (p := p) (X := C) fun _ h => (ok.2 _ h).1
  have eq : g = g ∘ rebase p C id := by
    funext u
    refine read _ _ fun z hz => ?_
    have t := rebase_point ready hz u
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    rw [id_eq,Swap.wrap_id (ok.2 a ha).1,add_sub_cancel] at t
    exact t.symm
  rw [eq]
  exact ⟨Here.pull ready (by rw [e]; exact jets.1.here),
    Action.ContWords.pull ready e.subset jets.2⟩

variable {α : Type} [MeasurableSpace α] {F : Cloud → Cloud → Patch → α → ℝ}

lemma motion_data (η : 0 < r.a.η) (hx : x ∈ domain r p k) (hy : y ∈ domain r p k)
    (col : coloured r j σ) (sub : C ∪ D ⊆ SectorPartials.cloud p σ x)
    (dis : Disjoint C D) (f : r.labels j C) (terms : Action.Average.Terms r j p F K)
    (a : α) :
    Data K y 7 (Action.motion r j p F C D f.val a ∘ record p x) := by
  have i := SectorPartials.distinct η hx
  have l := SectorPartials.distinct η hy
  let u := record p x y
  have ready : Ready p (C ∪ D) u := (record_ready i l σ).sub sub
  let V := Run.move p u C
  let W := Run.move p u D
  have ok : r.sectorOK j p (V ∪ W) := by
    have sub' : Run.move p u (C ∪ D) ⊆ Run.move p u (SectorPartials.cloud p σ x) :=
      Finset.image_mono _ sub
    have e : Run.move p u (SectorPartials.cloud p σ x) = SectorPartials.cloud p σ y :=
      record_move i σ y
    rw [e,show Run.move p u (C ∪ D) = V ∪ W from Finset.image_union ..] at sub'
    exact Swap.sector_sub (cloud_valid hy col) sub'
  let lab : r.labels j V := ⟨_,label_ready (ready.sub Finset.subset_union_left) f⟩
  let G := Action.motion r j p F V W lab.val a
  have read : Action.Reads (V ∪ W) G := Action.Average.motion_reads lab a
  have eq : Action.motion r j p F C D f.val a ∘ record p x = G ∘ record p y := by
    rw [Action.Average.motion_rebase ready f]
    funext v
    refine read _ _ ?_
    have link := record_chain i l sub v
    rw [show Run.move p (record p x y) (C ∪ D) = V ∪ W from Finset.image_union ..] at link
    exact link
  rw [eq]
  refine pull _ (record_cont p y).continuousAt (record_self p y) ?_
    (words_large ok η read ((terms V W ok (ready.disjoint dis) lab).2 a) (SectorPartials.cloud p σ y))
  intro a
  exact ⟨(p.wrap (y a.1),a.2),⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ a.1),rfl⟩,record_line l a⟩

lemma motion_meas (η : 0 < r.a.η) (hx : x ∈ domain r p k) (hy : y ∈ domain r p k)
    (col : coloured r j σ) (sub : C ∪ D ⊆ SectorPartials.cloud p σ x)
    (dis : Disjoint C D) (f : r.labels j C) (terms : Action.Average.Terms r j p F K) :
    Measurable fun a => Action.motion r j p F C D f.val a (record p x y) := by
  have i := SectorPartials.distinct η hx
  have l := SectorPartials.distinct η hy
  let u := record p x y
  have ready : Ready p (C ∪ D) u := (record_ready i l σ).sub sub
  have sub' : Run.move p u (C ∪ D) ⊆ Run.move p u (SectorPartials.cloud p σ x) :=
    Finset.image_mono _ sub
  have e : Run.move p u (SectorPartials.cloud p σ x) = SectorPartials.cloud p σ y :=
    record_move i σ y
  rw [e,show Run.move p u (C ∪ D) = Run.move p u C ∪ Run.move p u D from Finset.image_union ..] at sub'
  exact (terms _ _ (Swap.sector_sub (cloud_valid hy col) sub') (ready.disjoint dis)
    ⟨_,label_ready (ready.sub Finset.subset_union_left) f⟩).1

end Orient.Evo.Flow
