import Orient.Rec.Fibre.Probes

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω α β : Type} [MeasurableSpace Ω]

lemma Family.img [DecidableEq β] {M : (Ω → α) → Prop} {N : (Ω → β) → Prop}
    {s : Ω → Finset α} (h : Family M s) {F : Ω → α → β} (a : ∀ f, M f → N fun x => F x (f x)) :
    Family N fun x => (s x).image (F x) := by
  convert h.image (F := F) a using 1
  funext x; ext y; simp

lemma Family.join [DecidableEq β] {M : (Ω → α) → Prop} {N : (Ω → β) → Prop}
    {s : Ω → Finset α} (h : Family M s) {F : Ω → α → Finset β}
    (a : ∀ f, M f → Family N fun x => F x (f x)) :
    Family N fun x => (s x).biUnion (F x) := by
  convert h.biUnion (F := F) a using 1
  funext x; ext y; simp

lemma Family.merge [DecidableEq α] {M : (Ω → α) → Prop} {s t : Ω → Finset α}
    (h : Family M s) (k : Family M t) : Family M fun x => s x ∪ t x := by
  convert h.union k using 1
  funext x; ext y; simp

lemma Family.sdiff [DecidableEq α] {M : (Ω → α) → Prop} {s t : Ω → Finset α}
    (h : Family M s) (k : Family M t) (e : Family.Compares M) : Family M fun x => s x \ t x := by
  convert h.filter (P := fun x i => i ∉ t x) (fun _ m => (k.mem e m).neg) using 1
  funext x; ext y; simp

lemma Family.pick {M : (Ω → α) → Prop} {N : (Ω → β) → Prop}
    {s : Ω → Finset α} (h : Family M s) (G : Glue N)
    {F : Ω → α → β} (a : ∀ f, M f → N fun x => F x (f x)) {g : Ω → β} (b : N g)
    {P : Ω → α → Prop} (m : ∀ f, M f → Event fun x => P x (f x))
    {t : Ω → β} (e : ∀ x i, i ∈ s x → P x i → t x = F x i)
    (d : ∀ x, (¬ ∃ i ∈ s x, P x i) → t x = g x) : N t := by
  induction h generalizing P t with
  | empty =>
    rw [show t = g from funext fun x => d x (by simp)]
    exact b
  | @insert f v hf hv ih =>
    let z' := fun x => if ∃ i ∈ v x, P x i then t x else g x
    have w : N z' := ih m (fun x i hi u => by
      rw [show z' x = t x from ite_eq_left ⟨_,hi,u⟩]; exact e x i (Finset.mem_insert_of_mem hi) u)
      (fun x h => ite_eq_right h)
    refine G.split (m f hf) (a f hf) w (fun x u => e x _ (Finset.mem_insert_self _ _) u) ?_
    intro x hx
    unfold z'
    split
    · rfl
    next hn => exact d x (by simpa [hx] using hn)
  | glue p f u hp hf c eq ih =>
    let y := fun i x => if p i x then t x else g x
    refine G p y t hp (fun i => ?_) c (fun i x h => (ite_eq_left h).symm)
    apply ih i (P := fun x z => p i x ∧ P x z) (fun f hf => (hp i).and (m f hf))
    · rintro x j hj ⟨a,k⟩
      exact (ite_eq_left a).trans (e x j (by rw [eq i x a]; exact hj) k)
    intro x hn
    unfold y
    split
    next a =>
      apply d
      rw [eq i x a]
      simpa [a] using hn
    rfl

lemma Family.plane_pick {s : Ω → Finset Plane} (h : Family Measurable s)
    {t : Ω → Plane} {P : Ω → Plane → Prop}
    (m : ∀ f, Measurable f → Event fun x => P x (f x))
    (e : ∀ x i, i ∈ s x → P x i → t x = i)
    (d : ∀ x, (¬ ∃ i ∈ s x, P x i) → t x = 0) : Measurable t :=
  h.pick (F := fun _ i => i) meas_glue (fun _ a => a) measurable_const m e d

end Orient.Rec.Fibre
