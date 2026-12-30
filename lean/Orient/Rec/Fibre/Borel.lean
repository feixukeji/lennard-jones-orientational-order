import Orient.Rec.Fibre.Factor
import Orient.Measurable

/-! Measurable families of finite sets. Each finite set is given by
measurable entries on countably many Borel pieces. The entries need
not be distinct. This also works for the discrete alphabets of §4. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre

variable {Ω α β ι : Type} [MeasurableSpace Ω]

def Event (p : Ω → Prop) := MeasurableSet {x | p x}
def Disc (f : Ω → α) := ∀ a, Event fun x => f x = a

namespace Event
variable {p q : Ω → Prop}

lemma const (b : Prop) : Event (fun _ : Ω => b) := by by_cases b <;> simp_all [Event]
lemma neg (h : Event p) : Event (fun x => ¬p x) := MeasurableSet.compl h
lemma and (h : Event p) (g : Event q) : Event (fun x => p x ∧ q x) := MeasurableSet.inter h g
lemma or (h : Event p) (g : Event q) : Event (fun x => p x ∨ q x) := MeasurableSet.union h g
lemma imp (h : Event p) (g : Event q) : Event (fun x => p x → q x) := by
  simpa only [imp_iff_not_or] using h.neg.or g
lemma iff (h : Event p) (g : Event q) : Event (fun x => p x ↔ q x) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp g).and (g.imp h)
lemma all [Countable ι] {p : Ω → ι → Prop} (h : ∀ i, Event fun x => p x i) :
    Event fun x => ∀ i, p x i := by
  unfold Event
  rw [ofPred_forall]
  exact MeasurableSet.iInter h
lemma ex [Countable ι] {p : Ω → ι → Prop} (h : ∀ i, Event fun x => p x i) :
    Event fun x => ∃ i, p x i := by
  unfold Event
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h
lemma cong (h : Event p) (e : ∀ x, p x ↔ q x) : Event q := funext (fun x => propext (e x)) ▸ h
lemma decide (h : Event p) [DecidablePred p] : Disc (fun x => decide (p x)) := by
  intro b
  cases b
  · simpa using h.neg
  simpa using h

end Event

def Glue (M : (Ω → α) → Prop) := ∀ {ι : Type} [Countable ι] (p : ι → Ω → Prop)
  (f : ι → Ω → α) (g : Ω → α), (∀ i, Event (p i)) → (∀ i, M (f i)) →
  (∀ x, ∃ i, p i x) → (∀ i x, p i x → g x = f i x) → M g

lemma event_glue : Glue (Event (Ω := Ω)) := by
  intro ι _ p f g hp hf cover e
  exact (Event.ex (p := fun x i => p i x ∧ f i x) (fun i => (hp i).and (hf i))).cong fun x =>
    ⟨fun ⟨i,h,u⟩ => (e i x h).symm ▸ u,fun t => by
      obtain ⟨i,h⟩ := cover x
      exact ⟨i,h,e i x h ▸ t⟩⟩

lemma disc_glue : Glue (Disc (Ω := Ω) (α := α)) := by
  intro ι _ p f g hp hf cover e a
  exact event_glue p (fun i x => f i x = a) _ hp (fun i => hf i a) cover
    fun i x h => by rw [e i x h]

lemma meas_glue [MeasurableSpace α] : Glue (Measurable (α := Ω) (β := α)) := by
  intro ι _ p f g hp hf cover e A hA
  exact event_glue p (fun i x => f i x ∈ A) (fun x => g x ∈ A) hp
    (fun i => hf i hA) cover fun i x h => by rw [e i x h]

lemma Glue.split {M : (Ω → β) → Prop} (G : Glue M) {p : Ω → Prop} (h : Event p)
    {f g t : Ω → β} (a : M f) (b : M g) (e : ∀ x, p x → t x = f x)
    (d : ∀ x, ¬p x → t x = g x) : M t := by
  refine G (fun i : Bool => if i then p else fun x => ¬p x) (fun i => if i then f else g)
    t (by rintro (_|_); exact h.neg; exact h) (by rintro (_|_); exact b; exact a) ?_ ?_
  · intro x; by_cases hx : p x
    · exact ⟨true,hx⟩
    exact ⟨false,hx⟩
  rintro (_|_)
  · exact d
  exact e

lemma Glue.bind {M : (Ω → β) → Prop} (G : Glue M) [Countable α] {f : Ω → α}
    (d : Disc f) {g : Ω → α → β} (h : ∀ a, M fun x => g x a) : M fun x => g x (f x) :=
  G (fun i x => f x = i) (fun i x => g x i) _ d h (fun x => ⟨_,rfl⟩) fun i x hi => by rw [hi]

namespace Disc
variable {f : Ω → α} {g : Ω → β}

lemma const (a : α) : Disc (fun _ : Ω => a) := fun _ => Event.const _
lemma of_meas [MeasurableSpace α] [MeasurableSingletonClass α] (m : Measurable f) : Disc f :=
  fun a => m (measurableSet_singleton a)
lemma meas [Countable α] [MeasurableSpace α] (h : Disc f) : Measurable f :=
  meas_glue.bind (g := fun _ i => i) h fun _ => measurable_const
lemma map [Countable α] (h : Disc f) (t : α → β) : Disc fun x => t (f x) :=
  disc_glue.bind (g := fun _ i => t i) h fun _ => const _
lemma pair (h : Disc f) (k : Disc g) : Disc (fun x => (f x,g x)) := by
  rintro ⟨a,b⟩
  exact ((h a).and (k b)).cong fun _ => by simp
lemma pi [Countable ι] {t : Ω → ι → α} (h : ∀ i, Disc fun x => t x i) : Disc t := by
  intro g
  exact (Event.all (p := fun x i => t x i = g i) fun i => h i _).cong fun _ => funext_iff.symm
lemma eq [Countable α] {t : Ω → α} (h : Disc f) (k : Disc t) : Event fun x => f x = t x :=
  event_glue.bind (g := fun x a => f x = a) k h
lemma test [Countable α] (h : Disc f) (P : α → Prop) : Event fun x => P (f x) :=
  event_glue.bind (g := fun _ a => P a) h fun _ => Event.const _

end Disc

inductive Family (M : (Ω → α) → Prop) : (Ω → Finset α) → Prop
  | empty : Family M (fun _ => ∅)
  | insert {f s} : M f → Family M s → Family M (fun x => insert (f x) (s x))
  | glue {ι : Type} [Countable ι] (p : ι → Ω → Prop) (f : ι → Ω → Finset α) (g : Ω → Finset α) :
      (∀ i, Event (p i)) → (∀ i, Family M (f i)) → (∀ x, ∃ i, p i x) →
      (∀ i x, p i x → g x = f i x) → Family M g

namespace Family
variable {M : (Ω → α) → Prop} {N : (Ω → β) → Prop} {s t : Ω → Finset α}
lemma stable : Glue (Family M) := fun p f g => Family.glue p f g

lemma eliminate (hs : Family M s) {N : (Ω → β) → Prop} (G : Glue N)
    {F : Ω → Finset α → β} (a : N fun x => F x ∅)
    (b : ∀ f t, M f → Family M t → (N fun x => F x (t x)) → N fun x => F x (Insert.insert (f x) (t x))) :
    N fun x => F x (s x) := by
  induction hs with
  | empty => exact a
  | insert h k ih => exact b _ _ h k ih
  | glue p f g hp _ c e ih =>
    exact G p (fun i x => F x (f i x)) _ hp ih c fun i x h => by rw [e i x h]

lemma union (h : Family M s) (k : Family M t) : Family M fun x => s x ∪ t x := by
  apply h.eliminate (F := fun x a => a ∪ t x) stable
  · simpa using k
  intro f t' hf _ ih
  simpa only [Finset.insert_union] using Family.insert hf ih

lemma biUnion (h : Family M s) {F : Ω → α → Finset β}
    (a : ∀ f, M f → Family N fun x => F x (f x)) :
    Family N fun x => (s x).biUnion (F x) := by
  apply h.eliminate (F := fun x A => A.biUnion (F x)) stable
  · simpa using (Family.empty (M := N))
  intro f t hf _ ih
  simp only [Finset.biUnion_insert]
  exact (a f hf).union ih

lemma image (h : Family M s) {F : Ω → α → β} (a : ∀ f, M f → N fun x => F x (f x)) :
    Family N fun x => (s x).image (F x) := by
  apply h.eliminate (F := fun x A => A.image (F x)) stable
  · simpa using (Family.empty (M := N))
  intro f t hf _ ih
  simp only [Finset.image_insert]
  exact Family.insert (a f hf) ih

lemma filter (h : Family M s) {P : Ω → α → Prop} [∀ x, DecidablePred (P x)]
    (a : ∀ f, M f → Event fun x => P x (f x)) :
    Family M fun x => (s x).filter (P x) := by
  apply h.eliminate (F := fun x A => A.filter (P x)) stable
  · simpa using (Family.empty (M := M))
  intro f t hf _ ih
  exact stable.split (a f hf) (Family.insert hf ih) ih
    (fun x e => by simp [Finset.filter_insert,e]) (fun x e => by simp [Finset.filter_insert,e])

lemma ex (h : Family M s) {P : Ω → α → Prop}
    (a : ∀ f, M f → Event fun x => P x (f x)) : Event fun x => ∃ i ∈ s x, P x i := by
  apply h.eliminate (F := fun x A => ∃ i ∈ A, P x i) event_glue
  · simp; exact Event.const _
  intro f t hf _ ih
  convert (a f hf).or ih using 1
  ext x; simp

lemma all (h : Family M s) {P : Ω → α → Prop}
    (a : ∀ f, M f → Event fun x => P x (f x)) : Event fun x => ∀ i ∈ s x, P x i := by
  simpa only [not_exists,not_and,not_not] using (h.ex (P := fun x i => ¬P x i)
    fun f hf => (a f hf).neg).neg

lemma nonempty (h : Family M s) : Event fun x => (s x).Nonempty := by
  simpa [Finset.Nonempty] using h.ex (P := fun _ _ => True) fun _ _ => Event.const _

lemma of_disc [Countable α] (h : Disc s) : Family Disc s := by
  apply stable.bind (g := fun _ x => x) h
  intro A
  induction A using Finset.induction_on with
  | empty => exact .empty
  | insert i A _ ih => exact .insert (Disc.const _) ih

lemma discrete [Countable α] (h : Family Disc s) : Disc s := by
  apply h.eliminate (F := fun _ x => x) disc_glue (Disc.const _)
  intro f t hf _ ih
  exact (hf.pair ih).map (fun a => Insert.insert a.1 a.2)

abbrev Compares (M : (Ω → α) → Prop) := ∀ (f g : Ω → α), M f → M g → Event (fun x => f x = g x)
lemma mem (h : Family M s) (e : Compares M) {f} (hf : M f) : Event fun x => f x ∈ s x := by
  simpa using h.ex (P := fun x i => i = f x) (fun g hg => e g f hg hf)

lemma eq (h : Family M s) (k : Family M t) (e : Compares M) : Event fun x => s x = t x :=
  ((h.all (P := fun x i => i ∈ t x) fun _ => k.mem e).and
    (k.all (P := fun x i => i ∈ s x) fun _ => h.mem e)).cong fun _ =>
      ⟨fun t => Finset.Subset.antisymm (fun _ => t.1 _) (fun _ => t.2 _),by rintro u; simp [u]⟩

lemma card (h : Family M s) (e : Compares M) : Disc (fun x => (s x).card) := by
  apply h.eliminate (F := fun _ A => A.card) disc_glue (Disc.const _)
  intro f t hf ht ih
  exact disc_glue.split (ht.mem e hf) ih (ih.map Nat.succ)
    (fun x m => by rw [Finset.insert_eq_of_mem m]) (fun _ m => Finset.card_insert_of_notMem m)

end Family
end Orient.Rec.Fibre
