import Orient.Rec.Fibre.WordEvents
import Orient.Rec.Fibre.Track

noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def extend {k} (f : Fin k → Plane) (i : ℕ) := if h : i < k then f ⟨i,h⟩ else 0

lemma extendM {Ω : Type} [MeasurableSpace Ω] {k : ℕ} {f : Ω → Fin k → Plane}
    (m : ∀ i, Measurable fun u => f u i) (i : ℕ) :
    Measurable fun u => extend (f u) i := by
  by_cases e : i < k
  · simp only [extend,dite_eq_left e]; exact m _
  simp only [extend,dite_eq_right e]; exact measurable_const

lemma record_eq (a b : Record) : a = b ↔ a.word = b.word ∧ a.K = b.K ∧ a.fixed = b.fixed ∧
    a.free = b.free ∧ (∀ i, extend a.pin i = extend b.pin i) ∧
    (∀ i, extend a.lift i = extend b.lift i) ∧ a.selected = b.selected := by
  constructor
  · rintro rfl; simp
  cases a with | mk w K k m pin lift sel =>
  cases b with | mk w' K' k' m' pin' lift' sel' =>
  dsimp only
  rintro ⟨rfl,rfl,rfl,rfl,p,l,rfl⟩
  have e {n} (a b : Fin n → Plane) (h : ∀ i, extend a i = extend b i) : a = b := by
    funext i
    simpa [extend,i.isLt] using h i.val
  rw [e _ _ p,e _ _ l]

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {r : Run} {j : ℕ} {p : Period}
  {X : Ω → Cloud}
namespace Labelled
variable (h : Labelled r j p X ι)
include h

lemma lookupM (i : ℕ) : Measurable fun u => lookup (entries r j p (X u)) i := by
  refine h.entriesM.pick (F := fun _ a => a.2) meas_glue (fun _ m => m.2)
    (measurable_const (a := 0)) (P := fun _ a => a.1 = i) (fun _ m => m.1 i) ?_ ?_
  · rintro u ⟨a,y⟩ m e
    change a = i at e
    subst a
    have t : ∃ y, (i,y) ∈ entries r j p (X u) := ⟨_,m⟩
    rw [lookup,dite_eq_left t]
    exact (h.ok u).2 _ _ _ t.choose_spec m
  intro u e
  rw [lookup,dite_eq_right]
  exact fun ⟨y,m⟩ => e ⟨(i,y),m,rfl⟩

lemma freeM : Disc fun u => freeSet r j p (X u) := by
  unfold freeSet
  exact ((h.pointsM.sdiff h.fixedM eqM).img fun _ m => h.firstM m).discrete

lemma liftM (γ : ℝ) (i : ℕ) :
    Measurable fun u => extend (encode r γ j p (X u)).lift i := by
  let f (u : Ω) (J : Finset ℕ) := extend (fun m : Fin J.card =>
    lookup (entries r j p (X u)) (J.orderEmbOfFin rfl m)) i
  exact meas_glue.bind (g := f) h.freeM fun J =>
    extendM (f := fun u m => lookup (entries r j p (X u)) (J.orderEmbOfFin rfl m))
      (fun _ => h.lookupM _) i

lemma recordM (γ : ℝ) (w : List Bool) {k m : ℕ} {a : Ω → Fin k → Plane} {b : Ω → Fin m → Plane}
    (ma : ∀ i, Measurable fun u => a u i) (mb : ∀ i, Measurable fun u => b u i)
    (tags : Finset (Fin k × ℕ)) :
    Event fun u => encode r γ j p (X u) =
      ⟨w,Finset.univ.image (a u),k,m,a u,b u,tags.image fun t => (a u t.1,t.2)⟩ := by
  have t : Family Measurable fun u => Finset.univ.image (a u) :=
    (Family.of_disc (Disc.const _)).img (F := a) fun _ d => meas_glue.bind d ma
  let g := fun u (t : Fin k × ℕ) => (a u t.1,t.2)
  have e : Family TagM fun u => tags.image (g u) :=
    (Family.of_disc (Disc.const tags)).img (F := g) fun _ d =>
      tagGlue.bind (g := g) d fun i => ⟨ma _,Disc.const _⟩
  simp_rw [record_eq]
  exact (h.wordM γ w).and ((h.fixedM.eq t eqM).and (((h.fixedM.card eqM) k).and
    (((h.freeM.map Finset.card) m).and ((Event.all fun i =>
      eqM _ _ (pinM h.fixedM p (r.a.M j) i) (extendM ma i)).and
        ((Event.all fun i => eqM _ _ (h.liftM γ i) (extendM mb i)).and
          (h.selectionsM.eq e tagEq))))))

end Labelled

def cloud {n : ℕ} (σ : Fin n → Bits) (x : Fin n → Plane) : Cloud :=
  Finset.univ.image fun i => (x i,σ i)

def sector (R : Ready r j) (p : Period) {n : ℕ} (σ : Fin n → Bits) {f : Ω → Fin n → Plane}
    (m : ∀ i, Measurable fun u => f u i) :
    Sector r j p (fun u => cloud σ (f u)) (Fin n × Lattice) := by
  let g := fun u i => (f u i,σ i)
  exact ⟨R,(Family.of_disc (Disc.const _)).img (F := g) fun _ d =>
    tagGlue.bind (g := g) d fun i => ⟨m i,Disc.const _⟩,Probes.numbered p σ m⟩

lemma restrict_event {P Q : Ω → Prop} (m : Event P)
    (n : Event fun x : {x // P x} => Q x.val) : Event fun x => P x ∧ Q x := by
  have t := (MeasurableEmbedding.subtype_coe (show MeasurableSet {x | P x} from m)).measurableSet_image' n
  unfold Event
  convert t using 1
  ext x
  simp [and_comm]

theorem pieces (R : Ready r j) {B : Book} (eq : B.encode = encode r)
    (pr : ∀ X, r.admissible j p X → Predictions r j p X)
    (ok : ∀ X, r.admissible j p X → AtlasOK r j p X) (γ : ℝ) :
    B.measurablePieces r γ j p := by
  intro n k m σ w a b v tags
  have g := sector R p σ (f := id) (fun i => measurable_pi_apply i)
  rw [eq]
  change Event _
  apply Event.and ((g.fam.card tagEq) n)
  apply restrict_event g.adm
  let A := {x : Fin n → Plane // r.admissible j p (cloud σ x)}
  have h : Labelled r j p (fun u : A => cloud σ u.val) (Fin n × Lattice) :=
    ⟨sector R p σ (f := fun u : A => u.val) (fun i => (measurable_pi_apply i).comp
      measurable_subtype_coe),fun u => u.property,fun u => pr _ u.property,fun u => ok _ u.property⟩
  exact h.recordM γ w (a := fun u => u.val ∘ a)
    (b := fun u i => u.val (b i)+p.shift (v i)) (fun _ => (measurable_pi_apply _).comp
      measurable_subtype_coe) (fun _ => ((measurable_pi_apply _).comp measurable_subtype_coe).add
        measurable_const) tags

theorem measurable (charts : Charts) : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p, B.measurablePieces r γ j p := by
  intro w
  filter_upwards [interior charts w,predictions w,atlas_ok w] with a m pr ax
  intro _ v _ U _ j sp γ p
  let r := run a U
  have R : Ready r j := ⟨v,sp,m,rfl,rfl⟩
  exact pieces R rfl (pr v r rfl j p) (ax v r rfl j p) γ

end Orient.Rec.Fibre
