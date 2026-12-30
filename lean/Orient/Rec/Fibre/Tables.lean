import Orient.Rec.Fibre.FiniteChoice

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω α β : Type} [MeasurableSpace Ω]

def tableAt (A : Finset (ℕ × α)) (i : ℕ) (a : α) :=
  if h : ∃ b, (i,b) ∈ A then h.choose else a

lemma table_graph {D : Set Plane} {f : Plane → ℕ} (h : InjOn f D)
    {A : Finset (ℕ × α)} {v : Plane → α} (e : (A : Set _) = (fun y => (f y,v y)) '' D)
    (a : α) : EqOn (fun y => tableAt A (f y) a) v D := by
  intro x hx
  have u : ∃ b, (f x,b) ∈ A :=
    ⟨v x,show (f x,v x) ∈ (A : Set (ℕ × α)) by rw [e]; exact mem_image_of_mem _ hx⟩
  have t : (f x,u.choose) ∈ (A : Set _) := u.choose_spec
  rw [e] at t
  obtain ⟨y,hy,t⟩ := t
  obtain ⟨a',b⟩ := Prod.mk.inj t
  dsimp only
  rw [tableAt,dite_eq_left u,← b,h hy hx a']

def placeRank {β : Type} [LinearOrder β] (K : Plane → β) (D : Set Plane) (x : Plane) :=
  {y ∈ D | K y < K x}.ncard

lemma rank_inj {β : Type} [LinearOrder β] {K : Plane → β} (h : Function.Injective K)
    {D : Set Plane} (f : D.Finite) : InjOn (placeRank K D) D := by
  have m {x y} (hx : x ∈ D) (e : K x < K y) : placeRank K D x < placeRank K D y := by
    apply Set.ncard_lt_ncard
    · refine ⟨fun z a => ⟨a.1,a.2.trans e⟩,fun t => ?_⟩
      exact lt_irrefl _ (t (show x ∈ {z ∈ D | K z < K y} from ⟨hx,e⟩)).2
    exact f.subset fun _ a => a.1
  intro x hx y hy e
  rcases lt_trichotomy (K x) (K y) with a|a|a
  · exact ((m hx a).ne e).elim
  · exact h a
  exact ((m hy a).ne e.symm).elim

structure Sites (S : Ω → Set Plane) : Prop where
  fin : ∀ u, (S u).Finite
  fam : Family Measurable fun u => (fin u).toFinset

namespace Sites
variable {S : Ω → Set Plane} (s : Sites S)
include s

lemma all {P : Ω → Plane → Prop} (h : ∀ f, Measurable f → Event fun u => P u (f u)) :
    Event fun u => ∀ i ∈ S u, P u i := by
  simpa only [Set.Finite.mem_toFinset] using s.fam.all (P := P) h

lemma ex {P : Ω → Plane → Prop} (h : ∀ f, Measurable f → Event fun u => P u (f u)) :
    Event fun u => ∃ i ∈ S u, P u i := by
  simpa only [Set.Finite.mem_toFinset] using s.fam.ex (P := P) h

lemma mem {f : Ω → Plane} (m : Measurable f) : Event fun u => f u ∈ S u := by
  simpa only [Set.Finite.mem_toFinset] using s.fam.mem eqM m

lemma rankM [LinearOrder β] {K : Plane → β}
    (h : ∀ f g : Ω → Plane, Measurable f → Measurable g → Event fun u => K (f u) < K (g u))
    {f : Ω → Plane} (m : Measurable f) : Disc fun u => placeRank K (S u) (f u) := by
  have e (u) : placeRank K (S u) (f u) = (((s.fin u).toFinset).filter (fun x => K x < K (f u))).card := by
    rw [← Set.ncard_coe_finset]
    simp [placeRank]
  simp_rw [e]
  exact (s.fam.filter fun g mg => h _ _ mg m).card eqM

lemma exists_map {P : Ω → (Plane → Lattice) → Prop}
    (e : ∀ u v w, EqOn v w (S u) → P u v → P u w)
    (m : ∀ v : Ω → Plane → Lattice, (∀ f, Measurable f → Disc fun u => v u (f u)) →
      Event fun u => P u (v u)) : Event fun u => ∃ v, P u v := by
  let v := fun (A : Finset (ℕ × Lattice)) u x => tableAt A (placeRank key (S u) x) 0
  have t : Event fun u => ∃ A, P u (v A u) := Event.ex fun A =>
    m (v A) (fun _ mf => (s.rankM (K := key) (fun _ _ => key_lt) mf).map (fun i => tableAt A i 0))
  apply t.cong
  intro u
  constructor
  · exact fun ⟨_,a⟩ => ⟨_,a⟩
  rintro ⟨g,hg⟩
  let A := (s.fin u).image fun y => (placeRank key (S u) y,g y)
  exact ⟨A.toFinset,e u g _ (table_graph (rank_inj key_injective (s.fin u))
    A.coe_toFinset 0).symm hg⟩

end Sites

lemma findM {P : Ω → ℕ → Prop} (h : ∀ n, Event fun x => P x n)
    {t : Ω → α} {g : ℕ → α} {d : α}
    (a : ∀ u (e : ∃ n, P u n), t u = g (Nat.find e))
    (b : ∀ u, (¬∃ n, P u n) → t u = d) : Disc t := by
  let ok (i : Option ℕ) (u : Ω) := match i with
    | some n => P u n ∧ ∀ m, m < n → ¬P u m
    | none => ¬∃ n, P u n
  have m : ∀ i, Event (ok i)
    | none => (Event.ex h).neg
    | some i => (h i).and (Event.all fun j => (Event.const _).imp (h j).neg)
  refine disc_glue ok (fun i _ => (i.map g).getD d) _ m (fun _ => Disc.const _) ?_ ?_
  · intro u
    by_cases e : ∃ n, P u n
    · exact ⟨some (Nat.find e),Nat.find_spec e,fun _ => Nat.find_min e⟩
    exact ⟨none,e⟩
  rintro (_|i) u hu
  · exact b _ hu
  change P u i ∧ _ at hu
  have e : ∃ n, P u n := ⟨i,hu.1⟩
  rw [a u e,show Nat.find e = i from le_antisymm (Nat.find_min' e hu.1)
    (le_of_not_gt fun t => hu.2 _ t (Nat.find_spec e))]
  rfl

end Orient.Rec.Fibre
