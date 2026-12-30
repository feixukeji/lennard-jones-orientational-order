import Orient.Rec.Hierarchy

/-! The auxiliary data shared by a sample and every realization in
its fibre, including the failed-star set used to choose the nets. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Concrete.Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud}

def details (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) :=
  (first p (entries r j p X) x,decide (x ∈ failures r j p X),
    ((selections r j p X).filter (·.1 = x)).image fun y => (y.2,witness r j p X x y.2))

def leafData (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  (prediction r j p Q X,bin (γ/side (r.a.M j) Q) (fine r j p X Q))

lemma equal_leafData (h : signature r γ j p X = signature r γ j p Y) {Q}
    (hq : Q ∈ occupied r j p X) :
    Q ∈ occupied r j p Y ∧ leafData r γ j p X Q = leafData r γ j p Y Q := by
  let f := fun Z Q => (Q,leafData r γ j p Z Q)
  have e : (occupied r j p X).image (f X) = (occupied r j p Y).image (f Y) :=
    congrArg (fun x => x.2.2.2) (Encodable.encode_injective h)
  have t := Finset.mem_image_of_mem (f X) hq
  rw [e] at t
  obtain ⟨T,m,t⟩ := Finset.mem_image.mp t
  have : T = Q := congrArg Prod.fst t
  subst T
  exact ⟨m,congrArg Prod.snd t.symm⟩

lemma equal_details (h : signature r γ j p X = signature r γ j p Y)
    (hk : fixed r j p X = fixed r j p Y) {x} (hx : x ∈ fixed r j p X) :
    details r j p X x = details r j p Y x := by
  let m (K : Finset Plane) (Z : Cloud) (i : Fin K.card) :=
    (i.val,details r j p Z (pin p (r.a.M j) K i))
  let F := fun K Z => Finset.univ.image (m K Z)
  have e : F (fixed r j p X) X = F (fixed r j p Y) Y :=
    congrArg (fun z => z.2.1) (Encodable.encode_injective h)
  rw [← hk] at e
  rw [← pins p (r.a.M j) (fixed r j p X)] at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have t : m (fixed r j p X) X i ∈ F (fixed r j p X) Y := by
    rw [← e]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨l,_,eq⟩ := Finset.mem_image.mp t
  have : l = i := Fin.ext (congrArg Prod.fst eq)
  subst l
  exact congrArg Prod.snd eq.symm

lemma equal_witness (h : signature r γ j p X = signature r γ j p Y)
    (hk : fixed r j p X = fixed r j p Y) {x k} (hx : (x,k) ∈ selections r j p X) :
    witness r j p X x k = witness r j p Y x k := by
  have e := equal_details h hk (x := x) (selected_fixed hx)
  have m : (k,witness r j p X x k) ∈ (details r j p X x).2.2 :=
    Finset.mem_image_of_mem (fun y : Plane × ℕ => (y.2,witness r j p X x y.2))
      (show (x,k) ∈ (selections r j p X).filter (·.1 = x) from Finset.mem_filter.mpr ⟨hx,rfl⟩)
  rw [e] at m
  obtain ⟨y,_,eq⟩ := Finset.mem_image.mp m
  obtain ⟨es,ew⟩ := Prod.mk.inj eq
  exact ew.symm.trans (congrArg (witness r j p Y x) es)

lemma failures_subset (hx : r.admissible j p X) : failures r j p X ⊆ fixed r j p X := by
  intro x h
  have ht := h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  have l := spacing_pos hx
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1,_,ht,by rw [p.sep_self]; positivity⟩)

theorem equal_active (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (h : word r γ j p X = word r γ j p Y) (hk : fixed r j p X = fixed r j p Y) :
    failures r j p X = failures r j p Y ∧ selections r j p X = selections r j p Y ∧
    Rec.active r j p X = Rec.active r j p Y := by
  have hs := (word_decode hx hy (show word r γ j p X <+: word r γ j p Y from
    ⟨[],by simpa using h⟩)).2.2
  have t : failures r j p X = failures r j p Y := by
    ext x
    by_cases e : x ∈ fixed r j p X
    · have m : decide (x ∈ failures r j p X) = decide (x ∈ failures r j p Y) :=
        congrArg (fun z => z.2.1) (equal_details hs hk e)
      simpa using m
    have f : x ∉ fixed r j p Y := hk ▸ e
    exact iff_of_false (fun a => e (failures_subset hx a)) (fun a => f (failures_subset hy a))
  have m : marks r j p X = marks r j p Y :=
    congrArg (fun z => z.2.1) (Encodable.encode_injective hs)
  have u : selections r j p X = selections r j p Y := by
    ext ⟨x,k⟩
    rw [marks_select,marks_select,m,hk]
  exact ⟨t,u,by funext i; rw [Rec.active,Rec.active,t,u]⟩

end Orient.Concrete.Code
