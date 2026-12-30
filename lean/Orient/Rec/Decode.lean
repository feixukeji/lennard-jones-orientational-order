import Orient.Rec.Select
import Orient.Rec.Prefix
import Orient.Rec.Packing

/-! Decoding with exact fixed positions. Coverage and uniqueness within
each candidate label are the only geometric inputs to this step. -/
noncomputable section
open LJ Set Orient.Rec
open scoped Classical
namespace Orient.Concrete.Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud}

def Covers (p : Period) (A : Finset (ℕ × Plane)) (S : Finset Plane) :=
  A.image (fun a => p.wrap a.2) = S

def UniqueLift (A : Finset (ℕ × Plane)) :=
  ∀ i x y, (i,x) ∈ A → (i,y) ∈ A → x = y

def AtlasOK (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  Covers p (entries r j p X) (X.image Prod.fst) ∧ UniqueLift (entries r j p X)

variable {A : Finset (ℕ × Plane)} {S : Finset Plane}

lemma first_spec (h : Covers p A S) {z} (hz : z ∈ S) :
    ∃ x, (first p A z,x) ∈ A ∧ p.wrap x = z := by
  rw [← show _ = S from h] at hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  let T := A.filter fun i => p.wrap i.2 = p.wrap a.2
  have ht : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have e : first p A (p.wrap a.2) ∈ T.image Prod.fst := by
    rw [first,dite_eq_left ht]
    exact Finset.min'_mem _ _
  obtain ⟨⟨i,x⟩,hi,he⟩ := Finset.mem_image.mp e
  rw [← he]
  exact ⟨x,Finset.mem_filter.mp hi⟩

lemma lookup_first (h : Covers p A S) (u : UniqueLift A) {z} (hz : z ∈ S) :
    p.wrap (lookup A (first p A z)) = z := by
  obtain ⟨x,hx,he⟩ := first_spec h hz
  have ht : ∃ x, (first p A z,x) ∈ A := ⟨x,hx⟩
  rw [lookup,dite_eq_left ht,u _ _ _ ht.choose_spec hx,he]

lemma first_inj (h : Covers p A S) (u : UniqueLift A) : InjOn (first p A) S := by
  intro x hx y hy e
  exact (lookup_first h u hx).symm.trans (by rw [e,lookup_first h u hy])

lemma decode_cloud (hx : r.admissible j p X) (hη : 0 < r.a.η) (ok : AtlasOK r j p X) :
    let b := encode r γ j p X
    b.fixed + b.free = X.card ∧ b.placed p b.lift = X.image (fun x => (x.1,∅)) := by
  let K := fixed r j p X
  let A := entries r j p X
  let S := X.image Prod.fst
  let J := (S \ K).image (first p A)
  have ss : K ⊆ S := fixed_subset
  have card : J.card = (S \ K).card :=
    Finset.card_image_of_injOn ((first_inj ok.1 ok.2).mono (by
      intro x hx; exact (Finset.mem_sdiff.mp hx).1))
  constructor
  · change K.card + J.card = X.card
    rw [card,add_comm,Finset.card_sdiff_add_card_eq_card ss]
    exact Finset.card_image_of_injOn (fst_inj hη hx.2.2.2.2)
  let tag := fun x : Plane => (x,(∅:Bits))
  have free : Finset.univ.image (fun i => tag (p.wrap (lookup A (J.orderEmbOfFin rfl i)))) =
      (S \ K).image tag := by
    change Finset.univ.image ((fun i => tag (p.wrap (lookup A i))) ∘ J.orderEmbOfFin rfl) = _
    rw [← Finset.image_image,order_image]
    unfold J
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => congrArg tag
      (lookup_first ok.1 ok.2 (Finset.mem_sdiff.mp hx).1)
  have pin_eq : Finset.univ.image (fun i => tag (p.wrap (pin p (r.a.M j) K i))) =
      K.image tag := by
    change Finset.univ.image (tag ∘ fun i => p.wrap (pin p (r.a.M j) K i)) = _
    rw [← Finset.image_image]
    exact congrArg (Finset.image tag) (encode_fixed (γ := γ) hx).2.2.1.symm
  change _ ∪ Finset.univ.image (fun i => tag (p.wrap (lookup A (J.orderEmbOfFin rfl i)))) = _
  rw [free]
  change Finset.univ.image (fun i => tag (p.wrap (pin p (r.a.M j) K i))) ∪ _ = _
  rw [pin_eq,← Finset.image_union,Finset.union_sdiff_of_subset ss]
  unfold S
  rw [Finset.image_image]
  rfl

def labelSet (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  let A := entries r j p X
  A.image fun i => (i.1,first p A (p.wrap i.2))

def marks (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  let K := fixed r j p X
  Finset.univ.image fun i : Fin K.card =>
    let x := pin p (r.a.M j) K i
    (i.val,first p (entries r j p X) x,decide (x ∈ failures r j p X),
      ((selections r j p X).filter (·.1 = x)).image fun y => (y.2,witness r j p X x y.2))

lemma free_labels (ok : AtlasOK r j p X) :
    ((X.image Prod.fst) \ fixed r j p X).image (first p (entries r j p X)) =
      (labelSet r j p X).image Prod.snd \ (marks r j p X).image (fun m => m.2.1) := by
  let K := fixed r j p X
  let A := entries r j p X
  have e : (marks r j p X).image (fun m => m.2.1) = K.image (first p A) := by
    rw [marks,Finset.image_image]
    change Finset.univ.image (first p A ∘ pin p (r.a.M j) K) = _
    rw [← Finset.image_image,pins]
  have f : (labelSet r j p X).image Prod.snd = (X.image Prod.fst).image (first p A) := by
    rw [labelSet,Finset.image_image,← show A.image (fun i => p.wrap i.2) = _ from ok.1,
      Finset.image_image]
    rfl
  rw [e,f]
  ext z
  simp only [Finset.mem_sdiff,Finset.mem_image]
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    refine ⟨⟨_,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    exact hk ((first_inj ok.1 ok.2 (fixed_subset hy) (Finset.mem_image.mpr hx) he) ▸ hy)
  rintro ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,fun t => h ⟨x,t,rfl⟩⟩,rfl⟩

lemma marks_select (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :
    (x,k) ∈ selections r j p X ↔ ∃ m ∈ marks r j p X, ∃ i : Fin (fixed r j p X).card,
      m.1 = i.val ∧ pin p (r.a.M j) (fixed r j p X) i = x ∧
        k ∈ m.2.2.2.image Prod.fst := by
  constructor
  · intro h
    have ht : x ∈ fixed r j p X := selected_fixed h
    rw [← pins p (r.a.M j) (fixed r j p X)] at ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨_,Finset.mem_image_of_mem _ hi,i,rfl,rfl,?_⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h,rfl⟩),rfl⟩
  rintro ⟨m,hm,i,he,rfl,hk⟩
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hm
  have : l = i := Fin.ext he
  subst l
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨⟨y,t⟩,hy,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hy,e⟩ := Finset.mem_filter.mp hy
  change y = _ at e
  subst y
  exact hy

set_option maxHeartbeats 600000 in
theorem decode (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (ox : AtlasOK r j p X) (oy : AtlasOK r j p Y)
    (h : word r γ j p X <+: word r γ j p Y) :
    word r γ j p X = word r γ j p Y ∧
    (∀ i ≤ Nat.clog 2 (r.a.M j), (fixed r j p X).image (Record.cellIndex p (2^i)) =
      (fixed r j p Y).image (Record.cellIndex p (2^i))) ∧
    (fixed r j p X = fixed r j p Y →
      (encode r γ j p X).withoutLift = (encode r γ j p Y).withoutLift) := by
  obtain ⟨hw,_,hs⟩ := word_decode hx hy h
  refine ⟨hw,tree_decode hs,fun hk => ?_⟩
  have e := Encodable.encode_injective hs
  have hm : marks r j p X = marks r j p Y := congrArg (fun z => z.2.1) e
  have hl : labelSet r j p X = labelSet r j p Y := congrArg (fun z => z.2.2.1) e
  have sel : selections r j p X = selections r j p Y := by
    ext ⟨x,k⟩
    rw [marks_select,marks_select,hm,hk]
  have jf := free_labels ox
  rw [hm,hl,← free_labels oy] at jf
  let mk := fun (w : List Bool) (K : Finset Plane) (J : Finset ℕ) (s : Finset (Plane × ℕ)) =>
    (⟨w,K,K.card,J.card,pin p (r.a.M j) K,0,s⟩ : Record)
  let labels := fun Z : Cloud => (Z.image Prod.fst \ fixed r j p Z).image (first p (entries r j p Z))
  change mk (word r γ j p X) (fixed r j p X) (labels X) (selections r j p X) =
    mk (word r γ j p Y) (fixed r j p Y) (labels Y) (selections r j p Y)
  rw [hw,hk,show labels X = labels Y from jf,sel]

end Orient.Concrete.Code
