import Order.CountLayout
import Orient.Rec.Fibre.WordEvents

/-! The exact signature on the part of the alphabet where no regular
leaf supplies a candidate. Vacant regular leaves are allowed. -/
noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q : Cell} {γ : ℝ}

private lemma small_entry (hx : r.admissible j p X) {v : Lattice} {x : Plane}
    (s : side (r.a.M j) Q < Code.threshold r.a)
    (m : (v,x) ∈ candidates r j p X Q) :
    addr p (p.wrap x) Q.1 = Q ∧ x = liftAt p (ctr p Q) (p.wrap x) ∧
      Code.round (prec r.a) (x-ctr p Q) = v := by
  unfold candidates at m
  dsimp only at m
  rw [ite_eq_left s] at m
  obtain ⟨z,h,e⟩ := Finset.mem_image.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨u,idx⟩ := Finset.mem_filter.mp h
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp u
  have a := (addr_idx (p.wrap_spec _).1 Q.1).symm.trans idx
  refine ⟨Prod.ext rfl (Prod.ext (Int.ofNat_inj.mp (Prod.mk.inj a).1)
    (Int.ofNat_inj.mp (Prod.mk.inj a).2)),?_,rfl⟩
  rw [(lift_spec hx hw _).1]

private lemma small_all (empty : occupied r j p X = ∅)
    (m : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X)) {v x}
    (h : (v,x) ∈ candidates r j p X Q) : side (r.a.M j) Q < Code.threshold r.a := by
  by_contra! ge
  have t : Q ∈ occupied r j p X := Finset.mem_filter.mpr ⟨m,ge,(v,x),h⟩
  simp [empty] at t

private lemma same_small_label (hx : r.admissible j p X) (empty : occupied r j p X = ∅)
    {a b : ℕ} {x y : Plane} (ma : (a,x) ∈ entries r j p X)
    (mb : (b,y) ∈ entries r j p X) (wrap : p.wrap x = p.wrap y) : a = b := by
  obtain ⟨Q,q,t⟩ := Finset.mem_biUnion.mp ma
  obtain ⟨B,u,w⟩ := Finset.mem_biUnion.mp mb
  obtain ⟨⟨i,x⟩,hi,e⟩ := Finset.mem_image.mp t
  obtain ⟨⟨k,y⟩,hk,f⟩ := Finset.mem_image.mp w
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  have a := small_all empty q hi
  have b := small_all empty u hk
  obtain ⟨d,z,m⟩ := small_entry hx a hi
  obtain ⟨d',z',m'⟩ := small_entry hx b hk
  have qb : Q = B := by rw [wrap,small_level q u a b] at d; exact d.symm.trans d'
  subst B
  rw [wrap,← z'] at z
  subst y
  rw [← m,← m']

theorem small_labels (hx : r.admissible j p X) (ok : AtlasOK r j p X)
    (empty : occupied r j p X = ∅) :
    labelSet r j p X = (dots r j p X).image fun z => (Encodable.encode z,Encodable.encode z) := by
  have first_eq {i x} (m : (i,x) ∈ entries r j p X) :
      first p (entries r j p X) (p.wrap x) = i := by
    obtain ⟨y,my,e⟩ := first_spec ok.1 (entry_mem ok m)
    exact same_small_label hx empty my m e
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a,x⟩,h,rfl⟩ := Finset.mem_image.mp hz
    have e := first_eq h
    obtain ⟨Q,q,t⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨i,x⟩,m,b⟩ := Finset.mem_image.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    exact Finset.mem_image.mpr ⟨(Q,i),Finset.mem_biUnion.mpr ⟨Q,
      Finset.mem_filter.mpr ⟨q,small_all empty q m⟩,Finset.mem_image_of_mem _ m⟩,
      Prod.ext rfl e.symm⟩
  intro hz
  obtain ⟨⟨Q,i⟩,h,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨B,m,t⟩ := Finset.mem_biUnion.mp h
  obtain ⟨⟨v,x⟩,a,e⟩ := Finset.mem_image.mp t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have w := entry_candidate.mpr ⟨(Finset.mem_filter.mp m).1,a⟩
  exact Finset.mem_image.mpr ⟨_,w,Prod.ext rfl (first_eq w)⟩

def outline (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (pinLayout r j p X,marks r j p X)

def fineBins (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :=
  (occupied r j p X).image fun Q => (Q,bin (γ/side (r.a.M j) Q) (fine r j p X Q))

def extraData (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :=
  (labelSet r j p X,fineBins r γ j p X)

lemma signature_of_data (h : outline r j p X = outline r j p Y)
    (d : extraData r γ j p X = extraData r γ j p Y) :
    signature r γ j p X = signature r γ j p Y := by
  have lay := (Prod.mk.inj (Prod.mk.inj h).1).1
  have tree := (Prod.mk.inj lay).1
  have pr := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj lay).2).2).2).2).2
  let put := fun (Z : Cloud) (t : Cell × Lattice × Lattice) =>
    (t.1,prediction r j p t.1 Z,t.2)
  have ep : put X = put Y := by
    funext t; exact Prod.ext rfl (Prod.ext (congrFun pr t.1) rfl)
  have e (Z : Cloud) : signature r γ j p Z = Encodable.encode
      (treeData r j p Z,marks r j p Z,labelSet r j p Z,(fineBins r γ j p Z).image (put Z)) := by
    unfold fineBins
    rw [Finset.image_image]
    rfl
  rw [e,e,tree,(Prod.mk.inj h).2,(Prod.mk.inj d).1,(Prod.mk.inj d).2,ep]

lemma small_signature (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (ox : AtlasOK r j p X) (oy : AtlasOK r j p Y) (empty : occupied r j p X = ∅)
    (h : outline r j p X = outline r j p Y) :
    signature r γ j p X = signature r γ j p Y := by
  have lay := (Prod.mk.inj (Prod.mk.inj h).1).1
  have tail := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj lay).2).2).2
  have e : occupied r j p Y = ∅ := (Prod.mk.inj tail).1.symm.trans empty
  have dotsEq := (Prod.mk.inj (Prod.mk.inj tail).2).1
  apply signature_of_data h
  rw [extraData,extraData,small_labels hx ox empty,small_labels hy oy e,dotsEq]
  simp [fineBins,empty,e]

end Orient.Rec.Fibre
