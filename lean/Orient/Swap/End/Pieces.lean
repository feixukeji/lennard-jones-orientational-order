import Orient.Swap.Loc.Ends
import Orient.Swap.Loc.Clear
import Orient.Swap.Loc.SplitEnergy
import Orient.Design.Timing

/-! Five disjoint subclouds of a seam.  The moving pieces are first
formed in the fitted lift, so only the last piece needs a choice of period. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.End

def bandSet (R : ℕ) (P : ℕ → Prop) := (Concrete.square (100*R)).filter fun v => P (rad v)
def inner (R : ℕ) := bandSet R fun n => R ≤ n ∧ n < 2*R
def body (R : ℕ) := bandSet R fun n => 2*R ≤ n ∧ 2*n < 9*R
def outer (R : ℕ) := bandSet R fun n => 9*R ≤ 2*n ∧ n < 5*R
def centreSet (R : ℕ) (o : Bool) := bandSet R fun n => o = false ∧ n < R
def beyond (R : ℕ) (t : Bool) := bandSet R fun n => t = true ∧ 5*R ≤ n

def sites (Y : Patch) (V : Finset Lattice) : Cloud := V.image fun v => (Y v,∅)
def down (p : Period) := Run.move p id
def last (ν : Channel) (R : ℕ) (b : Period) (Y : Patch) (t : Bool) :=
  down b (sites Y (beyond R t)) ∪ (if t then ∅ else ν.2.1)

structure Parts where
  D : Cloud
  I : Cloud
  M : Cloud
  O : Cloud
  F : Cloud

namespace Parts
variable (s : Parts)
def whole := s.D ∪ (s.I ∪ (s.M ∪ (s.O ∪ s.F)))
def base := s.D ∪ ((s.I ∪ s.M) ∪ s.O)
def ann := (s.I ∪ s.M) ∪ s.O
def apart := Disjoint s.D (s.I ∪ (s.M ∪ (s.O ∪ s.F))) ∧
  Disjoint s.I (s.M ∪ (s.O ∪ s.F)) ∧ Disjoint s.M (s.O ∪ s.F) ∧ Disjoint s.O s.F
lemma base_union : s.base ∪ s.F = s.whole := by simp only [base,whole,Finset.union_assoc]
lemma apart_of_card (h : s.whole.card = s.D.card + s.I.card + s.M.card + s.O.card + s.F.card) :
    s.apart := by
  have := Finset.card_union_le s.O s.F
  have := Finset.card_union_le s.M (s.O ∪ s.F)
  have := Finset.card_union_le s.I (s.M ∪ (s.O ∪ s.F))
  have := Finset.card_union_le s.D (s.I ∪ (s.M ∪ (s.O ∪ s.F)))
  unfold whole at h
  simp only [apart,← Finset.card_union_eq_card_add_card]
  omega
end Parts

def pieces (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (e : Seam) : Parts :=
  let R := r.a.R j
  let Y := seamField r j p ν e
  let b := seamPeriod p q e
  ⟨down b (e.core ∪ sites Y (centreSet R e.oldCore)), down b (sites Y (inner R)),
    down b (sites Y (body R)), down b (sites Y (outer R)), last ν R b Y e.periodic⟩

variable {a : Params} {U : Correction} {j R : ℕ} {p q : Period} {ν : Channel} {e : Seam}

lemma labels_union (R : ℕ) (o t : Bool) :
    supplied R o t = centreSet R o ∪ (inner R ∪ (body R ∪ (outer R ∪ beyond R t))) := by
  ext v
  simp only [supplied,centreSet,inner,body,outer,beyond,bandSet,Finset.mem_filter,Finset.mem_union]
  by_cases h : v ∈ Concrete.square (100*R) <;> simp only [h,true_and,false_and] <;>
    cases o <;> cases t <;> simp <;> omega

lemma labels_card (R : ℕ) (o t : Bool) :
    (supplied R o t).card = (centreSet R o).card + (inner R).card + (body R).card +
      (outer R).card + (beyond R t).card := by
  have d : Disjoint (centreSet R o) (inner R ∪ (body R ∪ (outer R ∪ beyond R t))) ∧
      Disjoint (inner R) (body R ∪ (outer R ∪ beyond R t)) ∧
      Disjoint (body R) (outer R ∪ beyond R t) ∧ Disjoint (outer R) (beyond R t) := by
    simp only [Finset.disjoint_left,centreSet,inner,body,outer,beyond,bandSet,Finset.mem_filter,
      Finset.mem_union]
    grind
  rw [labels_union,Finset.card_union_of_disjoint d.1,Finset.card_union_of_disjoint d.2.1,
    Finset.card_union_of_disjoint d.2.2.1,Finset.card_union_of_disjoint d.2.2.2]
  omega

lemma sites_union (Y : Patch) (V W : Finset Lattice) :
    sites Y (V ∪ W) = sites Y V ∪ sites Y W := Finset.image_union ..
lemma down_union (b : Period) (X Y : Cloud) : down b (X ∪ Y) = down b X ∪ down b Y :=
  Finset.image_union ..
lemma up_union (b : Period) (z : Plane) (X Y : Cloud) :
    up b z (X ∪ Y) = up b z X ∪ up b z Y := Finset.image_union ..

lemma physical_eq (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) :
    let b := seamPeriod p q e
    let Y := seamField (run a U) j p ν e
    e.physical = down b (sites Y (supplied (a.R j) e.oldCore e.periodic)) ∪ down b e.core := by
  intro b Y
  have tor := torus_eq (r := run a U) (p := p) (ν := ν) ref ha
  rw [he.1.2.2.2.1,down,Run.move,sites,Finset.image_image]
  unfold b seamPeriod
  rw [← tor]
  rfl

lemma whole_eq (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) :
    (pieces (run a U) j p q ν e).whole = seamCloud ν e := by
  simp only [seamCloud,physical_eq ref ha he,labels_union,sites_union,Parts.whole,pieces,
    last,down_union,show (run a U).a = a from rfl]
  split
  · rw [Finset.union_empty]
    ac_rfl
  ac_rfl

lemma prescribed (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = false) :
    separated p a.η (ν.2.1 ∪ e.physical) ∧ Disjoint ν.2.1 e.physical ∧
      (∀ x ∈ e.physical, x.1 ∈ polygon a j p ν) ∧
      (∀ x ∈ ν.2.1, x.1 ∈ p.domain ∧ x.1 ∉ polygon a j p ν) := by
  have h := he.2.2
  simp only [ht,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,g⟩ : Nonempty (completions a j p ν e.physical e.oldCore) := by
    cases ho : e.oldCore <;> simp only [ho,Bool.false_eq_true,↓reduceIte] at h
    · exact completion (l := (run a U).spacing) (zero_lt_one.trans_eq h.2.symm)
    exact old_completion (l := (run a U).spacing) h.2
  exact ⟨g.1,g.2.1,g.2.2.2.1,g.2.2.2.2.1⟩

lemma pieces_apart (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) :
    (pieces (run a U) j p q ν e).apart := by
  let R := a.R j
  let Y := seamField (run a U) j p ν e
  let b := seamPeriod p q e
  let E : Cloud := if e.periodic then ∅ else ν.2.1
  have cnt : (seamCloud ν e).card = (supplied R e.oldCore e.periodic).card + e.core.card +
      E.card := by
    have size : e.physical.card = (supplied R e.oldCore e.periodic).card + e.core.card :=
      he.1.2.2.2.2.1
    rw [← size]
    cases t : e.periodic
    · simp [seamCloud,E,t,Finset.card_union_of_disjoint (prescribed he t).2.1,add_comm]
    simp [seamCloud,E,t]
  have bound (V) : (down b (sites Y V)).card ≤ V.card :=
    Finset.card_image_le.trans Finset.card_image_le
  have d : (down b (e.core ∪ sites Y (centreSet R e.oldCore))).card ≤
      e.core.card + (centreSet R e.oldCore).card :=
    Finset.card_image_le.trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left
      Finset.card_image_le _))
  have f : (last ν R b Y e.periodic).card ≤ (beyond R e.periodic).card + E.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_right (bound _) _)
  let s := pieces (run a U) j p q ν e
  apply Parts.apart_of_card
  apply le_antisymm
  · simp only [Parts.whole,add_assoc]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_left ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left ((Finset.card_union_le ..).trans (Nat.add_le_add_left
        (Finset.card_union_le ..) _)) _)) _)
  rw [whole_eq ref ha he,cnt,labels_card]
  have i := bound (inner R)
  have m := bound (body R)
  have o := bound (outer R)
  change (down b (e.core ∪ sites Y (centreSet R e.oldCore))).card +
    (down b (sites Y (inner R))).card + (down b (sites Y (body R))).card +
    (down b (sites Y (outer R))).card + (last ν R b Y e.periodic).card ≤ _
  omega

end Orient.Swap.End
