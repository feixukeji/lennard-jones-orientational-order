import Orient.Rec.Fibre.Shared

noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {γ : ℝ} {j k : ℕ} {p : Period} {X : Cloud} {b : Record} {x : Plane} {B : Book}

structure Context (r : Run) (j : ℕ) (B : Book) : Prop where
  ready : Ready r j
  enc : B.encode = encode r
  relative : RelativeFibre r j B
  disc : ∀ γ p X, r.admissible j p X → Discrete r j B γ p X (B.encode γ j p X)
  prec : ∀ p X, r.admissible j p X → Precision r j p
  atlas : ∀ p X, r.admissible j p X → AtlasOK r j p X
  pred : ∀ p X, r.admissible j p X → Predictions r j p X

lemma context (charts : Charts) : Uniform D fun r B => ∀ j, r.Spaced j → Context r j B := by
  intro w
  filter_upwards [discrete w,interior charts w,accuracy_tail w,margins w,
    atlas_ok w,predictions w,fine_enough w one_pos one_pos,relative charts w]
    with a disc int acc sm ax pr fine rel
  intro ha hv hc U hu j sp
  let r := run a U
  have R : Ready r j := ⟨hv,sp,int,rfl,rfl⟩
  exact ⟨R,rfl,rel ha hv hc U hu j sp,disc ha hv hc U hu j sp,
    fun p X hx => precision R hx (sm.2.2 _ (sp.1 _ le_rfl).1) fine.1 fine.2.1 acc.1 acc.2,
    fun p => ax hv r rfl _ p,fun p => pr hv r rfl _ p⟩

namespace Context
variable (c : Context r j B)
include c

lemma linked (hx : r.admissible j p X) (src : B.encode γ j p X = b)
    {Y} (hy : r.admissible j p Y) {z : b.Space} (dst : B.encode γ j p Y = {b with lift := z}) :
    Linked r γ j p X Y b z := by
  rw [c.enc] at src dst
  have e : word r γ j p X = word r γ j p Y :=
    (congrArg Record.word src).trans (congrArg Record.word dst.symm)
  have a : Pair r γ j p X Y := ⟨hx,hy,c.atlas _ _ hx,c.atlas _ _ hy,c.pred _ _ hx,c.pred _ _ hy,
    (congrArg Record.K src).trans (congrArg Record.K dst.symm),
    (word_decode hx hy ⟨[],by rw [List.append_nil]; exact e⟩).2.2⟩
  have t := c.prec _ _ hx
  exact ⟨a,src,dst,fun _ _ _ => a.entry_dist t.pos t.small t.lift⟩

theorem signals (hx : r.admissible j p X) (src : B.encode γ j p X = b)
    (Q : Measure b.Space) (hQ : OnPiece B r γ j p b Q) (m : (x,k) ∈ selections r j p X) :
    Signal r j p X b (∫ z, z ∂Q) x k := by
  apply signal c.ready hx m Q hQ
  rintro z ⟨Y,hy,e⟩
  have a := c.linked hx src hy e
  have d := c.disc γ p X hx
  have t := c.disc γ p Y hy
  have rel := c.relative γ p X hx
  rw [src] at d rel
  rw [e] at t
  have v : selections r j p X = selections r j p Y :=
    (congrArg Record.selected a.src).trans (congrArg Record.selected a.dst.symm)
  have n := v ▸ m
  exact ⟨Y,hy,n,equal_witness a.pair.sig a.pair.pins m,
    shared_chart a c.ready d t.placed (rel z ⟨Y,hy,e⟩) m n⟩

end Context

theorem signals_uniform (charts : Charts) : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q → ∀ a ∈ b.selected,
      Signal r j p X b (∫ z, z ∂Q) a.1 a.2 := by
  intro w
  filter_upwards [context charts w] with a c
  intro ha hv hc U hu j sp γ p X hx b Q hQ t ht
  have v := c ha hv hc U hu j sp
  have e : b.selected = selections (D.run a U) j p X := by unfold b; rw [v.enc]; rfl
  rw [e] at ht
  exact v.signals hx rfl Q hQ ht

end Orient.Rec.Fibre
