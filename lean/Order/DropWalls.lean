import Order.RingPayment
import Order.RingCount
import Order.RecordDeficit

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code Vib.Pinned

lemma free_apart {r : Run} {j : ℕ} {B : Book} {p : Period} {b : Record} {γ : ℝ}
    (he : 0 < r.a.η) (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) : Apart p r.a.η univ b.lift := by
  have sep := (colour_geometry enc lo hi he piece).2.1
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have h := (enc γ lo hi p).2 X hX
  rw [e] at h
  obtain ⟨_,_,_,_,_,card,pl,_⟩ := h
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [pl,card]
    exact card_image_of_injOn fun _ ha _ hc eq => fst_inj he hX.2.2.2.2 ha hc (Prod.mk.inj eq).1
  intro i _ k _ ne
  exact Record.apart_of_card ct sep (.inr i) (mem_univ _) (.inr k) (mem_univ _)
    (fun h => ne (Sum.inr.inj h))

theorem drop_walls : Uniform D fun r B => ∀ j, r.Input j → ∀ p X, r.admissible j p X →
    ∀ N, Hierarchy p (step r j) (active r j p X) N →
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q →
    let L := B.walls r j p b (∫ x, x ∂Q)
    ∀ F ⊆ allRings r j p X N, ∃ skip : Finset (Fin L.length),
      ∀ x ∈ B.piece r γ j p b, (∀ u ∈ F, x ∈ wallHit r j p b u.1 u.2) →
        F.card * (8*r.a.c₂*r.a.β) + r.a.C*skip.card ≤ ∑ i ∈ skip, (L.get i x).toReal := by
  intro w
  filter_upwards [wall_gain w,scales_deep w,large_R w,reserve w,lemma42 w,Vib.free_uniform w,
    margins w,available w] with a charge scale hr res code fe mar av
  intro num v cold U hu j inp p X hx N net γ b Q onP L F sub
  let r := D.run a U
  let B := D.book a U
  have sp := (fe num v cold U hu j inp).2
  have enc := code num v cold U hu j sp
  have hb : 1 < a.B := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  have one : 1 ≤ r.tRef j := v.2.2.2.1.le.trans (sp.1 j le_rfl).1.1
  have upper : r.spacing j ≤ 1 :=
    (Exp.ell_le (hn _) a.w.hm one).trans (Vib.spacing_le_one (hn _) a.w.hm)
  have ap := free_apart (b := b) v.2.2.1 enc res.low res.high (p := p) ⟨X,hx,rfl⟩
  let I := F.biUnion fun u => ringIndices r j p b u.1 u.2
  have inc : I ⊆ testsAt r j p b (∫ x, x ∂Q) := by
    intro d hd
    obtain ⟨u,hu,hit⟩ := mem_biUnion.mp hd
    obtain ⟨hij,clean⟩ := in_rings.mp (sub hu)
    obtain ⟨site,k⟩ := (mem_filter.mp hit).2
    obtain ⟨low,high⟩ := (mem_filter.mp site).2
    exact mem_filter.mpr ⟨mem_univ _,deep_ring hx net clean hij hb hr mar.1 (scale u.1)
      enc rfl res.low res.high Q onP d.1 low high _ k⟩
  obtain ⟨skip,size,form,strict⟩ := wall_index a U j p b (∫ x, x ∂Q) I inc
  refine ⟨skip,fun x hx' test => ?_⟩
  have walls := (((enc γ res.low res.high p).2 X hx).2.2.2.2.2.2.2.2.2 Q onP).2.2.1
  have fin := (deep_factors enc res.low res.high (Concrete.gates v hu j)
    (Evo.reference_minL av sp hx.1) v.2.2.1 walls hx').1
  rw [size,form]
  exact ring_payment net cold charge (fun i c => ring_count c v.2.2.1 upper hr ap)
    F sub x test (strict x fin)

end Orient.Rec
