import Order.IndexWalls
import Order.WallIndex

noncomputable section
open LJ LJ.Local Real Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete Rec.Fibre

variable {r : Run} {j k : ℕ} {p : Period} {b : Record} {Q : Measure b.Space}
    {B : Book} {γ : ℝ}

lemma source_frame (val : r.a.Valid) (sp : r.Spaced j) (int : Interior r.a)
    (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    {i : Fin b.free} (hd : deep r j p b (∫ x, x ∂Q) i k) :
    let l := r.spacing (birth r.a k)
    let Y := testSource r p b i k
    (b.placed p b.lift).card = b.fixed+b.free ∧
    b.rel p r.a.ε b.lift (∫ x, x ∂Q) ∧
    Frozen (r.spacing j) l (r.a.tol j) r.a.τ ∧
    Y 0 = p.wrap (b.lift i) ∧ Frame (support p (b.placed p b.lift)) l (2^k) Y := by
  intro l Y
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ lo hi p).2 X hX
  rw [e] at info
  obtain ⟨sel,_,_,pins,_,card,placed,_,rel,_⟩ := info
  have count : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [placed, card]
    exact Finset.card_image_of_injOn fun _ hu _ hv eq =>
      Rec.fst_inj val.2.2.1 hX.2.2.2.2 hu hv (Prod.mk.inj eq).1
  have : IsProbabilityMeasure Q := onP.1
  have mean := Record.rel_mean onP.2.1 (onP.2.2.mono rel)
  have frozen := frozen_spacing sp val.2.2.2.2.2.2.1 int.2.2.1 int.2.2.2.1
    (Code.spacing_pos hX) hd.1
  have gate := deep_gate val sp int hX pins (pin_failure hX sel) placed
    (rel b.lift ⟨X,hX,e⟩) mean hd
  rw [← same_support placed] at gate
  obtain ⟨mem,fac⟩ := chart_of_gate frozen.positive frozen.tau frozen.small
    (zero_lt_one.trans_eq gate.symm)
  exact ⟨count, mean, frozen, mem.1, frame_of_factor frozen.positive frozen.tau frozen.small
    mem fac.ne'⟩

end Orient.Vib.Pinned
