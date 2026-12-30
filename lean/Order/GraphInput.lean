import Order.MatchGraph

noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

lemma graph_input {r : Run} {j : ℕ} (val : r.a.Valid) (inp : r.Input j) :
    Regular r.a.η (r.a.minL j) (r.U j) ∧ PlaneNorm r.a.η (r.U j) r.a.normBudget ∧
      0 ≤ r.a.normBudget := by
  have pos := val.2.2.2.2.2.2.2.2.2.2.1
  have input := inp.1 j le_rfl
  refine ⟨input.1,?_,pos.le⟩
  intro d hd le k x σ o ho
  exact (Root.plane_norm input d hd le k x σ o ho).trans
    (mul_le_mul_of_nonneg_right (budget_le pos j).2 (tree_nonneg none x o))

lemma chart_buffer (w : Window) : ∀ᶠ a in table w, 1024 ≤ a.buffer := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 1 < 26) 1024] with h hb
  refine .of_forall fun _ _ _ => ?_
  change 1024 ≤ ⌈h 1⌉₊
  exact_mod_cast hb.le.trans (Nat.le_ceil _)

lemma graph_fibre {r : Run} {j : ℕ} {B : Book} {γ : ℝ} {p : Period} {b : Record}
    {Q : Measure b.Space} (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q) :
    let y := ∫ x, x ∂Q
    r.reference j p ∧ (b.placed p y).card = b.fixed+b.free ∧ b.K.Nonempty ∧
      b.K = univ.image (fun i => p.wrap (b.pin i)) ∧ Buffered r.a p b y (r.spacing j) := by
  intro y
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ lo hi p).2 X hX
  rw [e] at info
  obtain ⟨_,one,count,fixed,_,card,_,_,_,mean⟩ := info
  obtain ⟨_,size,_,buffer,_⟩ := mean Q onP
  exact ⟨hX.1,size.trans card.symm,card_pos.mp (one.trans_eq count),fixed,buffer⟩

lemma graph_radius {r : Run} {j : ℕ} {p : Period} {n : ℕ} {R : ℝ}
    (hl : 0 < r.spacing j) (ref : r.reference j p) (width : p.L ≤ 16*2^n)
    (large : 32*R ≤ (r.a.M j:ℝ)) :
    R ≤ 2^n/(2*r.spacing j) := by
  rw [le_div_iff₀ (by positivity)]
  rw [show p.L = r.a.M j * r.spacing j from ref] at width
  linarith only [width,mul_le_mul_of_nonneg_right large hl.le]

end Orient.Vib.Pinned.Net
