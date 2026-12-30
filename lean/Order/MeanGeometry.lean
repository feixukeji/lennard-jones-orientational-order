import Order.SelectFrame
import Order.Stability

noncomputable section
open LJ LJ.Local LJ.Exp Real Finset MeasureTheory
namespace Orient.Vib
open Concrete

theorem mean_geometry {r : Run} {j : ℕ} {B : Book} {γ : ℝ} {p : Period} {b : Record}
    {Q : Measure b.Space} (enc : Encoding r j B) (a : 0 < γ) (u : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100) (hr : 2 ≤ r.a.buffer) :
    let y := ∫ x, x ∂Q
    let l := r.spacing j
    let q := r.a.analytic
    let Y := b.placed p y
    1 ≤ b.fixed ∧ b.fixed = b.K.card ∧ b.K = univ.image (fun i => p.wrap (b.pin i)) ∧
      r.reference j p ∧ separated p r.a.η Y ∧
      (∀ i, Good l q (lifted b p y) (p.wrap (y i))) ∧
      ∃ f : Fans b p y l, Occupied b p y l q f ∧ ∀ i, (f i).tolerance ≤ 1/100 := by
  intro y l q Y
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ a u p).2 X hX
  rw [e] at info
  obtain ⟨_,one,count,fixed,_,card,_,_,_,mean⟩ := info
  obtain ⟨sep,size,_,buffer,_⟩ := mean Q onP
  have bound : (2:ℝ) ≤ r.a.buffer := by exact_mod_cast hr
  have room : 13/10 * r.spacing j ≤ r.a.buffer * r.spacing j :=
    mul_le_mul_of_nonneg_right (by linarith only [bound]) hl.le
  have stars (i : Fin b.free) : Good l q (lifted b p y) (p.wrap (y i)) :=
    (free_buffer hl room buffer i).1
  obtain ⟨f,occ⟩ := occupied hl hq room (size.trans card.symm) fixed buffer
  refine ⟨one, count, fixed, hX.1, sep, stars, f, occ, fun i => ?_⟩
  obtain ⟨g,opt,small⟩ := Fan.optimal (stars i)
  exact ((occ.star i).trans opt.symm).le.trans (small.trans hq)

theorem period_size {r : Run} {j : ℕ} {p : Period} (num : Numeric r.a)
    (val : r.a.Valid) (s : r.Spaced j) (ref : r.reference j p)
    (m : Margin r.a (r.spacing j)) :
    r.spacing j ≤ 1 ∧ 8 ≤ p.L ∧ r.a.η < p.L := by
  have ht := (s.1 j le_rfl).1
  have one : 1 ≤ r.tRef j := val.2.2.2.1.le.trans ht.1
  have upper : r.spacing j ≤ 1 :=
    (Exp.ell_le (Concrete.hn _) r.a.w.hm one).trans (spacing_le_one (Concrete.hn _) r.a.w.hm)
  have base : 0 < r.a.B := lt_of_lt_of_le (by decide : 0 < 4) num.base
  have scale : r.a.β^2 ≤ (r.a.R j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos base j)))
  have large : r.a.C ≤ (r.a.R j:ℝ) := by
    linarith only [num.cold, num.big, scale, sq_nonneg (r.a.β-1)]
  have low : 1 ≤ r.a.C * r.spacing j := num.pos _ ht
  have pos : 0 < r.spacing j := by linarith only [m.eta, m.gap]
  have size : 8 ≤ p.L := by
    rw [show p.L = r.a.M j * r.spacing j from ref, Params.M, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [low, mul_le_mul_of_nonneg_right large pos.le]
  exact ⟨upper, size, by linarith only [m.gap, upper, size]⟩

end Orient.Vib
