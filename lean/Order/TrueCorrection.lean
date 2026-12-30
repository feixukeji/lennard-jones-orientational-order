import Order.TrueLayer

/-! Agreement of the extended correction with the correction on the
entire encoded fibre, up to an affine term and a fixed-site charge. -/
noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

theorem true_correction {r : Run} {j : ℕ} {p : Period} {b : Record} {y : b.Space}
    {B : Book} {γ : ℝ}
    (G : Net b p y (r.spacing j) r.a.analytic) (val : r.a.Valid) (num : Numeric r.a)
    (inp : r.Input j) (sp : r.Spaced j) (mar : Margin r.a (r.spacing j/2))
    (hi : r.spacing j ≤ 1) (hq : r.a.analytic ≤ 1/100)
    (tc : TightCoverage r.a.analytic) (one : 1 ≤ b.fixed) (count : b.fixed = b.K.card)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (card : (b.placed p y).card = b.fixed+b.free) (sy : separated p r.a.η (b.placed p y))
    (deep : Root.DeepApproximation r B γ j p b y) {n : ℕ} (hr : 8*2^n ≤ p.L)
    (width : p.L ≤ 16*2^n)
    (x : b.Space) (hx : x ∈ B.piece r γ j p b) (rel : b.rel p r.a.pairTol y x)
    (sep : separated p r.a.η (b.placed p x)) (cx : (b.placed p x).card = b.fixed+b.free) :
    |G.lists true r.a (r.U j) (n+1) (√r.a.β • (x-y)) -
      (r.U j p (b.placed p y) + G.linearLists r.a (r.U j) (n+1) (x-y) -
        r.U j p (b.placed p x))| ≤
        2*Root.rankAllowance r.a.η (listRadius r.a)*b.fixed := by
  have hl : 0 < r.spacing j := by linarith only [mar.eta,mar.gap]
  obtain ⟨hb,hB⟩ := list_scale val sp
  have bp : 0 < listRadius r.a := by linarith
  have dp : 0 < listDepth (listRadius r.a) (r.spacing j) := by unfold listDepth; positivity
  obtain ⟨v,zero,near,approx⟩ := deep n 16 _ dp hr width
  have choice : Root.LiftChoice p b y v (2^n) := ⟨zero,near⟩
  have good (i) : Good (r.spacing j) r.a.analytic (lifted b p y) (p.wrap (y i)) := by
    simpa only [G.ext.positions] using G.ext.good (G.ext.map i)
  have h := G.true_lists hl mar tc fixed good hq hb hB choice hr (inp.1 _ le_rfl).1
    card sy rel sep cx (n := n) le_rfl
  have norm := budget_le val.2.2.2.2.2.2.2.2.2.2.1 j
  have fee := Root.rank_allowance mar.eta bp hl hi norm.1 (norm.2.trans num.reserve)
    count le_rfl (by exact_mod_cast one) n
  have e := abs_le.mp ((approx y (Or.inl rfl)).trans fee)
  have f := abs_le.mp ((approx x (Or.inr hx)).trans fee)
  rw [h,abs_le]
  constructor <;> linarith only [e.1,e.2,f.1,f.2]

end Orient.Vib.Pinned
