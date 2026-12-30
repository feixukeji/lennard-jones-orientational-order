import Order.DefectGraph
import Order.PinClearance
import Order.DiscMotion

/-! A fixed short cutoff is chosen before the buffer and the accuracy of
the complete stars. The constants in the short-pair bounds are selected
before all three. -/
noncomputable section
open LJ LJ.Local LJ.Exp Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

def baseLength (w : Window) := ell w.m w.n (right w + 1)/2

lemma base_pos (w : Window) : 0 < baseLength w := by
  have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  exact half_pos (ell_pos (hn w) w.hm (by linarith))

lemma base_le {w : Window} {l : ℝ} (mem : l ∈ FinVol.interval w) :
    baseLength w ≤ l/2 := div_le_div_of_nonneg_right mem.1.le (by norm_num)

lemma half_margin (w : Window) : ∀ᶠ a in table w,
    a.w = w ∧ Margin a (baseLength w) ∧ ∀ l ∈ FinVol.interval a.w, Margin a (l/2) := by
  have prm : ∀ᶠ a in table w, a.w = w ∧ 2*a.η < baseLength w := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (base_pos w)))] with η h
    exact fun _ _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ =>
      ⟨rfl,show 2*η < baseLength w by linarith only [show η < baseLength w/2 from h]⟩
  filter_upwards [prm,FinVol.domains w] with a info dom
  have ne : (FinVol.interval a.w).Nonempty := by
    have r : 1 < right a.w := (end_spec a.w (u := a.w.hi+1) (by linarith [a.w.hi_ge,a.w.he])).1
    have h : 0 < a.w.n := by linarith [a.w.hn]
    exact Set.nonempty_Ioo.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
      one_pos (by linarith : 1 < right a.w+1) (neg_neg_of_pos (by positivity)))
        (Gen.spacing_pos (hn _) a.w.hm))
  obtain ⟨x,hx⟩ := ne
  have m := dom.margin x hx
  refine ⟨info.1,⟨m.eta,info.2,m.beta,m.tol,m.small⟩,fun l hl =>
    ⟨m.eta,info.2.trans_le ?_,m.beta,m.tol,m.small⟩⟩
  rw [info.1] at hl
  exact base_le hl

def Buffered (a : Params) (p : Period) (b : Record) (y : b.Space) (l : ℝ) :=
  ∀ i, ∀ z ∈ b.placed p y, sepDist p z.1 (y i) ≤ a.buffer*l →
    Good l a.analytic (lifted b p y) z.1

lemma precision_range (w : Window) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ a in table w, ∀ l ∈ FinVol.interval a.w, ∀ {b : Record} {p : Period}
      {y : b.Space} (G : Net b p y l a.analytic), Buffered a p b y l →
      ∀ i : G.Sites, closeSite N p G.ext.layout.lift l G.ext.active i.1 →
      FlatAt G.frame N i ∧ ∃ θ, Fitted G.frame N δ i θ := by
  let u := 10 + 6*(N:ℝ)
  let ε := max 10 (u/δ)
  have ep : 0 < ε := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) (le_max_left ..)
  have err : u/ε ≤ δ := (div_le_iff₀ ep).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hd).mp (le_max_right ..))
  obtain ⟨t,ht,tc⟩ := precise_coverage Rigid.charts (show 10 ≤ ε from le_max_left ..)
  have prm : ∀ᶠ a in table w, CoverageAt ε a.analytic ∧ a.analytic ≤ 1/100 ∧
      8*N+5*u ≤ (a.buffer:ℝ) := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 2 < 26) t⁻¹,knobs_large (by decide : 2 < 26) 100,
      knobs_large (by decide : 1 < 26) (8*N+5*u)] with h h₁ h₂ h₃
    have p := (inv_pos.mpr ht).trans h₁
    exact .of_forall fun _ _ _ => ⟨tc _ (inv_pos.mpr p) ((inv_le_comm₀ p ht).mpr h₁.le),
      (inv_anti₀ (by norm_num) h₂.le).trans_eq (one_div _).symm,h₃.le.trans (Nat.le_ceil _)⟩
  filter_upwards [prm] with a par
  intro l mem b p y G buffer i hi
  have hl : 0 < l := by linarith only [base_pos a.w,base_le mem]
  have hi' : l ≤ 1 := mem.2.le.trans ((ell_le (hn a.w) a.w.hm le_rfl).trans
    (spacing_le_one (hn a.w) a.w.hm))
  obtain ⟨c,⟨d⟩,tight⟩ := G.ext.clear hl (mul_le_mul_of_nonneg_right par.2.2 hl.le)
    buffer i.1 hi par.1 par.2.1 G.frame G.tol
  have room : 3*(N:ℝ) ≤ 3/5*u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) N]
  have pos : 0 < u := by unfold u; positivity
  obtain ⟨θ,fit⟩ := disc_fit d G.frame hl hi' pos room tight i.2
  exact ⟨disc_flat d G.frame room i.2,θ,fun v hv => (fit v hv).trans err⟩

end Orient.Vib.Pinned
