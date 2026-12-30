import Order.JumpBill

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol Cpl

theorem jump_budget (w : Window) {c K : ℝ} (hc : 0 < c) (hk : 0 < K) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ T ≥ (1:ℝ), ∀ N (S : ℕ → Shell b), (∀ k < N, (S k).valid p y (T*2^k)) →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ D : Frames b,
      Budget (probability (P.energy t)) (fun z => jumpBill K T N S (axesBack D z)) (A*b.fixed) := by
  let d := baseLength w
  have hd : 0 < d := base_pos w
  have cf : 0 < countFactor d := by unfold countFactor; positivity
  have pm : 0 < Net.pinMoment d c := by
    have := pointConstant_pos
    unfold Net.pinMoment
    positivity
  refine ⟨8*K*countFactor d*Net.pinMoment d c,by positivity,?_⟩
  filter_upwards [analytic_range w,buffer_range w,domains w,tight_range w,Net.chart_buffer w]
    with a q par dom tc buf
  intro l mem b p y C t G low ok card sep fixed pin T hT N S val F n m I bound hC P ht D
  obtain ⟨base,room⟩ := par l mem
  have rate := jump_rate hk hT N cf.le (mul_nonneg pm.le (Nat.cast_nonneg b.fixed))
  unfold jumpBill
  refine Budget.mono (Budget.sum fun k hkn => ?_) (rate.trans_eq (mul_assoc _ _ _).symm)
  let r := T*2^k
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by norm_num))
  have rp := zero_lt_one.trans_le hr
  have rows := partner_count hd base hr (dom.margin l mem).eta room q.1 card sep ok
  have pay := G.partner_moment hd base hr low q.1 tc buf ok card pin fixed D bound hc hC P ht
  rw [mul_right_comm (Net.pinMoment d c)] at pay
  have major := pay.mul (by positivity : 0 ≤ 4*(countFactor d*r^3))
  have le (z) : jumpSize (S k) (axesBack D z) ≤
      4*(countFactor d*r^3)*(∑ i, bill p b y r (axesBack D z) i) :=
    Shell.jump_sum (val k (mem_range.mp hkn)) (axesBack D z) rows
  have cont : Continuous (fun z => jumpSize (S k) (axesBack D z)) :=
    continuous_finsetSum _ fun e _ =>
      ((jump_smooth (b := b) e.1 e.2).continuous.comp (axesBack D).continuous).norm.pow 2
  have nn (z) : 0 ≤ jumpSize (S k) (axesBack D z) := sum_nonneg fun _ _ => sq_nonneg _
  have cost := major.major (major.1.mono_nonneg cont.aestronglyMeasurable
    (.of_forall nn) (.of_forall le)) le
  exact cost.mul (by positivity : 0 ≤ K/r^8)

end Orient.Vib.Pinned
