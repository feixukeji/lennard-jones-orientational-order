import Order.CombinePrice
import Order.ListCharge

noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Block
open Concrete FinVol Cpl

def listBill (b : ℝ) := (100*Mod.incidenceCost b)^26

def Frame.wallBill {D : Finset Lattice} {M : ℕ} (p : Frame D M) (a : Params)
    (A P : ℝ) (top n : ℕ) (z : Vec (Mod.dim M)) :=
  chargeScale A (16*P) (listFactor (listRadius a)) *
    ((1+listBill (listRadius a))*(D.card*2:ℕ) + ∑ i, (p.multipliers a top n z i)^26)

theorem force_prices (w : Window) {c A P : ℝ} (hc : 0 < c) (ha : 0 < A) (hp : 0 < P) :
    ∃ B₀ > 0, ∀ᶠ a in table w, ∀ B ≥ B₀, ∀ U H, Regular a.η H U →
      PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget → ∀ x ∈ interval a.w,
      ∀ {M L C t}, Mod.Valid a U x c C L → 0 < M → 0 < t →
      ∀ top n, 8*2^top ≤ L → ∀ {D : Finset Lattice}, D.card ≤ M^2 → ∀ (p : Frame D L),
      ∀ j : ℕ, ∀ r : ℝ, 1 ≤ r → (M:ℝ) ≤ (16384*listRadius a)*2^j*r →
      let μ := Mod.measure (regularBase a U top x n (M := L)) t
      let m := √(2*t)
      Budget μ (p.wallBill a A P top n) (B*M^2) ∧
        ∃ g, Budget μ g (B*64^j*decay M (Cpl.factor M m)) ∧ ∀ z,
          2*A^2*normSq (p.remainderForce a U x top n r z) / weight M m ≤ g z := by
  obtain ⟨K,hk,mult⟩ := mult_sum
  obtain ⟨F,hf,far⟩ := far_sum w hc
  have radius_ge : 1 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (Concrete.hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  have radiusEq : ∀ᶠ a in table w, listRadius a = Mod.radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  let W := chargeScale A (16*P) (listFactor (Mod.radius w))
  let Q := listBill (Mod.radius w)
  let R := 16384*Mod.radius w
  have hw : 0 < W := by unfold W chargeScale listFactor; positivity
  have hq : 0 ≤ Q := by unfold Q listBill; positivity
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by norm_num) radius_ge
  refine ⟨max (2*W*(1+Q+K)) (4*A^2*F*R^6), lt_max_of_lt_left (by positivity), ?_⟩
  filter_upwards [far, Mod.wall_rates w hc, radiusEq] with a hfar rate eq
  intro B hB U H reg norm hd x hx M L C t val hm ht top n topL D size p j r hr gap μ m
  obtain ⟨wall,tail⟩ := max_le_iff.mp hB
  constructor
  · have : IsProbabilityMeasure μ := Mod.probability (val.homogeneous top n).toWeight ht
    have bill := charge_budget (μ := μ) hk hw hq size (mult val ht topL rate.1 p n)
    unfold Frame.wallBill
    rw [eq]
    exact bill.mono (mul_le_mul_of_nonneg_right wall (sq_nonneg _))
  obtain ⟨f,pay,cost⟩ := hfar U H reg norm hd x hx val ht top n topL r hr D p
  rw [eq] at gap
  have scaled := far_scaled (m := m) hm size ha hf hR hr gap pay
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have dp := decay_pos mp (zero_lt_one.trans_le (factor_ge M m))
  refine ⟨_, scaled.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right tail (by positivity)) dp.le), ?_⟩
  intro z
  have wp := weight_pos mp m
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (cost z) (by positivity)

end Orient.Vib.Block
