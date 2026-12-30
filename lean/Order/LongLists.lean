import Order.ForceEnergy
import Order.OffsetMax
import Order.TransposeForce
import Order.ForceSeries

/-! Long correction forces at a single coordinate on the torus.
Stationarity allows summing over observed coordinates first. Thus the
list cardinality enters just once, in the final Cauchy inequality. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Mod
open Concrete Cpl FinVol

variable {a : Params} {U : Correction} {M k : ℕ} {c C x t : ℝ}

private lemma site_measurable (p : Valid a U x c C M) (k : ℕ) (d : Plane) (i j : Sites M) :
    Continuous (siteForce a U x k d i j) := by
  have sm : ContDiff ℝ 2 (item a U x k i) :=
    (correction_smooth p.margin p.reg.choose_spec k i).of_le (by norm_num)
  exact ((sm.continuous_fderiv (by norm_num)).comp (pack M).symm.continuous).clm_apply
    continuous_const

def layerCost (a : Params) (U : Correction) (x : ℝ) (d : Plane) (i : Sites M) (k : ℕ)
    (z : Vec (dim M)) :=
  incidenceCost (listRadius a)*4^k * ∑ j, (siteForce a U x k d j i z)^2

private lemma layer_budget {B : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    ∃ K > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x C t : ℝ},
      Valid a U x c C M → listRadius a = B → k ∈ levels a M → 0 < t →
      (∀ (i : Sites M) (u v : Field M), ∃ b ∈ listSites (listRadius a) k,
        |D₂ (item a U x k i) u v v| ≤ (1/15:ℝ)^k*‖relative i v b‖^2) →
      ∀ n top d, ‖d‖ = 1 → ∀ i : Sites M,
      Budget (measure (regularBase a U top x n) t) (layerCost a U x d i k)
        (K*((k:ℝ)+1)^2*(1/50:ℝ)^k) ∧
      ∀ z, ∀ S : Finset (Sites M),
        (∑ j ∈ S, siteForce a U x k d j i z)^2 ≤ layerCost a U x d i k z := by
  obtain ⟨K,hk,maxi⟩ := offset_max hb hc
  have ic := incidence_pos B
  refine ⟨incidenceCost B*16*K,by positivity,?_⟩
  intro M k a U x C t p rad step ht bound n top d unit i
  subst B
  let P := measure (regularBase a U top x n (M := M)) t
  let D := siteForce (M := M) a U x k d
  let A := (1/15:ℝ)^k
  let T := K*((k:ℝ)+1)^2*(9/8:ℝ)^k
  have size := (mem_filter.mp step).2
  choose g price h using fun j : Sites M => maxi p size ht n top j
  have energy j z := force_energy p.margin p.reg.choose_spec (by positivity : 0 ≤ (1/15:ℝ)^k)
    j (bound j) z d unit (g j z) (h j z).1 (h j z).2
  have paid (j : Sites M) : Budget P (fun z => ∑ r, (D j r z)^2) (16*A^2*T) := by
    have cap := (price j).mul (by positivity : 0 ≤ 16*((1/15:ℝ)^k)^2)
    have cont : Continuous (fun z => ∑ r, (D j r z)^2) :=
      continuous_finsetSum _ fun r _ => (site_measurable p k d j r).pow _
    exact cap.major (cap.1.mono_nonneg cont.aestronglyMeasurable
      (.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (.of_forall fun z => (energy j z).1)) fun z => (energy j z).1
  constructor
  · have sum := transpose_force p.margin p.reg.choose_spec ht n top k d i paid
    refine (sum.mul (by positivity : 0 ≤ incidenceCost (listRadius a)*4^k)).mono ?_
    unfold A T
    rw [pow_right_comm (1/15:ℝ) k 2,
      show (1/50:ℝ) = 4*(1/15)^2*(9/8) by norm_num,mul_pow (4*(1/15:ℝ)^2),
      mul_pow (4:ℝ)]
    exact le_of_eq (by ring)
  intro z S
  have mp := Nat.zero_lt_of_lt i.1.isLt
  let I := roots mp (listRadius a) k i
  have e : ∑ j ∈ S, D j i z = ∑ j ∈ S ∩ I, D j i z :=
    (sum_subset inter_subset_left fun j hj ne =>
      (energy j z).2 i mp (fun t => ne (mem_inter.mpr ⟨hj,t⟩))).symm
  change (∑ j ∈ S, D j i z)^2 ≤ _
  rw [e]
  have sz : ((S ∩ I).card:ℝ) ≤ incidenceCost (listRadius a)*4^k :=
    (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)).trans
      (list_count (zero_le_one.trans hb) k)
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul sz
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (by positivity) (by positivity))

theorem long_lists (w : Window) (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → ∀ x ∈ interval a.w, ∀ M C, Valid a U x c C M →
      ∀ t, 0 < t → ∀ n top d, ‖d‖ = 1 → ∀ i : Sites M, ∀ r, 0 < r →
      ∃ g, Budget (measure (regularBase a U top x n) t) g (K/(r^5*√r)) ∧
        ∀ z, ∀ S : ℕ → Finset (Sites M), (∑ k ∈ (levels a M).filter (fun k => r ≤ (2:ℝ)^k),
          ∑ j ∈ S k, siteForce a U x k d j i z)^2 ≤ g z := by
  have hr : 1 ≤ radius w := by
    have p : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans p)
    unfold radius
    linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  obtain ⟨K,hk,layer⟩ := layer_budget hr hc
  obtain ⟨A,ha,series⟩ := series_budget
  refine ⟨A*K,by positivity,?_⟩
  have rad : ∀ᶠ a in table w, listRadius a = radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [force_table w (by norm_num : (4:ℝ)/63 ≤ 1/15),rad] with a estimate radiusEq
  intro U L reg norm hd x _ M C p t ht n top d unit i r rp
  let I := (levels a M).filter (fun k => r ≤ (2:ℝ)^k)
  have h (k) (m : k ∈ I) := layer p radiusEq (mem_filter.mp m).1 ht
    (estimate U L reg norm hd x p.margin k) n top d unit i
  obtain ⟨g,pr,cost⟩ := series hk.le rp I (fun _ m => (mem_filter.mp m).2)
    (layerCost a U x d i) fun k m => (h k m).1
  exact ⟨g,pr,fun z S => cost _ _ (fun k m => (h k m).2 z (S k))⟩

end Orient.Vib.Mod
