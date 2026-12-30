import Order.AnnulusMotion
import Order.ActivePairs
import Order.LossRow
import Order.StripTails

/-! Curvature of the actual common annulus. The directed full-lattice
bound allows omission of any long pair. The remaining short pairs with
an endpoint outside the annulus have zero variation. -/
noncomputable section
open LJ LJ.Exp Finset Real Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

lemma window_gap (w : Window) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ a in table w, ∀ l ∈ Vib.FinVol.interval a.w, 2*d ≤ l := by
  let r := ell w.m w.n (right w+1)
  have p : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have rp : 0 < r := ell_pos (hn w) w.hm (by linarith)
  refine ⟨min 1 (r/2),by positivity,min_le_left ..,?_⟩
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ =>
    .of_forall fun _ => .of_forall fun _ _ _ l hl => ?_
  have t : r < l := hl.1
  linarith only [min_le_right (1:ℝ) (r/2),t]

private lemma form_budget (w : Window) {c D : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ j, 4*A ≤ a.R j ∧
      (√a.β)⁻¹^2*a.budget j ≤ 1 ∧ (√a.β)⁻¹^2*a.budget j*formLoss D ≤ c := by
  have raw : ∀ᶠ a in table w, 1 ≤ a.β ∧ 4*A ≤ a.β ∧
      a.normBudget ≤ a.β ∧ a.normBudget*formLoss D/c ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => .of_forall fun f => ?_
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*A),
      eventually_ge_atTop (f 10)⁻¹,eventually_ge_atTop ((f 10)⁻¹*formLoss D/c)] with β a b d e
    exact fun _ _ => ⟨a,b,d,e⟩
  filter_upwards [raw] with a ha
  intro num v j
  have p := zero_lt_one.trans_le ha.1
  have b := (budget_le (a := a) v.2.2.2.2.2.2.2.2.2.2.1 j).2
  have nn : 0 ≤ formLoss D := by
    unfold formLoss
    linarith only [sq_nonneg (D*latticeMoment)]
  refine ⟨ha.2.1.trans (radius_ge num j),?_⟩
  rw [inv_pow,sq_sqrt p.le,inv_mul_eq_div,div_mul_eq_mul_div]
  exact ⟨(div_le_one p).mpr (b.trans ha.2.2.1),(div_le_iff₀ p).mpr
    ((mul_le_mul_of_nonneg_right b nn).trans ((div_le_iff₀' hc).mp ha.2.2.2))⟩

theorem ring_curvature (w : Window) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j,
      (run a U).Input j → (run a U).Spaced j → ∀ n, 0 < width (a.R j) (n+1) →
      ∀ (both : Bool) (X : Ring (a.R j) → Plane),
      let r := run a U
      let l := r.spacing j
      let S := Ring (a.R j)
      let F := ringEnergy a (r.U j) l S
      ringClose a l S X →
      ContDiffAt ℝ 2 F X ∧
      (∀ V, (∀ i, |stripSign (a.R j) (n+1) both i| = 1 → V i = 0) → 0 ≤ Hess F X V V) ∧
      (∀ V i k, i ≠ k → |block F X V i k| ≤ B*decayKernel (k.val-i.val)*‖V i‖*‖V k‖) := by
  obtain ⟨A,c,C,_,hc,_,pair⟩ := Vib.Mod.directed_pairs w
  obtain ⟨B,hB,decay⟩ := Vib.Mod.pair_decay w
  obtain ⟨d,hd,hd1,gap⟩ := window_gap w
  let D := d⁻¹^6
  have dp : 0 < D := by unfold D; positivity
  refine ⟨128*B+4*D,by positivity,?_⟩
  filter_upwards [pair,decay,gap,Vib.FinVol.domains w,form_budget (D := D) w hc A]
    with a law block' lower dom budget
  intro num v U j hi sp n hw both X r l S F near
  have hx : l ∈ Vib.FinVol.interval a.w := dom.extend ⟨r.tRef j,(sp.1 j le_rfl).1,rfl⟩
  have m := dom.margin l hx
  have raw : small a.η (a.minL j) (a.budget j) (r.U j) := hi.1 j le_rfl
  have norm : PlaneNorm a.η (r.U j) (a.budget j) := by
    intro k k1 k6
    exact raw.2.2 k k1 (by omega) none (by simp [k6])
  obtain ⟨big,small',pay⟩ := budget num v j
  obtain ⟨sep,loc⟩ := ring_spatial m hd hd1 (lower l hx) near
  have hr : 0 < a.R j := Nat.cast_pos.mp (m.beta.trans_le (radius_ge num j))
  have hm : 0 < 100*a.R j := by positivity
  have sub : S ⊆ Concrete.square (100*a.R j) := filter_subset _ _
  have hb := (budget_le (a := a) v.2.2.2.2.2.2.2.2.2.2.1 j).1
  refine ⟨(ring_smooth m S).contDiffAt.sub (ring_correction_smooth raw.1 sep),?_,
    ring_energy_block m raw.1 norm small' hB (block' l hx) sep loc⟩
  intro V fixed
  have p := active_pairs (both := both) m hr big hw
    (fun I ne h u b => (law l hx _ hm I ne h u b).1) X V fixed
  have q := spatial_form hm sub raw.1 norm hb dp.le sep loc V
  rw [show F = ringEnergy a (r.U j) l S from rfl,ring_energy_hessian m raw.1 sep]
  exact sub_nonneg.mpr ((le_abs_self _).trans
    (q.trans ((mul_le_mul_of_nonneg_right pay (Vib.Mod.edges_nn _)).trans p)))

end Orient.Swap.Str
