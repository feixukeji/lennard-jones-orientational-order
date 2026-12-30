import Order.RotationTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem pair_spin_moment (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (s : G.Sites) {v : Lattice}, v ≠ 0 → G.pairDeep s v →
      let μ := probability (P.energy t)
      let f := fun z => G.pairScore θ s v z z
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤
        K/‖pt v‖^6 * (G.patchBill θ s (hex v)+(‖pt v‖^2)⁻¹) := by
  obtain ⟨B,hB,decay⟩ := Mod.pair_decay w
  let A := (8+4040*pointConstant)/c
  have := pointConstant_pos
  have ap : 0 < A := by unfold A; positivity
  have le : 8/c ≤ A := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc.le
  refine ⟨B*A,mul_pos hB ap,?_⟩
  filter_upwards [decay,domains w,analytic_range w,tight_range w,chart_buffer w]
    with a est dom small tc buf
  intro l mem b p y C t G low ok card fixed pin F n m I bound hC P ht θ s v hv deep μ f
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have vp : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le hv 1)
  let L := G.sampleMap false s v
  let T := G.tiltMap θ s v
  have natural : Budget μ (fun z => ‖L z‖^2) (A*‖pt v‖^2) :=
    (relative_budget bound hc hC P ht s v).mono (mul_le_mul_of_nonneg_right le (sq_nonneg _))
  have shift : Budget μ (fun z => ‖T z‖^2) (A*G.patchBill θ s (hex v)) := by
    have bill := G.pair_moment hl low small.1 tc buf ok card pin fixed θ bound hc hC P ht s hv
    rw [pairCharge,ite_eq_left deep] at bill
    have major (z) : ‖T z‖^2 ≤ G.pairSize θ s v z := by
      rw [show T z = G.shiftRead θ s z v from G.tiltMap_apply θ s v z,pairSize]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact bill.major (bill.1.mono_nonneg (T.continuous.norm.pow 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall major)) major
  have cont : Continuous f := by
    have df := (pair_smooth mar (Mod.tri_le hv l)).continuous_fderiv (by norm_num)
    exact (df.comp L.continuous).clm_apply T.continuous
  have hw : 0 ≤ B/‖pt v‖^8 := by positivity
  have force (z) : |f z| ≤ B/‖pt v‖^8 * ‖L z‖ * ‖T z‖ :=
    Mod.pair_force mar (Mod.tri_le hv l) hw (est l mem v hv) (L z) (T z)
  obtain ⟨int,cost⟩ := rotation_product (f := fun z => ‖L z‖) (g := fun z => ‖T z‖)
    (pow_pos vp 2) hw natural shift cont.aestronglyMeasurable force
  refine ⟨int,cost.trans_eq ?_⟩
  field_simp

end Orient.Vib.Pinned.Net
