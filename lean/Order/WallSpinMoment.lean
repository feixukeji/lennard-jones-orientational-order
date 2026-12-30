import Order.SpinWall

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem wall_spin_moment {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l C t : ℝ} {a : Params}
      (G : Net b p y l a.analytic), 0 < l → l ≤ p.L → a.analytic ≤ 1/100 →
      TightCoverage a.analytic → 1024 ≤ a.buffer → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → 0 < a.b → 1 ≤ a.β →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ θ : G.Angles, ∀ i ∈ I,
      let k := i.2.1.val
      G.chartAt (G.root i.1) (8*2^k) → 12*((4*2^k:ℕ):ℝ) ≤ G.distance (G.root i.1) →
      exp (-((c+t/6)*a.b^2/18432)*a.β*2^k) * wallScale a k * ((2:ℝ)^k)^2 ≤ (spinRate k)^2 →
      let μ := probability (P.energy t)
      let f := fun z => G.wallSpin a θ n i z z
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤
        K*spinRate k*(G.patchBill θ (G.root i.1) (4*2^k)+(((2:ℝ)^k)^2)⁻¹) := by
  obtain ⟨B,hb,wall⟩ := strong_wall (by decide : 2 ≠ 0)
  let A := 4*(55296*(8*pointConstant))/c
  have ap : 0 < A := by have := pointConstant_pos; unfold A; positivity
  refine ⟨A+B,by positivity,?_⟩
  intro b p y l C t a G hl low hq tc buf ok card pin fixed F n m I bound hC pos beta
    P ht θ i hi k chart deep decay μ f
  have str := wall bound hc hC pos (zero_lt_one.trans_le beta) P ht i hi chart
  let L := G.physicalOp (G.toFrames θ) a i - G.operator a i
  have err := contrast_moment bound hc hC P ht L (G.driftCost_nn θ i)
    (fun z => G.motion_dual hl low hq tc buf ok card pin fixed beta θ i deep false z)
  let R := spinRate k / wallScale a k
  have pr := spinRate_pos k
  have pw : 0 < wallScale a k := by unfold wallScale; positivity
  have rp : 0 < R := div_pos pr pw
  have sm := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).continuous_fderiv
    (by norm_num)
  have cont : Continuous f := (sm.comp (G.operator a i).continuous).clm_apply L.continuous
  obtain ⟨int,fee⟩ := rotation_product (f := G.strength a n i) (g := fun z => ‖L z‖) rp
    zero_le_one str err cont.aestronglyMeasurable (fun z => by
      rw [one_mul]
      exact Mod.penalty_force (Radial.join_mem n) (G.operator a i z) (L z))
  let Y := G.patchBill θ (G.root i.1) (4*2^k)
  have yn : 0 ≤ Y := G.patchBill_nn ..
  have val : R*(4*G.driftCost θ i/c) = A*spinRate k*Y := by
    change spinRate k / wallScale a k * (4*(55296*(8*pointConstant)*wallScale a k*Y)/c) = _
    unfold A
    field_simp
  have step : B*exp (-((c+t/6)*a.b^2/18432)*a.β*2^k)/R ≤ B*spinRate k*(((2:ℝ)^k)^2)⁻¹ := by
    rw [show R = spinRate k / wallScale a k from rfl,div_div_eq_mul_div,
      div_le_iff₀ pr,inv_eq_one_div,← div_eq_mul_one_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left decay hb.le]
  rw [one_mul,val] at fee
  refine ⟨int,fee.trans ((add_le_add le_rfl step).trans ?_)⟩
  change _ ≤ (A+B)*spinRate k*(Y+_)
  linarith only [show 0 ≤ B*spinRate k*Y by positivity,
    show 0 ≤ A*spinRate k*(((2:ℝ)^k)^2)⁻¹ by positivity]

end Orient.Vib.Pinned.Net
