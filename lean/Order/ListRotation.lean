import Order.GuardSpin
import Order.ListSpin

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 1500000 in
theorem list_rotation (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {L C t : ℝ} {U : Correction} {M : ℕ} (G : Net b p y l a.analytic),
      l ≤ 1 → l ≤ p.L → p.L = M*l → Regular a.η L U → PlaneNorm a.η U a.normBudget →
      Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (N : ℕ), let μ := probability (P.energy t)
      let f := fun z => G.totalScore a U θ N z z
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤ K*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨B,hB,tests⟩ := list_spin_test w hc
  obtain ⟨D,hD,moments⟩ := list_spin_moment w hc
  obtain ⟨S,hS,series⟩ := motion_series (radius_five w) 2
  let A := max B D
  have ha : 0 < A := hB.trans_le (le_max_left ..)
  have overhead := rotationOverhead_pos hc
  refine ⟨A*(32768+rotationOverhead c)*S,by positivity,?_⟩
  filter_upwards [tests,moments,score_exact w,half_margin w,Block.trace_table w 0 0,
    analytic_range w,tight_range w,chart_buffer w] with a test moment score half par small tc buf
  intro l mem b p y L C t U M G hi low hp reg norm ok card fixed pin F n m I bound hC P ht θ N μ f
  have mar := half.2.2 l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have hb : 5 ≤ listRadius a := by rw [par.2.2.1]; exact radius_five w
  have point := moment l mem G low reg norm ok card fixed pin bound hC P ht θ
  have variance := test l mem G reg norm fixed pin bound hC P ht θ
  have int (k : ℕ) : Integrable
      (fun z => ∑ s ∈ G.core (listRadius a) k, G.listScore a U θ k s z z) μ :=
    integrable_finsetSum _ fun s hs => (point k s hs).1
  simp only [f,totalScore,_root_.sum_apply]
  refine ⟨integrable_finsetSum _ fun k _ => int k,?_⟩
  rw [integral_finsetSum _ fun k _ => int k]
  let X := G.rotationCost θ + b.depth p l y
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have rn := G.rotationCost_nn θ
  have xn : 0 ≤ X := add_nonneg rn dn
  have total := series N
  rw [← par.2.2.1] at total
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left total
      (by positivity : 0 ≤ A*(32768+rotationOverhead c)*X)).trans_eq (by unfold X; ring)))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ fun s hs => (point k s hs).1]
  let T := listRadius a*2^k
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le par.2.2.2 (one_le_pow₀ (by norm_num))
  have tp := zero_lt_one.trans_le hT
  have lp := listLog_ge tp.le
  have logp := zero_lt_one.trans_le lp
  let r := A*(4/63:ℝ)^k * listLog T * (1+8*T)
  have hr : 0 < r := by unfold r; positivity
  have rate (x : ℝ) (hx : x ≤ A) : x*(4/63:ℝ)^k * listLog T * (1+8*T) ≤ r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (by positivity)) logp.le) (by positivity)
  have active : G.core (listRadius a) k ⊆ G.activeSpokes := by
    intro s hs
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_product.mp hs).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,eq⟩,mem_univ _⟩
  refine le_trans (G.rotation_layer hl low hp small.1 tc buf ok card pin fixed bound hc hC P ht
    hT hr _ active (fun s => G.patchBill θ s (listWidth T)) (fun _ => G.patchBill_nn ..)
    (G.listScore a U θ k) ?_ ?_ ?_) ?_
  · intro s _ z u eq
    rw [← sub_eq_zero,← map_sub]
    refine abs_nonpos_iff.mp ((score G mar reg norm θ k s z (u-z) 0).1.trans ?_)
    obtain ⟨v,hv,maxi⟩ := patchMax_eq T (G.shiftRead θ s (u-z))
    have len : (hex v:ℝ) ≤ 4*T := (Nat.cast_le.mpr (list_distance hv)).trans
      ((width_le tp.le).trans (by linarith only [tp]))
    have same : G.tiltMap θ s v u = G.tiltMap θ s v z := by
      rw [G.tiltMap_apply,G.tiltMap_apply]
      exact G.shift_agrees θ s v u z (eq v len)
    change (4/63:ℝ)^k * patchMax T (G.shiftRead θ s (u-z)) ≤ 0
    rw [maxi,shiftRead,← G.tiltMap_apply,map_sub,same,sub_self,norm_zero,mul_zero]
  · intro s hs
    obtain ⟨integrable,price⟩ := point k s hs
    exact ⟨integrable,price.trans (mul_le_mul_of_nonneg_right (rate D (le_max_right ..))
      (add_nonneg (G.patchBill_nn ..) (by positivity)))⟩
  · intro J sub ρ hρ deep u hu
    obtain ⟨sq,price⟩ := variance k J sub ρ hρ deep u hu
    exact ⟨sq,price.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (rate B (le_max_left ..)) 2)
      (sum_nonneg fun _ _ => G.patchBill_nn ..)) (sq_nonneg _))⟩
  have cost : (∑ s ∈ G.core (listRadius a) k, G.patchBill θ s (listWidth T)) ≤
      32*listLog T*(1+8*T)^2*X :=
    (G.dynamic_offset hl hi small.1 tc fixed pin hb θ k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dn) (by positivity))
  have depth : b.depth p l y ≤ listLog T*(1+8*T)^2*X :=
    (le_add_of_nonneg_left rn).trans (le_mul_of_one_le_left xn
      (one_le_mul_of_one_le_of_one_le lp (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))))
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left cost
    (by norm_num : (0:ℝ) ≤ 1024)) (mul_le_mul_of_nonneg_left depth overhead.le)) hr.le).trans_eq ?_
  unfold r T
  ring

end Orient.Vib.Pinned.Net
