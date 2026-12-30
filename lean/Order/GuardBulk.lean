import Order.BulkTransfer
import Order.GuardPricing

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

private lemma guard_layer_price {H W B X Y : ℝ} (hH : 1 ≤ H) (hw : 0 ≤ W)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (cost : Y ≤ 32*listLog H*(1+8*H)^2*X) :
    2*W*1*(Y+B*H^3*X) ≤ 2*(32+B)*X*(W*listLog H*(1+8*H)^3) := by
  have hp := zero_lt_one.trans_le hH
  have log := listLog_ge hp.le
  have lp := zero_lt_one.trans_le log
  have big : 1 ≤ 1+8*H := le_add_of_nonneg_right (by positivity)
  have first := cost.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ big (by decide : 2 ≤ 3)) (by positivity)) hx)
  have size : H^3 ≤ listLog H*(1+8*H)^3 :=
    (pow_le_pow_left₀ hp.le (by linarith only [hp] : H ≤ 1+8*H) 3).trans
      (le_mul_of_one_le_left (by positivity) log)
  have second := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size hb) hx
  exact (mul_le_mul_of_nonneg_left (add_le_add first second)
    (by positivity : 0 ≤ 2*W*1)).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
theorem guard_bulk (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ B : ℝ → ℝ, ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → let l := r.spacing j
    l ∈ interval a.w → l ≤ 1 →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y l a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ P : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y l → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*l) → ∀ {L : ℕ} {C' : ℝ},
    Mod.Valid a (r.U j) l e C' L → a.M j ≤ L → 8*2^(r.a.topBit j) ≤ L →
    ∀ i : Vib.Sites L, ∀ θ : G.Angles, G.balanced θ →
    ∀ S : Finset ℕ,
    let μ := probability (P.energy t)
    let ν := Mod.measure (regularBase a (r.U j) (r.a.topBit j) l k (M := L)) t
    let bulk := fun z => ∑ u ∈ S, guardShift a (r.U j) l u pt (torusPatch i z)
    let graph := fun z => ∑ u ∈ S, ∑ s ∈ G.core (listRadius a) u, G.listOffset a (r.U j) θ u s z
    Integrable bulk ν ∧
    |(∫ z, graph z ∂μ) - areaSlope b p y l a.analytic*(∫ z, bulk z ∂ν)| ≤
      B a.deepFactor*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨K,hK,transfer⟩ := bulk_transfer w hc he
  obtain ⟨A,_,series⟩ := motion_series (radius_five w) 1
  refine ⟨fun d => 2*(32+(K d+chartCharge 200))*A,?_⟩
  filter_upwards [transfer,guard_pricing w,half_margin w,Block.trace_table w 0 0,
    analytic_range w,tight_range w,deep_range w] with a est price half par small tc ge
  intro r eq j inp val l mem hi b p y C t R T G k n v bound hC P ht card pin fixed ok ref
    width big L C' valid le top i θ bal S μ ν bulk graph
  subst a
  obtain ⟨reg,norm,_⟩ := graph_input val inp
  have mar := half.2.2 l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have hb : 5 ≤ listRadius r.a := by rw [par.2.2.1]; exact radius_five w
  have bp := zero_lt_one.trans_le par.2.2.2
  have hμ : IsProbabilityMeasure μ := (probability_gibbs (P.regular ht)).1
  have hν : IsProbabilityMeasure ν := (valid.gibbs (r.a.topBit j) k ht 0).1
  have left : Budget μ (fun _ => 1) 1 := ⟨integrable_const _,by simp⟩
  have right : Budget ν (fun _ => 1) 1 := ⟨integrable_const _,by simp⟩
  let B := K r.a.deepFactor + chartCharge 200
  have bn : 0 ≤ B :=
    add_nonneg (hK _ (by linarith only [ge])).le (chartCharge_pos _).le
  let X := G.rotationCost θ + b.depth p l y
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have xn : 0 ≤ X := add_nonneg (G.rotationCost_nn θ) dn
  let H (u : ℕ) := listRadius r.a*2^u
  let W (u : ℕ) := (4/63:ℝ)^u
  let term (u : ℕ) := W u * listLog (H u) * (1+8*H u)^3
  have hH (u) : 1 ≤ H u :=
    one_le_mul_of_one_le_of_one_le par.2.2.2 (one_le_pow₀ (by norm_num))
  have total : (∑ u ∈ S, term u) ≤ A := by
    have sub : S ⊆ range (S.sup id+1) := fun _ hu =>
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hu))
    refine (sum_le_sum_of_subset_of_nonneg sub (f := term) ?_).trans ?_
    · intro u _ _
      have hp := zero_lt_one.trans_le (hH u)
      have lp := zero_lt_one.trans_le (listLog_ge hp.le)
      unfold term W
      positivity
    have h := series (S.sup id+1)
    rw [← par.2.2.1] at h
    simpa only [term,W,H,pow_one] using h
  let Y (u : ℕ) (z : InputVec b) :=
    ∑ s ∈ G.core (listRadius r.a) u, G.listOffset r.a (r.U j) θ u s z
  let Z (u : ℕ) (z : Vec (Mod.dim L)) := guardShift r.a (r.U j) l u pt (torusPatch i z)
  let α := areaSlope b p y l r.a.analytic
  have layer (u : ℕ) : Integrable (Y u) μ ∧ Integrable (Z u) ν ∧
      |(∫ z, Y u z ∂μ) - α*(∫ z, Z u z ∂ν)| ≤ 2*(32+B)*X*term u := by
    have active : G.core (listRadius r.a) u ⊆ G.activeSpokes := by
      intro s hs
      obtain ⟨j,_,hj⟩ := mem_image.mp (mem_product.mp hs).1
      exact mem_product.mpr ⟨mem_image.mpr ⟨j,mem_univ _,hj⟩,mem_univ _⟩
    have hp := zero_lt_one.trans_le (hH u)
    have len : (listWidth (H u):ℝ) ≤ 4*H u :=
      (width_le hp.le).trans (by linarith only [hp])
    have nz : 0 ∉ offsets (H u) := by simp [offsets_iff]
    have sep := tri_apart (half_lt_self hl) (insert 0 (offsets (H u)))
    obtain ⟨ig,ib,err⟩ := est r rfl j inp val mem hi bound hC P ht card pin fixed ok ref
      width big valid le top i θ bal _ active (listWidth (H u)) (H u) 200 (W u) 1
      (hH u) len (by norm_num) (by unfold W; positivity) le_rfl (G.all_core hl fixed card bp u)
      (guardShift r.a (r.U j) l u) (fun _ => 1)
      (fun q hq => Mod.offset_linear mar reg nz sep (triPoint_zero _) hq u)
      (fun {_} Q hQ sm h hh => Mod.offset_continuous mar reg nz sep (triPoint_zero _) u Q hQ sm h hh)
      (price mar reg norm u) (fun _ _ => left) (fun _ => right)
    refine ⟨ig,ib,err.trans (guard_layer_price (hH u) (by unfold W; positivity) bn xn ?_)⟩
    have lp := zero_lt_one.trans_le (listLog_ge hp.le)
    exact (G.dynamic_offset hl hi small.1 tc fixed pin hb θ u).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dn) (by positivity))
  have gi (u) (_ : u ∈ S) := (layer u).1
  have bi (u) (_ : u ∈ S) := (layer u).2.1
  refine ⟨integrable_finsetSum S bi,?_⟩
  change |(∫ z, ∑ u ∈ S, Y u z ∂μ) - α*(∫ z, ∑ u ∈ S, Z u z ∂ν)| ≤ 2*(32+B)*A*X
  rw [integral_finsetSum S gi,integral_finsetSum S bi,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun u _ => (layer u).2.2).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2*(32+B)*X)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
