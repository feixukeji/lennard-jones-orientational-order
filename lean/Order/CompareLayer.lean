import Order.TileBudget

/-! Compare the two laws on a fixed list type. The plans can depend on
the translated square. Only discrepancies of relative fields are used. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 2300000 in
theorem compare_layer (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ K : ℝ → ℝ, (∀ u ≥ 0, 0 < K u) ∧ ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → r.spacing j ∈ interval a.w →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y (r.spacing j) a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ P : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*r.spacing j) → ∀ {L : ℕ} {C' : ℝ},
    Mod.Valid a (r.U j) (r.spacing j) e C' L → a.M j ≤ L → 8*2^(r.a.topBit j) ≤ L →
    ∀ (I : Finset G.Sites), I ⊆ G.activeSpokes →
    ∀ (d : ℕ) (H ρ : ℝ), 1 ≤ H → (d:ℝ) ≤ 4*H → 0 ≤ ρ →
    ∀ (X Y : G.Sites → ℝ), (∀ s ∈ I, |X s| ≤ ρ*(Y s+H)) →
    (∀ s ∈ I, ∀ i : Vib.Sites L, ∀ J : Plan (b.free*2) (Mod.dim L),
      Coupled (probability (P.energy t))
        (Mod.measure (regularBase a (r.U j) (r.a.topBit j) (r.spacing j) k (M := L)) t) J →
      ∀ g : Sample (b.free*2) (Mod.dim L) → ℝ, Integrable g J → (∀ z, 0 ≤ g z) →
      (∀ z u, hex u ≤ d → ‖G.naturalRead s z.1 u - relative i ((Mod.pack L).symm z.2) u‖^2 ≤ g z) →
      |X s| ≤ ρ*(Y s+∫ z, g z ∂J)) →
    |∑ s ∈ I, X s| ≤ ρ*((∑ s ∈ I, Y s)+K a.deepFactor*H^3*b.depth p (r.spacing j) y) := by
  obtain ⟨B,N,hN,_,comp⟩ := graph_comparison w hc he
  let A := comparisonDepth w
  let D (u) := |Cpl.constant (B (A u))|
  let K (u) := tileCharge (D u) N * fringeCost (A u) * 6
  refine ⟨K,fun u hu => ?_,?_⟩
  · have := tileCharge_pos (abs_nonneg (Cpl.constant (B (A u)))) N
    have := fringeCost_pos (show 1 ≤ A u by linarith only [comparisonDepth_large w hu])
    unfold K D
    positivity
  filter_upwards [comp,deep_range w,analytic_range w,tight_range w,buffer_range w]
    with a chart ge small tc base
  intro r eq j inp val mem b p y C t R T G k n v bound hC P ht card pin fixed ref width big
    L C' valid le top I active d H ρ hH len hr X Y point transfer
  subst a
  let u := r.a.deepFactor
  have hu : 0 ≤ u := by unfold u; linarith only [ge]
  have ha : 50000 ≤ A u := comparisonDepth_large w hu
  have hl : 0 < r.spacing j := by linarith only [valid.margin.gap,valid.margin.eta]
  obtain ⟨reg,norm,hn⟩ := graph_input val inp
  have hp := zero_lt_one.trans_le hH
  have hd : 0 ≤ D u := abs_nonneg _
  have charge := tileCharge_pos hd N
  let Z (s) := if s ∈ I then X s else 0
  let W (s) := if s ∈ I then Y s else 0
  have each (s : G.Sites) (a : ℝ) (nn : 0 ≤ a) (onI : s ∈ I → |X s| ≤ ρ*(Y s+a)) :
      |Z s| ≤ ρ*W s + ρ*a := by
    unfold Z W
    split
    · rw [← mul_add]
      exact onI ‹_›
    rw [abs_zero,mul_zero,zero_add]
    positivity
  have localEst (m) (s) (hs : s ∈ G.fringe (A u) m) :
      |∑ w ∈ Block.square (16^m), Z (move G.frame w s)| ≤
        ρ*(∑ w ∈ Block.square (16^m), W (move G.frame w s)) + ρ*(tileCharge (D u) N*H^3) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    by_cases short : 16^m ≤ N ∨ 16^m ≤ d
    · refine (sum_le_sum fun w _ => each (move G.frame w s) H hp.le (point _)).trans ?_
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Block.square_card,Nat.cast_pow,
        Nat.cast_pow,Nat.cast_ofNat,mul_left_comm _ ρ H]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (small_tile_cost hH hd len short) hr)
    push Not at short
    have nz : m ≠ 0 := by intro e; rw [e,pow_zero] at short; omega
    have hM : N ≤ wideSide m := by rw [wide_side]; omega
    obtain ⟨op,up⟩ := G.wide_open hl small.1 tc fixed pin card ha hs nz
    obtain ⟨deep,size,span,fit⟩ := wide_room hl (base _ mem).1 ref width pin fixed hu hs nz
    obtain ⟨o,f,E,h,i,read,cov,box⟩ := chart r rfl j _ reg norm hn mem bound hC P ht
      card pin fixed (A u) (by linarith only [ha]) hM deep up op valid (size.trans le)
      top big fit span
    obtain ⟨J,coupled,budget⟩ := local_sync P ht valid (r.a.topBit j) k i read cov box
    obtain ⟨int,total⟩ := tile_budget short.2.le (budget.mono (le_abs_self _))
    let Δ (w : Lattice) (z) := localGap (G.patchGap (G.originAt m s) i z) (inset m+w) d
    have hL : 0 < L := Nat.zero_lt_of_lt i.1.isLt
    have cost (w) (hw : w ∈ Block.square (16^m)) :
        |Z (move G.frame w s)| ≤ ρ*W (move G.frame w s) + ρ*(∫ z, Δ w z ∂J) :=
      each _ _ (integral_nonneg fun _ => localGap_nn ..) fun h =>
        transfer _ h (translation hL (inset m+w) i) J coupled (Δ w) (int w hw)
          (fun _ => localGap_nn ..) fun z _ hv =>
            G.chart_discrepancy op i hL hw z short.2.le hv
    refine (sum_le_sum cost).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (total.trans (large_tile_cost hH hd len N)) hr)
  have result := G.cost_cover hl ref small.1 tc fixed pin card
    (by linarith only [ha] : 150 ≤ A u) Z W (by positivity) localEst
  simp only [Z,W,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr active] at result
  exact result.trans_eq (by unfold K u; ring)

end Orient.Vib.Pinned.Net
