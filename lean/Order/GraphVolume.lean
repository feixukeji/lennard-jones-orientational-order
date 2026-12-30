import Order.GraphComparison
import Order.GraphInput

/-! Integrate the one-sided comparison on all squares. The omitted
constant mode is paid once at low mass, independently of the size of
the reference torus. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

lemma price_mono {B D : ℝ} (h : B ≤ D) (t : ℝ) (j : ℕ) : price B t j ≤ price D t j := by
  unfold price
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (sq_nonneg _))
    (by unfold rate; positivity)

def graphPrice (w : Window) (N : ℕ) (c E : ℝ) (B : ℝ → ℝ) (u : ℝ) :=
  let A := depthFactor w u
  max (boundedPrice N (smallCost N A c E)) (tracePrice c (B (A+4)))

set_option maxHeartbeats 2000000 in
theorem graph_volume (w : Window) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j, r.Input j → a.Valid →
    r.spacing j ∈ interval a.w →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y (r.spacing j) a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ path : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → t ≤ startMass (a.M j) →
    (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y (r.spacing j) →
    r.reference j p → 0 < a.M j → p.L ≤ 16*2^n → R ≤ 2^n/(2*r.spacing j) →
    ∀ L : ℕ, a.M j ≤ L → 8*2^(a.topBit j) ≤ L →
      path.logZ t ≤ b.free*freeLog (regularBase a (r.U j) (a.topBit j) (r.spacing j) k
        (M := L)) (startMass L) + a.C/8*b.depth p (r.spacing j) y + lowCost c*(1+log (a.M j)) := by
  obtain ⟨e,E,he,_,forms⟩ := Mod.complete_forms w
  obtain ⟨B,N,hN,coeff,charts⟩ := graph_comparison w hc he
  let bill := graphPrice w N c E B
  filter_upwards [forms,charts,depth_cost w (fun u => bill u * fringeCost (depthFactor w u)),
    deep_range w,analytic_range w,tight_range w,buffer_range w,chart_buffer w,Mod.warm_box w]
    with a form localChart priceBound depth analytic tc base buf warm
  intro r eq j inp val mem b p y C t R T G k n v bound hC path ht small card pin fixed ok
    ref hm width big L le top
  subst a
  obtain ⟨reg,norm,hn⟩ := graph_input val inp
  have valid := form _ _ reg norm _ mem L (by
    have := one_le_pow₀ (n := r.a.topBit j) (by decide : 1 ≤ (2:ℕ))
    omega)
  let l := r.spacing j
  let A := depthFactor w r.a.deepFactor
  let D := bill r.a.deepFactor
  let τ := regularBase r.a (r.U j) (r.a.topBit j) l k (M := L)
  have hu : 0 ≤ r.a.deepFactor := by linarith only [depth]
  have a150 : 150 ≤ A := by
    unfold A
    linarith only [hu,(depthFactor_large w hu).1]
  have ha : 1 ≤ A := by linarith only [a150]
  have dn : 0 ≤ D := le_trans (tracePrice_pos hc _).le (le_max_right ..)
  have hl : 0 < l := by
    unfold l
    linarith only [valid.margin.gap,valid.margin.eta]
  have hp : p.L = r.a.M j * l := ref
  have low : l ≤ p.L := hp.symm ▸ le_mul_of_one_le_left hl.le (by exact_mod_cast hm)
  have pos : 0 < startMass (r.a.M j) := ht.trans_le small
  let g := G.tileRates A dn (2*r.a.M j+1)
  have budget : g.budget ≤ r.a.C/8*b.depth p l y :=
    (G.rates_budget hl pin ha dn _).trans
      (mul_le_mul_of_nonneg_right priceBound (by unfold Record.depth; positivity))
  refine le_trans (integrate_graph hl hp hm analytic.1 tc buf ok card pin fixed valid.margin
    bound hc hC path ht small (valid.homogeneous (r.a.topBit j) k).toWeight le g ?_)
    (add_le_add (add_le_add le_rfl budget) le_rfl)
  intro u hu'
  have pu := pos.trans_le hu'
  refine G.cover_trace hl hp analytic.1 tc fixed pin card a150 dn path pu (trace τ u) ?_
  intro h s hs
  by_cases short : (16:ℝ)^h ≤ N
  · have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact (bounded_gap hl low analytic.1 tc buf ok card pin fixed bound hc hC path pu a150 hn'
      valid (hm.trans_le le) warm (r.a.topBit j) k h s hs short).trans
        (price_mono (le_max_left ..) _ _)
  have nonzero : h ≠ 0 := by
    intro eq
    apply short
    rw [eq,pow_zero]
    exact_mod_cast (show 1 ≤ N by omega)
  let M := 16^(h+1)
  have size : N ≤ M :=
    (show N ≤ (16:ℕ)^h by exact_mod_cast (lt_of_not_ge short).le).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))
  obtain ⟨deep,upper,limit,span,fit⟩ := tile_room hl (base _ mem).1 hp width pin fixed hu hs nonzero
  have live : 50*M ≤ G.distance s :=
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : 50 ≤ 150+r.a.deepFactor)
      (Nat.cast_nonneg _)).trans deep
  have openP := G.open_of_depth hl analytic.1 tc fixed pin card (N := M)
    (by omega) live
  obtain ⟨o,f,X,Y,i,read,cov,box⟩ := localChart r rfl j _ reg norm hn mem bound hC path pu
    card pin fixed (A+4) (by linarith only [ha]) size deep upper openP valid (limit.trans le)
    top big fit span
  rw [scale_exact] at read cov box
  unfold M at box
  rw [Nat.cast_pow,Nat.cast_ofNat] at box
  have enough : 2*16^h ≤ M := by unfold M; rw [pow_succ]; omega
  exact (square_trace hl hp hm analytic.1 tc buf ok card bound hc hC path hu' pu enough
    openP read valid (limit.trans le) cov (coeff _).1 (coeff _).2 (r.a.topBit j) k box).trans
      (price_mono (le_max_right ..) _ _)

end Orient.Vib.Pinned.Net
