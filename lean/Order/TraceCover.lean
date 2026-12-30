import Order.TileRates
import Order.TileTransfer

/-! Trace integration on translated squares. No global orientation,
choice of a lattice origin or disjoint tiling is required. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q A B : ℝ} {M : ℕ}
  (G : Net b p y l q)

lemma last_empty (hl : 0 < l) (hp : p.L = M*l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (ha : 1 ≤ A) :
    G.eligible A (2*M+1) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
  have h := (mem_filter.mp hs).2.2.resolve_left (Nat.succ_ne_zero _)
  have g : 2*(M:ℝ) < 16^(2*M+1) := by
    have w : 2*M < 16^(2*M+1) := (Nat.lt_succ_self _).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 16) _))
    exact_mod_cast w
  exact g.not_ge ((le_mul_of_one_le_left (by positivity) ha).trans
    (h.trans (depth_upper hl hp pin fixed _).2))

lemma cover_sum (hl : 0 < l) (hp : p.L = M*l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free) (ha : 150 ≤ A)
    (X : G.Sites → ℝ) (β : ℕ → ℝ) (hn : ∀ k, 0 ≤ β k)
    (localEst : ∀ k, ∀ s ∈ G.fringe A k, G.tileValue X k s ≤ β k) :
    ∑ i : Fin b.free, ∑ k : Fin 6, X (G.ext.map i,k) ≤
      ∑ k ∈ range (2*M+1), G.scaleBill A β k := by
  have each (k) (_ : k ∈ range (2*M+1)) :
      G.scaleSum X A k - G.scaleSum X A (k+1) ≤ G.scaleBill A β k :=
    sub_le_iff_le_add'.mpr (G.transfer_scale hl hq tc fixed pin card ha X β k (hn k) (localEst k))
  have empty : G.scaleSum X A (2*M+1) = 0 := by
    rw [scaleSum,G.last_empty hl hp pin fixed (by linarith only [ha] : 1 ≤ A),sum_empty]
  have h := sum_le_sum each
  rw [sum_range_sub',G.scale_zero,empty,sub_zero] at h
  exact h

def traceGap (P : Measure (InputVec b)) (u : ℝ) (s : G.Sites) :=
  (∫ z, ‖G.components false ((flatten b).symm z) s‖^2 ∂P) - u

lemma total_gap {K : InputVec b → ℝ} {P : Measure (InputVec b)}
    (hk : SmoothEnergy K) (law : Boltzmann K P) (u : ℝ) :
    ∑ i : Fin b.free, ∑ k : Fin 6, G.traceGap P u (G.ext.map i,k) =
      6*(fieldMoment P - b.free*u) := by
  have h := (gibbs_second hk law).norm.integrable_sq
  have each (i : Fin b.free) : Integrable (fun z => ‖(flatten b).symm z i‖^2) P := by
    refine h.mono_nonneg (by fun_prop) (.of_forall fun _ => sq_nonneg _) (.of_forall fun z => ?_)
    change _ ≤ ‖z‖^2
    rw [← unflatten_mass]
    exact single_le_sum (f := fun j => ‖(flatten b).symm z j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [traceGap,components,LinearIsometryEquiv.norm_map,at_map,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,sum_sub_distrib]
  rw [← integral_finsetSum _ (fun i _ => each i)]
  simp_rw [unflatten_mass]
  rfl

theorem cover_trace (hl : 0 < l) (hp : p.L = M*l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free) (ha : 150 ≤ A) (hb : 0 ≤ B)
    {K : InputVec b → ℝ} (P : MassPath K) {t : ℝ} (ht : 0 < t) (u : ℝ)
    (localEst : ∀ k, ∀ s ∈ G.fringe A k,
      G.tileValue (G.traceGap (probability (P.energy t)) u) k s ≤ price B t k) :
    P.tr t ≤ b.free*u + (G.tileRates A hb (2*M+1)).total t := by
  have h := G.cover_sum hl hp hq tc fixed pin card ha _ _ (price_nn hb t) localEst
  rw [← G.rates_total A hb,G.total_gap (P.regular ht) (probability_gibbs (P.regular ht))] at h
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left h (by norm_num))

end Orient.Vib.Pinned.Net
