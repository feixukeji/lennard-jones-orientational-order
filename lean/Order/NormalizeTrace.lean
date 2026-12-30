import Order.GraphSupport
import Order.TorusSupport
import Order.LowGraph
import Order.IntrinsicZero

/-! One-sided integration. The reference period can be arbitrarily
large. Only the graph needs a point bound below its own inverse area. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter Topology
namespace Orient.Vib

theorem MassPath.integrate_torus {n L : ℕ} {K : Vec (n*2) → ℝ} {s : ℝ}
    {w : Field L → ℝ} (P : MassPath K) (hk : ContDiff ℝ 2 K)
    (zero : K 0 = 0) (pos : ∀ x v, 0 ≤ Mod.D₂ K x v v) (hw : Weight w)
    (hl : 0 < L) (hs : 0 < s) {ι : Type} [Fintype ι] (g : GroupRates ι)
    (cmp : ∀ t, s ≤ t → P.tr t ≤ n*trace w t + g.total t) :
    P.logZ s ≤ n*freeLog w s + g.budget := by
  have supp : SupportsTrace (fun t => n*freeLog w t) (fun t => n*trace w t) s := by
    intro x hx y hy
    rw [← mul_sub,mul_left_comm (y-x)]
    exact mul_le_mul_of_nonneg_left (hw.supports hs _ hx _ hy) (Nat.cast_nonneg _)
  apply g.integrate hs (P.support hs) supp cmp
  intro ε he
  have limit := ((hw.large_mass hl).const_sub (log π)).const_mul (n:ℝ)
  rw [normalizer_eq,sub_self,mul_zero] at limit
  obtain ⟨t,ht,cost⟩ := ((eventually_ge_atTop s).and
    (limit.eventually (gt_mem_nhds he))).exists
  have pt := hs.trans_le ht
  have upper := P.gaussian_tangent hk zero pos pt
  rw [log_div pi_pos.ne' pt.ne'] at upper
  change n*(log π-(freeLog w t + log t)) < ε at cost
  exact ⟨t,ht,by linarith only [upper,cost]⟩

namespace Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l c C t R T : ℝ} {M L : ℕ}
  {a : Params} {G : Net b p y l a.analytic} {m : ℕ} {I : Finset (TestIndex b m)}
  {v : Copies b} {U : Correction} {n k : ℕ}

include G in
lemma Net.packing_ratio (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (card : (b.placed p y).card = b.fixed+b.free) :
    (b.free:ℝ)/(M:ℝ)^2 ≤ 53^2 := by
  have h := Rec.period_count (by positivity : 0 < l/4)
    (by have := p.pos; positivity : 0 ≤ 3*p.L) (G.free_apart hl hq card) (z := 0)
    (fun i _ => (Rec.diameter p _ _).trans_lt (by linarith only [p.pos]))
  rw [card_univ,Fintype.card_fin,hp,show 4*(3*((M:ℝ)*l))/(l/4) = 48*M by field_simp; ring] at h
  rw [div_le_iff₀ (by positivity),← mul_pow]
  exact h.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [show (1:ℝ) ≤ M by exact_mod_cast hm]) _)

def lowCost (c : ℝ) := 53^2*(pointConstant/c)*3

lemma lowCost_pos (hc : 0 < c) : 0 < lowCost c := by
  have := pointConstant_pos
  unfold lowCost
  positivity

lemma Net.low_cost (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    {F : b.Space → ℝ} (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hs : t ≤ startMass M) :
    P.logZ t ≤ P.logZ (startMass M) + lowCost c*(1+log M) := by
  refine (Net.low_graph hl hp hm hq tc buf ok card pin fixed bound hc hC P ht hs).trans
    (add_le_add le_rfl ?_)
  have one : (1:ℝ) ≤ M := by exact_mod_cast hm
  have logs : 1+log (1+2*(M:ℝ)) ≤ 3*(1+log M) := by
    have a := log_le_log (by positivity) (by linarith only [one] : 1+2*(M:ℝ) ≤ 3*M)
    rw [log_mul (by norm_num) (by positivity)] at a
    linarith only [a,log_nonneg one,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [lowCost,mul_assoc _ 3]
  have := pointConstant_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_right (G.packing_ratio hl hp hm hq card)
    (by positivity)) logs (add_nonneg zero_le_one
    (log_nonneg (le_add_of_nonneg_right (by positivity)))) (by positivity)

theorem Net.integrate_graph (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (mar : Margin a l) (bound : G.bounds false c C (G.smoothEnergy false a U R T v n))
    (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice (G.smoothEnergy false a U R T v n) a k I))
    (ht : 0 < t) (hs : t ≤ startMass M)
    {w : Field L → ℝ} (hw : Weight w) (le : M ≤ L) {ι : Type} [Fintype ι] (g : GroupRates ι)
    (cmp : ∀ u, startMass M ≤ u → P.tr u ≤ b.free*trace w u + g.total u) :
    P.logZ t ≤ b.free*freeLog w (startMass L) + g.budget + lowCost c*(1+log M) := by
  obtain ⟨sm,_,hess⟩ := G.lattice_bounds bound hc hC a k I
  have large := hm.trans_le le
  have lhs : 0 < startMass L := by unfold startMass; positivity
  have rhs : startMass L ≤ startMass M := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have mono : freeLog w (startMass M) ≤ freeLog w (startMass L) := by
    have line := hw.supports lhs _ rhs _ le_rfl
    exact sub_nonpos.mp (line.trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr rhs) (hw.trace_nn (lhs.trans_le rhs))))
  have high := P.integrate_torus sm (G.lattice_zero mar U R T v n k I) (fun x z =>
    (mul_nonneg hc.le (G.gradient_nn _ _)).trans (hess x z).1) hw large (ht.trans_le hs) g cmp
  exact (Net.low_cost hl hp hm hq tc buf ok card pin fixed bound hc hC P ht hs).trans
    (add_le_add (high.trans (add_le_add (mul_le_mul_of_nonneg_left mono
      (Nat.cast_nonneg _)) le_rfl)) le_rfl)

end Pinned
end Orient.Vib
