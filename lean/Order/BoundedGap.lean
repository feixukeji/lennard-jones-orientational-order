import Order.FreeDisc
import Order.ShallowPrice
import Order.PointMass

/-! For a bounded square it is enough to compare the two marginal
variances with the same Gaussian at large mass. No synchronization
of two drifts is needed in this case. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def smallCost (D A c C : ℝ) :=
  max (2*pointConstant*(1+log (1+16*(A+4)*D+4*D))/c) (6*C+9)

variable {b : Record} {p : Period} {y : b.Space} {l c C t A D : ℝ} {F : b.Space → ℝ}
  {a : Params} {G : Net b p y l a.analytic} {m : ℕ} {I : Finset (TestIndex b m)} {n : ℕ}

lemma site_estimate (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    {s : G.Sites} {d : ℝ} (hd : G.distance s ≤ d) :
    (∫ z, ‖G.components false ((flatten b).symm z) s‖^2 ∂probability (P.energy t)) ≤
      2*pointConstant*(1+log (1+d))/c := by
  have dn := (G.depth_range hl pin s).1
  have lg := log_nonneg (le_add_of_nonneg_right (dn.trans hd) : 1 ≤ 1+d)
  have := pointConstant_pos
  simp only [components,LinearIsometryEquiv.norm_map]
  by_cases active : s.1 ∈ G.ext.active
  · obtain ⟨i,_,e⟩ := mem_image.mp active
    simp only [← e,G.at_map]
    simp only [distance,← e,G.ext.positions] at hd dn
    refine (point_variance hl low hq tc buf ok card pin fixed bound hc hC P ht i).2.trans ?_
    have l₀ := log_nonneg (le_add_of_nonneg_right dn :
      1 ≤ 1+depth p b.K l (y i))
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  simp only [G.at_pin _ _ active,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero]
  positivity

theorem bounded_gap (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (ha : 150 ≤ A) (hd : 1 ≤ D)
    {L : ℕ} {U : Correction} {e E : ℝ}
    (ref : Mod.Valid a U l e E L) (hL : 0 < L) (big : 1000 ≤ a.b*√a.β)
    (top reg k : ℕ) (s : G.Sites) (hs : s ∈ G.fringe A k) (size : (16:ℝ)^k ≤ D) :
    G.tileValue (G.traceGap (probability (P.energy t))
      (trace (regularBase a U top l reg (M := L)) t)) k s ≤
      price (boundedPrice D (smallCost D A c E)) t k := by
  let τ := trace (regularBase a U top l reg (M := L)) t
  let X := G.traceGap (probability (P.energy t)) τ
  have τn : 0 ≤ τ := (ref.homogeneous top reg).toWeight.trace_nn ht
  have kn : 0 ≤ smallCost D A c E :=
    le_trans (by linarith only [ref.forms.hi] : 0 ≤ 6*E+9) (le_max_right ..)
  have point (v) (hv : v ∈ Block.square (16^k)) :
      X (move G.frame v s) ≤ price (boundedPrice D (smallCost D A c E)) t k := by
    let j := move G.frame v s
    apply bounded_price hd kn ht size
    · have len : hex v ≤ 2*16^k := by
        simp only [Block.square,mem_product,mem_Ico] at hv
        unfold hex rad
        omega
      have len' : (hex v:ℝ) ≤ 2*16^k := by exact_mod_cast len
      have near : G.distance j ≤ 16*(A+4)*D+4*D := by
        have lim := (mem_filter.mp hs).2
        rw [pow_succ] at lim
        unfold j
        linarith only [(abs_le.mp (G.distance_gap hl pin s v)).2,len',size,lim,
          mul_le_mul_of_nonneg_left size (by linarith : 0 ≤ A+4)]
      refine (sub_le_self _ τn).trans ((site_estimate hl low hq tc buf ok card pin fixed
        bound hc hC P ht near).trans ?_)
      rw [← add_assoc]
      exact le_max_left ..
    intro high
    exact (sub_le_sub_right (component_variance bound hc hC P ht j) τ).trans
      ((ref.mass_trace hL high big top reg).trans
        (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))
  refine (div_le_iff₀ (by positivity : 0 < ((16:ℝ)^k)^2)).mpr ((sum_le_sum point).trans_eq ?_)
  rw [sum_const,Block.square_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

end Orient.Vib.Pinned.Net
