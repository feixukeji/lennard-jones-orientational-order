import Order.ShallowCard

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

def pinMoment (d c : ℝ) :=
  (16384/d+5)^2 * (2*pointConstant*(1+1024/d)/c)

variable {b : Record} {p : Period} {y : b.Space} {l d c C t T : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma partner_moment (hd : 0 < d) (base : d ≤ l) (one : 1 ≤ T)
    (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (A : Frames b)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) :
    Budget (probability (P.energy t)) (fun z => ∑ i, bill p b y T (axesBack A z) i)
      (pinMoment d c * T^3 * b.fixed) := by
  have hl := hd.trans_le base
  have tp := zero_lt_one.trans_le one
  have pc := pointConstant_pos
  have same (z : InputVec b) (i : Fin b.free) :
      ‖axesBack A z i‖ = ‖(flatten b).symm z i‖ := (A i).symm.norm_map _
  simp_rw [bill_sum,same]
  let M := 2*pointConstant*((1+1024/d)*T)/c
  have site (i : Fin b.free) (hi : i ∈ shallow p b y (1024*T)) :
      Budget (probability (P.energy t)) (fun z => ‖(flatten b).symm z i‖^2) M := by
    obtain ⟨x,hx,near⟩ := (mem_filter.mp hi).2
    have nn : 0 ≤ depth p b.K l (y i) :=
      div_nonneg (Real.iInf_nonneg fun _ => p.sep_nonneg _ _) hl.le
    have dep : depth p b.K l (y i) ≤ 1024*T/l := by
      apply div_le_div_of_nonneg_right _ hl.le
      exact (ciInf_le (Finite.bddBelow_range _) (⟨x,hx⟩ : ↥b.K)).trans near.le
    have weight : 1+log (1+depth p b.K l (y i)) ≤ (1+1024/d)*T := by
      have lg := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one nn)
      rw [add_sub_cancel_left] at lg
      refine (add_le_add one (lg.trans (dep.trans
        (div_le_div_of_nonneg_left (by positivity) hd base)))).trans_eq ?_
      ring
    refine (point_variance hl low hq tc buf ok card pin fixed bound hc hC P ht i).mono ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left weight (by positivity))
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hc
        (le_add_of_nonneg_right (by positivity)))
  have radius : 16*(1024*T)/l+5 ≤ (16384/d+5)*T := by
    refine (add_le_add (div_le_div_of_nonneg_left (by positivity) hd base)
      (show (5:ℝ) ≤ 5*T by linarith only [one])).trans_eq ?_
    ring
  have count := (G.shallow_card hl hq card fixed (by positivity : 0 ≤ 1024*T)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) radius 2) (Nat.cast_nonneg _))
  refine (Budget.sum site).mono ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (by unfold M; positivity : 0 ≤ M)).trans_eq ?_
  unfold pinMoment M
  ring

end Orient.Vib.Pinned.Net
