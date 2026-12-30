import Statement
import LJCheck
import LJLow.GinA
import Order.Consequences
import Order.Static
import Order.Transfer
import Order.Exchange
import Orient.PerLim
import Orient.Rigid
import Orient.Couple
import Orient.Vib.Coupling
import Order.DirectedPairs
import Order.Stability
import Order.Vibration
import Orient.Vib.Gra.Hat
import Order.StripMetric
import Order.Thinning
import Orient.Design.Timing
import Orient.Design.Boundary
import Orient.Design.Walls
import Orient.Design.Closure
import Orient.Evo.Lower
import Orient.Rec.Absorb
import Orient.Rec.Increment
import Order.Coding
import Order.EarlyRare
import Order.Total
import Order.Localization
import Order.FiniteOrder
import Orient.Rec.Colours
import Orient.Rec.Tests

open MeasureTheory Filter Topology LJ LJ.Local
noncomputable section
namespace Orient

/-- Corollary 9.1 holds for every Gibbs state in the indicated range. -/
theorem corollary91 {m n β μ : ℝ} {P : Measure Config}
    (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P) :
    NoPosition P :=
  no_position hn hm hb hP

/-- The local DLR specification is independent of the shape of the
observation window. -/
theorem bounded_windows {m n β μ : ℝ} {P : Measure Config}
    (hn : 6 ≤ n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P) :
    SunHu.Spec.BorelDLR ⟨m,n,hn,hm⟩ β μ P ∧ SunHu.Moments.All P ∧
    SunHu.AbsoluteField ⟨m,n,hn,hm⟩ P := by
  let p : SunHu.Powers := ⟨m,n,hn,hm⟩
  have g := (gibbs_iff hn hm hb).mp hP
  have st := Exp.gibbsStationary m n β μ p.n_gt hm hb P hP
  exact ⟨SunHu.Spec.bounded_dlr (p := p) g st hb,SunHu.Moments.local_moments (p := p) g st hb,
    (SunHu.Cutoff.root_decay (p := p) g st hb).mono fun X e z =>
      (SunHu.Cutoff.Decays.vsum X e z).abs⟩

theorem rotate_mark {ℓ q : ℝ} (hl : 0 < ℓ) (hq : q ≤ 1/100)
    (θ : ℝ) (S : Config) (x : Plane) (hx : x ∈ S.val) :
    mark ℓ q (rotate θ S).val (rotP θ x) =
      Complex.exp (θ*Complex.I)^6 * mark ℓ q S.val x := by
  rw [mark_eq hl hq (rotate θ S) _ (Set.mem_image_of_mem _ hx),mark_eq hl hq S _ hx]
  exact SunHu.b_rotate θ ℓ q S x

theorem uniform_limits : UniformLimits := by
  intro m n hn hm l u he hu
  let b : SunHu.Powers := ⟨m,n,hn,hm⟩
  obtain ⟨ρ,hρ,h⟩ := SunHu.Droplet.density_lower (p := b) (lo := l) he
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨ρ^2,max 1 B,by positivity,lt_max_of_lt_left one_pos,?_⟩
  intro β hb μ hμ
  obtain ⟨d,bp⟩ := hB β ((le_max_right _ _).trans hb)
  obtain ⟨t,⟨ht,eq⟩,_⟩ := Exp.exists_unique_t b.n_gt hm (he.trans_le hμ.1)
  refine ⟨t,ht,eq,Exp.gibbsExists m n β μ b.n_gt hm bp,fun P hP => ?_⟩
  have := hP.prob
  have dense (Q : Measure Config) (g : Exp.IsGibbs m n β μ Q) : ρ ≤ ∫ S, N 0 S ∂Q := by
    have s := Exp.gibbsStationary m n β μ b.n_gt hm bp Q g
    have a := (gibbs_iff hn hm bp).mp g
    rw [← particle_count]
    exact d μ hμ.1 Q a (SunHu.Cutoff.stationary_tail (p := b) a s bp)
  have lo : ρ^2 ≤ ∫ S, (P[N 0 | tail] S)^2 ∂P := by
    have i := ((N_lp b.n_gt hm bp hP).condExp (m := tail) one_le_two).integrable_sq
    have le := integral_mono_ae (integrable_const (μ := P) (ρ^2)) i
      ((density_tail b.n_gt hm bp hP dense).mono fun _ a => pow_le_pow_left₀ hρ.le a 2)
    simpa using le
  refine ⟨Exp.gibbsStationary _ _ _ _ b.n_gt hm bp _ hP,corollary91 b.n_gt hm bp hP,
    hρ.trans_le (dense P hP),fun q => ?_⟩
  obtain ⟨a,e,nn,le⟩ := limits b.n_gt hm bp hP (Exp.ell m n t) q
  have dp := (sq_pos_of_pos hρ).trans_le lo
  exact ⟨_,_,a,e,lo,div_nonneg nn dp.le,(div_le_one dp).mpr le⟩

/-- Adding all the compatible marks to the same state does not change
the existence question. -/
theorem simultaneous_marks : Full ↔ Main := full_iff

/-- Theorem 1.1. All constants are uniform on the chemical potential
interval, and both order bounds hold in one stationary Gibbs state. -/
theorem theorem11 : Main :=
  main_of_finite finite_order periodicLimit starEstimate

/-- The same state works simultaneously for all compatible marks. -/
theorem theorem11_full : Full := simultaneous_marks.mpr theorem11

end Orient
