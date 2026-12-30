import Orient.Swap.Loc.Ends
import Orient.Swap.Loc.Clear
import Orient.Swap.Loc.SplitEnergy
import Orient.Swap.Loc.Embedding

/-! §6. Uniform refill and strict middle walls on all four supports. -/
noncomputable section
open LJ Set Filter Orient.Concrete
namespace Orient.Swap

theorem refill_uniform : Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → RefillDiscs r j p ν := by
  intro w
  filter_upwards [refill_scale w,test_scale w,local_scale w,rate_scale w,taper_scale w,
    spoke_scale w,wider_scale w,fill_size w] with a rs ts sc rate tc s sw sizes
  intro n v c U _ j hi sp p hp ν ok
  have size := sizes n v U j sp
  have b := period_bounds n sc hp
  exact refill_of_geometry n v c ts sc rate rs hi sp hp ok
    (embedded_discs rs n v ts tc s sw sp size.gap b.2.2.1 fun B F g h =>
      Source.embedding (B := B) ⟨size,b.2.2.2.1,v.2.2.1,g,h⟩)

theorem fill_uniform : Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → Fill r j p ν := by
  intro w
  filter_upwards [refill_uniform w] with a disc
  exact fun n v c U hu j hi sp p hp ν ok => fill_of_discs (disc n v c U hu j hi sp p hp ν ok)

theorem middle_uniform : Uniform D fun r _ => ∀ j, r.Spaced j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, 0 < r.Zo j p ν →
      ∀ q, r.reference j q → q.angle = r.fitAngle j p ν →
        ∀ e ∈ r.seams j p ν, MidFeasible r j p ν e := by
  intro w
  filter_upwards [refill_scale w,local_scale w,wider_scale w,test_scale w,drift_scale w,band_size w]
    with a rs sc sw ts drift bs
  intro n v c U _ j sp p hp ν pos q ref ha e he
  have hq : a.η ≤ q.L := by
    rw [show q.L = a.M j*(run a U).spacing j from ref]
    exact (sc.2.1.trans (le_add_of_nonneg_left (Nat.cast_nonneg j))).trans
      (c.2.2.2.2.2.2.2.2.2 j _ (sp.1 j le_rfl).1)
  have clear := clear_middle (bs n v U j sp) n ts sc c hp pos ref ha
  exact mid_feasible rs n v sw sp (period_bounds n sc hp).2.2.1 hq ref ha
    (physical_charts rs n v c ts drift sp ref ha clear) he

theorem localization_of_mass
    (h : Charts → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
      0 < r.Zo j p ν → ∀ q : Period,
        r.reference j q → q.angle = r.fitAngle j p ν → EndMass r j p q ν) :
    Localization D := by
  apply localization_of_refill_ends
  intro ch w
  filter_upwards [refill_uniform w,middle_uniform w,h ch w] with a refills mid geom
  intro n v c U hu j hi sp g fe p hp ν ok
  refine ⟨refills n v c U hu j hi sp p hp ν ok,fun pos q ref ha => ?_⟩
  exact ends_of_mass (mid n v c U hu j sp p hp ν pos q ref ha)
    (geom n v c U hu j hi sp g fe p hp ν ok pos q ref ha)

end Orient.Swap
