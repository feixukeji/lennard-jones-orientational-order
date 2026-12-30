import Order.SeamSupport
import Order.SeamScale
import Order.SeamLog
import Order.LayoutSmooth
import Order.SeamBits
import Order.RateMixed
import Order.RateWindow
import Order.RateTerms

noncomputable section
open LJ LJ.Local Real Filter Set
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

def endScale (a : Params) (j : ℕ) :=
  Prices a ∧ bitRange a j ∧ 2*a.η ≤ width a j ∧ (∀ i < j, 4*reach a i ≤ width a j) ∧
    Rec.LargeR a ∧ ∀ i k, k ∈ Finset.Icc 1 (12*Nat.clog 2 (a.R i)) → 0 < mesh a (a.R i) k

theorem seam_context (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
      ∀ p q : Period, a.radius j ≤ p.L → (run a U).reference j q → ∀ ν,
      q.angle = (run a U).fitAngle j p ν → 0 < (run a U).Zo j p ν →
      Context a U j p q ν ∧ endScale a j := by
  filter_upwards [prices w, seam_scale w, Rec.large_R w, Rec.strip_positive w,
    band_size w, test_scale w, local_scale w, spacing_gap w, available w]
    with a cost scale large strip size test loc gap av
  intro num valid cold U j sp p q hp ref ν ang pos
  obtain ⟨wide, bits, prior⟩ := scale.2 j
  exact ⟨⟨size num valid U j sp, num, valid, cold, test, loc, sp, hp, ref, ang, pos,
    gap _ (sp.1 j le_rfl).1, av⟩, cost, ⟨scale.1, bits⟩, wide, prior, large, strip num⟩

end Orient.Swap.End
