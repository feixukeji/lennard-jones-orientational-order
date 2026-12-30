import Orient.Swap.Raw.Point
import Orient.Swap.Convolution
import Order.LocalHJetsEstimate

noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Jet
open Concrete

theorem localH_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ z ∈ p.domain,
    ∀ C A : Cloud, separated p a.η (C ∪ A) → Disjoint C A →
      (∀ x ∈ C ∪ A, x.1 ∈ p.domain) →
      (∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) →
      ∀ X : Cloud, ∀ (f : Patch) (moving : Bool),
        let r := run a U
        Bound X 8 (fun u => r.localH j p (moved r j p z C f u)
          (if moving then Run.move p u A else A)) ((a.R j:ℝ)^d) := by
  obtain ⟨M,hm,shape,cut⟩ := LocalBound.profiles
  refine ⟨73,?_⟩
  filter_upwards [refill_scale w,LocalBound.large w M] with a s large
  intro n v _ U _ j hi _ p hp z _ C A hs dis dom near X f moving r
  exact LocalBound.estimate s n v hi hm shape cut large hp hs dis dom near moving X

end Orient.Swap.Jet
