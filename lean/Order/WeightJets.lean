import Order.WeightGerm
import Order.OldTestJets

noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

theorem weight_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → weightJets a U j d p := by
  obtain ⟨d,site⟩ := pattern_jets w
  obtain ⟨e,old⟩ := old_test_jets w
  refine ⟨8+d+e,?_⟩
  filter_upwards [site,old,weight_of_terms w] with a candidates regular extend'
  intro num v cold U j sp p hp
  have hr : 2 ≤ (a.R j:ℝ) := (show 2 ≤ a.β by linarith [num.big,num.cold]).trans (radius_ge num j)
  apply extend' num v cold U j sp p hp
  let r := run a U
  intro z C A f o F I ok near M sub X
  have dom : ∀ x ∈ C ∪ A, x.1 ∈ p.domain := completion_dom ok
  have points (i) (m : i ∈ I) : F i ∈ support p (C ∪ A) ∧ ‖F i-z‖ ≤ 40*K₀ a*a.R j :=
    ⟨completion_sites ok i m,near i m⟩
  have pattern := candidates num v U j sp p hp z (C ∪ A) M ok.1 dom o F points X
  let G := fun u => carry p I (mobile M u) F
  let Y := fun u => Run.move p (mobile M u) (C ∪ A)
  let ν := fun u => moved r j p z C f.val u
  let H := fun u => if o then regularity a j (G u) (motion (a.R j) (r.spacing j) p (ν u)) *
    detect a j (r.spacing j) p (ν u) (Y u) else 1
  have test : RelativeCut X (a.R j) e H := by
    unfold H G I
    cases o
    · exact fixed_cut X (by linarith) e (right_mem_Icc.mpr zero_le_one)
    exact regular num v cold U j sp p hp z (C ∪ A) C M ok.1 dom
      Finset.subset_union_left sub f.val f.property F points ok.2.2.2.2.2.1 X
  refine (pattern.mul hr test).congr (.of_forall fun u => ?_)
  dsimp only
  rw [chart_term]
  have eq := mobile_channel r sub f p z u
  have union : (moved r j p z C f.val (mobile M u)).2.1 ∪ Run.move p (mobile M u) A = Y u :=
    (Finset.image_union ..).symm
  rw [union]
  change patternWeight _ _ _ z _ _ _ _ * _ = patternWeight _ _ _ z _ _ _ _ * _
  rw [eq]

end Orient.Swap.Jet
