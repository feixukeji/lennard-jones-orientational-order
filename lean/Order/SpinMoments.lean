import Order.WallMotion

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {N : ℕ}

def tiltMap (θ : G.Angles) (s : G.Sites) (v : Lattice) : InputVec b →L[ℝ] Plane :=
  ((G.localAxes θ s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((G.sampleMap true s v).comp ((flatten b).toContinuousLinearMap.comp
      (axesBack (G.toFrames θ))))) - G.sampleMap false s v

lemma tiltMap_apply (θ : G.Angles) (s : G.Sites) (v : Lattice) (z : InputVec b) :
    G.tiltMap θ s v z = G.misalignment θ s v z := by
  change G.localAxes θ s (G.diff true ((flatten b).symm (flatten b (axesBack (G.toFrames θ) z)))
    s v) - G.sampleMap false s v z = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma angle_moment (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (deep : 12*N ≤ G.distance s) (S : Finset Lattice) (sub : S ⊆ ball N)
    {L : ℝ} (hL : 1 ≤ L) (count : (S.card:ℝ) ≤ exp L) (k : ℕ) :
    ∃ g, Budget (probability (P.energy t)) g
      (MaxLinear.planeCost k * (L*(8*pointConstant * G.patchBill θ s N / c))^k) ∧
      ∀ z, 0 ≤ g z ∧ ∀ v ∈ S, ‖G.misalignment θ s v z‖^(2*k) ≤ g z := by
  have point (v) (hv : v ∈ S) (w : InputVec b) :
      ‖G.misalignment θ s v w‖^2 ≤
        8*pointConstant * G.patchBill θ s N * G.gradient false ((flatten b).symm w) :=
    G.angle_point hl low hq tc buf ok card pin fixed θ false w deep (Rec.Fibre.in_ball.mp (sub hv))
  have hp := probability_gibbs (P.regular ht)
  rcases (G.patchBill_nn θ s N).eq_or_lt with zero | pos
  · have := hp.1
    refine ⟨fun _ => (0:ℝ)^k, ⟨integrable_const _, ?_⟩, fun z => ⟨by positivity, fun v hv => ?_⟩⟩
    · rw [integral_const, probReal_univ, one_smul, ← zero, mul_zero, zero_div, mul_zero]
      cases k with
      | zero => norm_num [MaxLinear.planeCost, MaxLinear.cost]
      | succ k => simp
    have vanish := point v hv z
    rw [← zero, mul_zero, zero_mul] at vanish
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) vanish k
  let B := 8*pointConstant * G.patchBill θ s N / c
  have hB : 0 < B := by
    have := pointConstant_pos
    unfold B
    positivity
  have dual (v) (hv : v ∈ S) (x w : InputVec b) :
      ‖G.tiltMap θ s v w‖^2 ≤ B * Mod.D₂ (P.energy t) x w w := by
    rw [G.tiltMap_apply]
    refine (point v hv w).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (lattice_lower bound hc hC P ht x w) hB.le))
    rw [mul_add, ← mul_assoc B, show B*c = 8*pointConstant * G.patchBill θ s N from
      div_mul_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨g,pay,major⟩ := MaxLinear.plane_max S (G.tiltMap θ s) k (P.regular ht)
    hp hB hL count dual (centered_mean_zero P ht)
  refine ⟨g,pay,fun z => ⟨(major z).1.le, fun v hv => ?_⟩⟩
  exact (G.tiltMap_apply θ s v z) ▸ (major z).2 v hv

end Orient.Vib.Pinned.Net
