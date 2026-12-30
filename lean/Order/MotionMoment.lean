import Order.GuardRead

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t T : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites}

def momentFactor (c : ℝ) := 1 + MaxLinear.planeCost 1 * (16*pointConstant/c)

lemma motion_moment (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (hT : 0 ≤ T) (deep : 12*(listWidth T:ℝ) ≤ G.distance s) :
    Budget (probability (P.energy t)) (G.motionSize θ T s)
      (momentFactor c * listLog T * G.patchBill θ s (listWidth T)) := by
  have sub : insert 0 (offsets T) ⊆ ball (listWidth T) :=
    fun _ hv => Rec.Fibre.in_ball.mpr (list_distance hv)
  obtain ⟨g,pay,major⟩ := G.angle_moment hl low hq tc buf ok card pin fixed θ
    bound hc hC P ht deep _ sub (by linarith only [listLog_ge hT] : 1 ≤ 2*listLog T)
    (log_count hT) 1
  let B := G.patchBill θ s (listWidth T)
  have := (probability_gibbs (P.regular ht)).1
  have base : Budget (probability (P.energy t)) (fun _ => B) (listLog T * B) := by
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact le_mul_of_one_le_left (G.patchBill_nn ..) (listLog_ge hT)
  have upper (z) : G.motionSize θ T s z ≤ B + g z := by
    unfold motionSize
    exact add_le_add le_rfl (sup'_le _ _ fun v hv => (major z).2 v hv)
  have cont : Continuous (G.motionSize θ T s) := by
    unfold motionSize shiftRead
    simp_rw [← G.tiltMap_apply]
    exact continuous_const.add (Continuous.finset_sup'_apply
      (f := fun v z => ‖G.tiltMap θ s v z‖^2) (insert_nonempty _ _)
      (fun v _ => (G.tiltMap θ s v).continuous.norm.pow 2))
  have total := base.add pay
  refine (total.major (total.1.mono_nonneg cont.aestronglyMeasurable
    (.of_forall (G.motionSize_nn θ T s)) (.of_forall upper)) upper).mono ?_
  exact le_of_eq (by unfold momentFactor B; ring)

end Orient.Vib.Pinned.Net
