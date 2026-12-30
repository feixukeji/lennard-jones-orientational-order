import Order.ListLog
import Order.MaxPlane
import Order.DifferenceMass
import Order.PointVariance

/-! List moments in the intrinsic ensemble. The mass bound uses only
the two endpoint evaluations, and so needs no chart. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q c C t T B : ℝ} {F : b.Space → ℝ}
  {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}

theorem max_sample (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hT : 0 ≤ T)
    (s : G.Sites) (hB : 0 < B)
    (dual : ∀ v ∈ insert 0 (offsets T), ∀ w, ‖G.sampleMap false s v w‖^2 ≤
      B*(c*G.gradient false ((flatten b).symm w)+2*t*‖w‖^2)) (k : ℕ) :
    ∃ g, Cpl.Budget (probability (P.energy t)) g
      (MaxLinear.planeCost k * (2*listLog T*B)^k) ∧
      ∀ z, 0 < g z ∧ ∀ v ∈ insert 0 (offsets T),
        ‖G.diff false ((flatten b).symm z) s v‖^(2*k) ≤ g z := by
  exact MaxLinear.plane_max _ (G.sampleMap false s) k (P.regular ht)
    (probability_gibbs (P.regular ht)) hB (by linarith only [listLog_ge hT] : 1 ≤ 2*listLog T)
    (log_count hT) (fun v hv z w => (dual v hv w).trans (mul_le_mul_of_nonneg_left
      (lattice_lower bound hc hC P ht z w) hB.le)) (centered_mean_zero P ht)

theorem list_moment (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hT : 0 ≤ T)
    (s : G.Sites) (chart : G.chartAt s (3*listWidth T+1)) (k : ℕ) :
    ∃ g, Cpl.Budget (probability (P.energy t)) g
      (MaxLinear.planeCost k * (768*(listLog T)^2/c)^k) ∧
      ∀ z, 0 < g z ∧ ∀ v ∈ insert 0 (offsets T),
        ‖G.diff false ((flatten b).symm z) s v‖^(2*k) ≤ g z := by
  have h := zero_lt_one.trans_le (listLog_ge hT)
  rw [show 768*(listLog T)^2/c = 2*listLog T*(384*listLog T/c) by ring]
  refine max_sample bound hc hC P ht hT s (by positivity) ?_ k
  intro v hv w
  refine (G.single_log false ((flatten b).symm w) s hT chart hv).trans ?_
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  exact le_add_of_nonneg_right (by positivity)

theorem mass_moment (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hT : 0 ≤ T)
    (s : G.Sites) (k : ℕ) :
    ∃ g, Cpl.Budget (probability (P.energy t)) g
      (MaxLinear.planeCost k * (4*listLog T/t)^k) ∧
      ∀ z, 0 < g z ∧ ∀ v ∈ insert 0 (offsets T),
        ‖G.diff false ((flatten b).symm z) s v‖^(2*k) ≤ g z := by
  rw [show 4*listLog T/t = 2*listLog T*(2/t) by ring]
  refine max_sample bound hc hC P ht hT s (by positivity) ?_ k
  intro v _ w
  refine (G.sample_mass false s v w).trans ?_
  rw [mul_add,show 2/t*(2*t*‖w‖^2) = 4*‖w‖^2 by field_simp; ring]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity)
    (mul_nonneg hc.le (G.gradient_nn _ _)))

end Orient.Vib.Pinned.Net
