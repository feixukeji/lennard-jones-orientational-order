import Order.GraphMassNorm

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
  {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}

lemma lattice_strong (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (x v : InputVec b) :
    (c+t/6)*G.gradient false ((flatten b).symm v) ≤ Mod.D₂ (P.energy t) x v v := by
  refine le_trans ?_ (lattice_lower bound hc hC P ht x v)
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (G.gradient_mass false v)
    (by positivity : 0 ≤ t/6)).trans_eq (by ring))

theorem strong_wall {k : ℕ} (hk : k ≠ 0) :
    ∃ M > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val) →
        Cpl.Budget (probability (P.energy t))
          (fun x => Radial.strength (Radial.join n) ‖G.operator a i x‖ ^ k)
          (M*exp (-((c+t/6)*a.b^2/18432)*a.β*2^i.2.1.val)) := by
  obtain ⟨M,hM,est⟩ := Mod.wall_moment midpointTransport brascampLieb hk
  refine ⟨M,hM,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ P ht i hi chart
  have pos : 0 < c+t/6 := by positivity
  let d := 64/(a.b^2*a.β*2^i.2.1.val)/(c+t/6)
  have dp : 0 < d := by unfold d; positivity
  have eq : -((c+t/6)*a.b^2/18432)*a.β*2^i.2.1.val = -1/(288*d) := by
    unfold d
    field_simp
    ring
  rw [eq]
  refine est (P.regular ht) (probability_gibbs (P.regular ht)) (centered_mean_zero P ht)
    (remove_intrinsic bound hc hC P ht hi) (Radial.join_mem _) dp.le ?_
  intro x v
  refine (G.contrast_dual hb hβ false chart i.2.2 ((flatten b).symm v)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (lattice_strong bound hc hC P ht x v) dp.le)
  rw [← mul_assoc d, show d*(c+t/6) = 64/(a.b^2*a.β*2^i.2.1.val) from
    div_mul_cancel₀ _ pos.ne']

end Orient.Vib.Pinned.Net
