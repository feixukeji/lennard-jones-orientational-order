import Order.IntrinsicWalls
import Order.CenteredWall

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Pinned.Net
open FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
  {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}

theorem lattice_lower (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (x z : InputVec b) :
    c*G.gradient false ((flatten b).symm z) + 2*t*‖z‖^2 ≤ Mod.D₂ (P.energy t) x z z := by
  obtain ⟨s,_,est⟩ := G.lattice_bounds bound hc hC a n I
  rw [centered_hessian P ht s]
  exact add_le_add (est x z).1 le_rfl

theorem remove_intrinsic (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) {i} (hi : i ∈ I) :
    ConvexOn ℝ Set.univ (fun x => P.energy t x - Mod.penalty (Radial.join n)
      (G.operator a i x)) := by
  have smooth := (G.lattice_bounds bound hc hC a n I).1
  have sm := (G.fee_bound a n i).1
  change ConvexOn ℝ Set.univ (fun x => P.energy t x - G.fee a n i x)
  apply Mod.convex ((P.regular ht).1.sub sm)
  intro x v
  rw [Mod.hess_sub (P.regular ht).1 sm,centered_hessian P ht smooth]
  exact sub_nonneg.mpr ((G.erase_wall bound hc hC a n I i hi x v).trans
    (le_add_of_nonneg_right (by positivity)))

theorem intrinsic_moment (tr : MidpointTransport) (bl : BrascampLieb) {k : ℕ} (hk : k ≠ 0) :
    ∃ M > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ i ∈ I, ∀ r ≥ (0:ℝ),
      (∀ v, ‖G.contrast a false (G.root i.1) i.2.1.val i.2.2 v‖^2 ≤ r*(c*G.gradient false v)) →
      Cpl.Budget (probability (P.energy t))
        (fun x => Radial.strength (Radial.join n) ‖G.operator a i x‖ ^ k)
        (M*exp (-1/(288*r))) := by
  obtain ⟨M,hM,est⟩ := Mod.wall_moment tr bl hk
  refine ⟨M,hM,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC P ht i hi r hr dual
  refine est (P.regular ht) (probability_gibbs (P.regular ht)) (centered_mean_zero P ht)
    (remove_intrinsic bound hc hC P ht hi) (Radial.join_mem _) hr ?_
  intro x z
  exact (dual ((flatten b).symm z)).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (lattice_lower bound hc hC P ht x z)) hr)

end Orient.Vib.Pinned.Net
