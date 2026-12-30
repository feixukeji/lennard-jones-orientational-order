import Order.PhysicalFamily

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {m : ℕ} {a : Params} {I : Finset (TestIndex b m)} {n : ℕ} {F : b.Space → ℝ}

lemma wall_curvature (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (x v : InputVec b) :
    (∑ i ∈ I, Mod.D₂ (Mod.penalty (Radial.join n)) (G.operator a i x)
      (G.operator a i v) (G.operator a i v)) ≤ Mod.D₂ (P.energy t) x v v := by
  have smooth := (G.lattice_bounds bound hc hC a n I).1
  obtain ⟨base,_,est⟩ := Net.bounded bound hc hC (flatten b).symm.toContinuousLinearMap
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe] at base est
  have sm (i : TestIndex b m) (_ : i ∈ I) := (G.fee_bound a n i).1
  rw [centered_hessian P ht smooth]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  unfold lattice
  rw [Mod.hess_add base (ContDiff.sum sm), Mod.hess_sum _ _ sm]
  have nn := (mul_nonneg hc.le (G.gradient_nn _ _)).trans (est x v).1
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left nn)
  exact sum_congr rfl fun i _ =>
    (Mod.hess_comp (Mod.penalty_smooth (Radial.join_mem n)) (G.operator a i) x v).symm

lemma wall_mixed (n : ℕ) (x v z : Vec 4) :
    let H := Mod.D₂ (Mod.penalty (Radial.join n)) x
    (H v z)^2 ≤ H v v * H z z := by
  intro H
  have hc := Radial.join_mem n
  have sm := Mod.penalty_smooth (E := Vec 4) hc
  have sym : H z v = H v z := (sm.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) z v
  obtain ⟨_,h⟩ := Radial.curvature hc.2
  have quad (t : ℝ) : 0 ≤ H z z * (t*t) + (2*H v z)*t + H v v := by
    have nn : 0 ≤ H (v+t • z) (v+t • z) := (Mod.penalty_hessian hc h x _).1.1
    refine nn.trans_eq ?_
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, sym]
    ring
  have disc := discrim_le_zero quad
  unfold discrim at disc
  linarith only [disc]

end Orient.Vib.Pinned.Net
