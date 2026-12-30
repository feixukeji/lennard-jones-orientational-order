import Order.RotationTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem pair_spin_test (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} {G : Net b p y l a.analytic} {F : b.Space → ℝ} {n m : ℕ}
      {I : Finset (TestIndex b m)}, G.bounds false c C F → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ (θ : G.Angles) {v : Lattice}, v ≠ 0 →
      ∀ (D : Finset G.Sites) (ρ : ℝ), 0 < ρ → (∀ s ∈ D, ρ ≤ G.distance s) →
      ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      let μ := probability (P.energy t)
      let f := fun z => ∑ s ∈ D, G.pairScore θ s v z u
      MemLp f 2 μ ∧ varianceCost μ f ≤
        (K/‖pt v‖^6)^2 * (∑ s ∈ D, G.patchBill θ s (hex v))/ρ^2 := by
  obtain ⟨B,hB,score⟩ := pair_score w
  refine ⟨8*B/√c,by positivity,?_⟩
  filter_upwards [score] with a est
  intro l mem b p y C t G F n m I bound hC P ht θ v hv D ρ hρ deep u small μ f
  have each (s : G.Sites) := est l mem G θ s hv u
  have sm : ContDiff ℝ 1 f := ContDiff.sum fun s _ => (each s).1
  have second := gibbs_second (P.regular ht) (probability_gibbs (P.regular ht))
  have sq : MemLp f 2 μ := by
    unfold f
    exact memLp_finsetSum D fun s _ => (each s).2.1 μ second
  let W := ∑ s ∈ D, G.patchBill θ s (hex v)
  let X (s : G.Sites) := ‖G.shiftRead θ s u v‖
  have shift : (∑ s ∈ D, X s^2) ≤ 16*W/ρ^2 := by
    unfold W
    rw [mul_sum,sum_div]
    exact sum_le_sum fun s hs => G.shift_small θ u small (deep s hs) hρ (le_refl (hex v))
  have wn : 0 ≤ W := sum_nonneg fun s _ => G.patchBill_nn ..
  have one : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
  have vp := zero_lt_one.trans_le one
  have len : 2*(hex v:ℝ)^2 ≤ 4*‖pt v‖^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (route_length v) 2,sq_nonneg ‖pt v‖]
  let A := (B/‖pt v‖^8)^2 * (16*W/ρ^2)
  have ha : 0 ≤ A := by unfold A; positivity
  have dual (x z : InputVec b) :
      (fderiv ℝ f x z)^2 ≤ A*(4*‖pt v‖^2)*G.gradient false ((flatten b).symm z) := by
    let Y (s : G.Sites) := ‖G.naturalRead s z v‖
    have path : (∑ s ∈ D, Y s^2) ≤ 4*‖pt v‖^2*G.gradient false ((flatten b).symm z) := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => sq_nonneg _)).trans ?_
      exact (G.route_energy false ((flatten b).symm z) v).trans
        (mul_le_mul_of_nonneg_right len (G.gradient_nn ..))
    have slope : |fderiv ℝ f x z| ≤ B/‖pt v‖^8 * ∑ s ∈ D, X s*Y s := by
      unfold f
      rw [fderiv_fun_sum (A := fun s x => G.pairScore θ s v x u)
        (fun s _ => (each s).1.differentiable_one x),_root_.sum_apply,mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => ?_)
      rw [← mul_assoc]
      exact (each s).2.2 x z
    have cs := (sum_mul_sq_le_sq_mul_sq D X Y).trans
      (mul_le_mul shift path (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) slope 2).trans ?_
    rw [mul_pow,mul_assoc A]
    exact (mul_le_mul_of_nonneg_left cs (sq_nonneg (B/‖pt v‖^8))).trans_eq
      (mul_assoc _ _ _).symm
  refine ⟨sq,(gradient_variance bound hc hC P ht sm sq (by positivity) dual).trans ?_⟩
  have grow : 4*‖pt v‖^2 ≤ 4*‖pt v‖^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 2 ≤ (4:ℕ))) (by norm_num)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left grow ha) hc.le).trans_eq ?_
  rw [div_pow (8*B/√c),div_pow (8*B),Real.sq_sqrt hc.le]
  unfold A W
  field_simp
  ring

end Orient.Vib.Pinned.Net
