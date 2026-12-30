import Order.GuardTaylor
import Order.GuardChange

noncomputable section
open LJ Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem difference_transfer {η τ B : ℝ} (he : 0 < η) (ht : 0 < τ) (hb : 0 ≤ B) :
    ∃ A ≥ (1:ℝ), ∀ {a : Params} {l L δ : ℝ} {U : Correction},
      Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z q u v h g : Patch) (D H : ℝ), let V := offsets (B*2^k)
      z 0 = 0 → q 0 = 0 → u 0 = 0 → v 0 = 0 → h 0 = 0 → g 0 = 0 →
      Apart (l+η) z (insert 0 V) → Apart l (z+u) (insert 0 V) →
      0 ≤ D → 0 ≤ H →
      (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      (∀ i ∈ insert 0 V, ‖h i‖ ≤ H) → (∀ i ∈ insert 0 V, ‖g i‖ ≤ H) →
      |listDrift a U V k (z+u) (q+v) h g - listDrift a U V k z q h g| ≤
        A*δ*(4/63:ℝ)^k*D*H := by
  obtain ⟨A,ha,change⟩ := difference_change he ht hb
  obtain ⟨C,_,line⟩ := difference_line he ht hb
  let K := max (2*A) (8*C/η)
  have big : 1 ≤ K := (show 1 ≤ 2*A by linarith only [ha]).trans (le_max_left _ _)
  refine ⟨K,big,?_⟩
  intro a l L δ U mar eta tol hβ reg norm hd k z q u v h g D H V hz hq hu hv hh hg
    sep last dp hp du dv dh dg
  let W := δ*(4/63:ℝ)^k*H
  have wn : 0 ≤ W := by unfold W; positivity
  rw [show K*δ*(4/63:ℝ)^k*D*H = K*D*W by unfold W; ring]
  rcases le_or_gt D (η/4) with small|large
  · refine le_trans (b := 2*A*D*W) ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dp) wn)
    let f (ε : ℝ) := 2*(A*δ*(4/63:ℝ)^k)*(D+ε)*(H+ε)
    have cont : Continuous f := by unfold f; fun_prop
    rw [show 2*A*D*W = f 0 by unfold W f; ring]
    apply ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have ep : 0 < ε := hε
    exact change mar eta tol hβ reg norm hd k z q u v h g (D+ε) (H+ε) hz hq hu hv hh hg
      (apart_along he sep du small) (add_pos_of_nonneg_of_pos dp ep)
      (add_pos_of_nonneg_of_pos hp ep)
      (fun i hi => (du i hi).trans (le_add_of_nonneg_right ep.le))
      (fun i hi => (dv i hi).trans (le_add_of_nonneg_right ep.le))
      (fun i hi => (dh i hi).trans (le_add_of_nonneg_right ep.le))
      (fun i hi => (dg i hi).trans (le_add_of_nonneg_right ep.le))
  have first : Apart l z (insert 0 V) := fun i hi j hj ne =>
    (lt_add_of_pos_right _ he).trans (sep i hi j hj ne)
  have step := line mar eta tol hβ reg norm hd k
  obtain ⟨_,_,_,left,_⟩ := step z q h g H hz hq hh hg first hp dh dg
  obtain ⟨_,_,_,right,_⟩ := step (z+u) (q+v) h g H (by simp [hz,hu]) (by simp [hq,hv])
    hh hg last hp dh dg
  have scale : 2*C ≤ K*D := by
    calc
      2*C = 8*C/η*(η/4) := by field_simp; norm_num
      _ ≤ K*D := mul_le_mul (le_max_right _ _) large.le (by positivity) (zero_le_one.trans big)
  refine (abs_sub _ _).trans ((add_le_add right left).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right scale wn)
  unfold W
  ring

end Orient.Vib.Mod
