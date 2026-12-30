import Order.VolumeStarDefs

/-! Evaluate a gate and its tests on any positive local placement.
Zero padding is necessary even when the original chart was padded:
an affine isometry may move the zero vector. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.StarTransport
open Concrete Swap.Jet

lemma positive_patch {S : Set Plane} {l τ : ℝ} {x : Plane} {k : ℕ} {P : Patch}
    (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000)
    (root : P 0 = x) (inj : InjOn P ↑(Concrete.ball (4*2^k+1)))
    (maps : MapsTo P ↑(Concrete.ball (4*2^k+1)) S) (pos : 0 < factor S l τ (2^k) P) :
    gateOn S l τ x (2^k) = factor S l τ (2^k) P ∧
      (lengths P 0 k).Perm (lengths (chart S l τ x (2^k)) 0 k) := by
  have on' : 0 < gateOn S l τ x (2^k) := by
    by_contra off
    exact pos.ne' (Orbit.factor_off hl ht small root inj maps off)
  let W : Patch := fun v => if v ∈ Concrete.ball (4*2^k+1) then P v else 0
  have read (v) (hv : v ∈ Concrete.ball (4*2^k+1)) : W v = P v := ite_eq_left hv
  have m : W ∈ placements S x (2^k) := by
    refine ⟨(read _ (Rec.Fibre.zero_mem _)).trans root,?_,?_,fun _ hv => ite_eq_right hv⟩
    · intro v hv w hw e
      rw [read v hv,read w hw] at e
      exact inj hv hw e
    intro v hv
    rw [read v hv]
    exact maps hv
  have eq : factor S l τ (2^k) W = factor S l τ (2^k) P := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [read _ (Orbit.inner_mem hv),show (fun i => W (v+eu i)) = (fun i => P (v+eu i)) from
      funext fun i => read _ (Rec.Fibre.step_mem hv i)]
  have frame := Rec.Fibre.frame_of_factor hl ht small m (eq.trans_ne pos.ne')
  refine Orbit.factor_on_frame hl ht small frame (T := id) (fun _ h => h) ?_
    (fun v hv => (read v hv).symm) root on'
  intro u _ v _
  simp

end Orient.Evo.Volume.StarTransport
