import Order.VolumeStarGeometry
import Order.VolumeStarTests
import Order.VolumeStarChart

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete StarTransport

theorem isometry_handed (e : Plane ≃ᵢ Plane) : ∃ b, handed e b := by
  rcases Local.cross_isometry e.toRealLinearIsometryEquiv with h|h
  · refine ⟨false,fun x y z => ?_⟩
    rw [← linear_part e x y,← linear_part e x z,h]
    rfl
  refine ⟨true,fun x y z => ?_⟩
  rw [← linear_part e x y,← linear_part e x z,h]
  rfl

theorem star_image {e : Plane ≃ᵢ Plane} {b : Bool} (h : handed e b) (S : Set Plane)
    (l lo hi gap : ℝ) (x : Plane) (y : Fin 6 → Plane) :
    star (e '' S) l lo hi gap (e x) (fun i => e (y (spoke b i))) = star S l lo hi gap x y := by
  exact congrArg₂ (· * ·) (fan h l lo hi x y) (others e b S l gap x y)

theorem trigger_image (e : Plane ≃ᵢ Plane) (a : Params) (l : ℝ) (j : ℕ)
    (S : Set Plane) (x : Plane × Bits) :
    trigger a l j (e '' S) (e x.1,x.2) = trigger a l j S x := by
  obtain ⟨b,h⟩ := isometry_handed e
  have eq (lo hi : ℝ) :
      (∑' y : Fans (e '' S) (e x.1), Concrete.star (e '' S) l lo hi 1.31 (e x.1) y.val) =
        ∑' y : Fans S x.1, Concrete.star S l lo hi 1.31 x.1 y.val := by
    rw [← (fans e b S x.1).tsum_eq]
    exact tsum_congr fun y => star_image h S l lo hi 1.31 x.1 y.val
  unfold trigger
  split
  · rfl
  exact congrArg (fun t : ℝ => 1-t/6) (eq _ _)

theorem length_image (e : Plane ≃ᵢ Plane) (b : Bool) (X : Patch) (v : Lattice) (k : ℕ) :
    (lengths (e ∘ X ∘ axis b) (axis b v) k).Perm (lengths X v k) := by
  have eq : (fun d => (e ∘ X ∘ axis b) (axis b v+d)) =
      e ∘ (fun d => X (v+d)) ∘ axis b := by
    funext d
    simp only [Function.comp_apply,axis_add,axis_inv]
  rw [lengths,lengths,eq]
  exact test_perm e b (fun d => X (v+d)) (one_le_pow₀ (by decide))

namespace StarTransport

lemma factor_image {e : Plane ≃ᵢ Plane} {b : Bool} (h : handed e b)
    (S : Set Plane) (l τ : ℝ) (s : ℕ) (X : Patch) :
    factor (e '' S) l τ s (e ∘ X ∘ axis b) = factor S l τ s X := by
  have inj : Function.Injective (axis b) := (show Function.Involutive (axis b) from axis_inv b).injective
  refine Finset.prod_bij (fun v _ => axis b v) (fun _ hv => (axis_ball b).mpr hv)
    (fun _ _ _ _ eq => inj eq) (fun v hv => ⟨axis b v,(axis_ball b).mpr hv,axis_inv b v⟩) ?_
  intro v _
  simp only [Function.comp_apply,axis_add,axis_eu]
  exact star_image h S _ _ _ _ (X (axis b v)) (fun i => X (axis b v + eu i))

private lemma success_positive (e : Plane ≃ᵢ Plane) (S : Set Plane) (x : Plane)
    {l τ : ℝ} (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000) (b : ℝ) (k : ℕ)
    (on' : 0 < gateOn S l τ x (2^k)) :
    Swap.Jet.success (e '' S) (e x) l τ b k = Swap.Jet.success S x l τ b k := by
  obtain ⟨d,h⟩ := isometry_handed e
  let X := chart S l τ x (2^k)
  let Y := e ∘ X ∘ axis d
  obtain ⟨m,pos⟩ := Rec.Fibre.chart_of_gate hl ht small on'
  have root : Y 0 = e x := by simp only [Y,Function.comp_apply,axis_zero,X,m.1]
  have inj : InjOn Y ↑(Concrete.ball (4*2^k+1)) := by
    intro v hv w hw eq
    have t : axis d v = axis d w := m.2.1 ((axis_ball d).mpr hv) ((axis_ball d).mpr hw)
      (e.injective eq)
    exact (show Function.Involutive (axis d) from axis_inv d).injective t
  have maps : MapsTo Y ↑(Concrete.ball (4*2^k+1)) (e '' S) :=
    fun v hv => ⟨X (axis d v),m.2.2.1 ((axis_ball d).mpr hv),rfl⟩
  have fe : factor (e '' S) l τ (2^k) Y = factor S l τ (2^k) X := factor_image h _ _ _ _ _
  have sy : 0 < factor (e '' S) l τ (2^k) Y := pos.trans_eq fe.symm
  obtain ⟨gy,perm⟩ := positive_patch hl ht small root inj maps sy
  have gx := (positive_patch hl ht small m.1 m.2.1 m.2.2.1 pos).1
  have len : (lengths Y 0 k).Perm (lengths X 0 k) := by
    simpa only [axis_zero] using length_image e d X 0 k
  have prod := ((perm.symm.trans len).map (fun t => wallWeight (Real.sqrt (2^k)*t/b))).prod_eq
  rw [Swap.Jet.success,Swap.Jet.success,gy,fe,gx,prod]

end StarTransport

theorem success_image (e : Plane ≃ᵢ Plane) (S : Set Plane) (x : Plane)
    {l τ : ℝ} (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000) (b : ℝ) (k : ℕ) :
    Swap.Jet.success (e '' S) (e x) l τ b k = Swap.Jet.success S x l τ b k := by
  by_cases on' : 0 < gateOn S l τ x (2^k)
  · exact success_positive e S x hl ht small b k on'
  by_cases there : 0 < gateOn (e '' S) l τ (e x) (2^k)
  · have rev := success_positive e.symm (e '' S) (e x) hl ht small b k there
    rw [Set.image_image,show (fun y => e.symm (e y)) = id from funext e.symm_apply_apply,
      Set.image_id,e.symm_apply_apply] at rev
    exact rev.symm
  have a := le_antisymm (le_of_not_gt on') (le_min zero_le_one (le_max_left _ _))
  have c := le_antisymm (le_of_not_gt there) (le_min zero_le_one (le_max_left _ _))
  rw [Swap.Jet.success,Swap.Jet.success,a,c,zero_mul,zero_mul]

end Orient.Evo.Volume
