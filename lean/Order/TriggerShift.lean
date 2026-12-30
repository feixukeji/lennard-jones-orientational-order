import Order.StarShift
import Orient.Swap.Loc.Range

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

lemma trigger_shift {a : Params} {l : ℝ} {i : ℕ} (S : Set Plane) (x z : Plane) (σ : Bits) :
    trigger a l i (view S z) (x-z,σ) = trigger a l i S (x,σ) := by
  let W (A : Set Plane) (u : Plane) := {f : Fin 6 → Plane // Function.Injective f ∧
    ∀ i, f i ∈ A ∧ f i ≠ u}
  let E : W S x ≃ W (view S z) (x-z) :=
    { toFun := fun f => ⟨fun k => f.val k-z,
        fun _ _ h => f.property.1 (sub_left_inj.mp h),fun k =>
        ⟨by simp only [view,mem_ofPred_eq,sub_add_cancel]; exact (f.property.2 k).1,
          fun h => (f.property.2 k).2 (sub_left_inj.mp h)⟩⟩
      invFun := fun f => ⟨fun k => f.val k+z,
        fun _ _ h => f.property.1 (add_right_cancel h),fun k =>
          ⟨(f.property.2 k).1,fun h => (f.property.2 k).2 (eq_sub_iff_add_eq.mpr h)⟩⟩
      left_inv := fun f => Subtype.ext (funext fun _ => sub_add_cancel ..)
      right_inv := fun f => Subtype.ext (funext fun _ => add_sub_cancel_right ..) }
  have eq (lo hi : ℝ) :
      (∑' f : W (view S z) (x-z), Concrete.star (view S z) l lo hi 1.31 (x-z) f.val) =
      ∑' f : W S x, Concrete.star S l lo hi 1.31 x f.val := by
    rw [← E.tsum_eq]
    exact tsum_congr fun f => star_shift S x z f.val
  unfold trigger
  split
  · rfl
  exact congrArg (fun b : ℝ => 1-b/6) (eq _ _)

lemma shifted_trigger {a : Params} {i : ℕ} {l : ℝ} {x y : Plane} {S T : Set Plane}
    (hl : 0 < l) (t : TestScale a) (h : nearView S T x y (2*l)) (σ : Bits) :
    trigger a l i S (x,σ) = trigger a l i T (y,σ) := by
  rw [← trigger_shift S x x,← trigger_shift T y y,sub_self,sub_self]
  apply trigger_eq hl t.τ.1 t.τ.2
  intro b hb
  rw [sub_zero] at hb
  exact h b hb

lemma shifted_star {l lo hi gap : ℝ} {S T : Set Plane} {x y : Plane}
    {f g : Fin 6 → Plane} (hl : 0 < l) (hg : gap < 1.34)
    (h : nearView S T x y (2*l)) (eq : ∀ k, f k-x = g k-y) :
    Concrete.star S l lo hi gap x f = Concrete.star T l lo hi gap y g := by
  rw [← star_shift S x x,← star_shift T y y,sub_self,sub_self,funext eq]
  apply star_eq hl hg
  intro b hb
  rw [sub_zero] at hb
  exact h b hb

end Orient.Swap.End
