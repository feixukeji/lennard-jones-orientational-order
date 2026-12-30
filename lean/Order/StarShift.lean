import Orient.Swap.Loc.Stars
import Order.FrameCompare
import Orient.Rec.Fibre.ChartEvents
import Orient.Rec.Fibre.Tests

/-! Star weights depend only on a translated neighbourhood. All
arguments of the product outside this neighbourhood are equal to one. -/
noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete Rec.Fibre

def view (S : Set Plane) (x : Plane) := {z | z+x ∈ S}

lemma star_shift {l lo hi gap : ℝ} (S : Set Plane) (x z : Plane) (f : Fin 6 → Plane) :
    Concrete.star (view S z) l lo hi gap (x-z) (fun i => f i-z) =
      Concrete.star S l lo hi gap x f := by
  let E : view S z ≃ S :=
    { toFun := fun p => ⟨p.val+z,p.property⟩
      invFun := fun p => ⟨p.val-z,by simp [view,p.property]⟩
      left_inv := fun p => Subtype.ext (add_sub_cancel_right ..)
      right_inv := fun p => Subtype.ext (sub_add_cancel ..) }
  simp only [Concrete.star,sub_sub_sub_cancel_right]
  congr 1
  rw [← E.tprod_eq]
  refine tprod_congr fun p => ?_
  have ev : (E p).val = p.val+z := rfl
  have m : p.val ∈ range (fun i => f i-z) ↔ p.val+z ∈ range f := by
    simp only [mem_range,sub_eq_iff_eq_add]
  simp only [ev,m,eq_sub_iff_add_eq,show p.val-(x-z) = p.val+z-x by abel]

def shiftField (s : ℕ) (P : Patch) (z : Plane) : Patch :=
  fun v => if v ∈ Concrete.ball (4*s+1) then P v-z else 0

def nearView (S T : Set Plane) (x y : Plane) (d : ℝ) :=
  ∀ z, ‖z‖ ≤ d → (z+x ∈ S ↔ z+y ∈ T)

variable {S T : Set Plane} {x y : Plane} {s : ℕ} {P W : Patch} {l τ : ℝ}

lemma nearView.symm {d : ℝ} (h : nearView S T x y d) : nearView T S y x d :=
  fun z m => (h z m).symm

lemma shift_near (hl : 0 < l) (hs : 1 ≤ s) (p : Frame S l s P) (e : P 0 = x)
    {v : Lattice} (m : v ∈ Concrete.ball (4*s+1)) :
    ‖P v-x‖ + 2*l ≤ 10*s*l := by
  have d : (hex v:ℝ) ≤ 4*s+1 := by exact_mod_cast in_ball.mp m
  have big : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [← e]
  linarith only [Rec.frame_distance hl p (in_ball.mp m),mul_le_mul_of_nonneg_left d hl.le,
    mul_le_mul_of_nonneg_left big hl.le,hl]

lemma shift_placement (hl : 0 < l) (hs : 1 ≤ s)
    (h : nearView S T x y (10*s*l)) (p : Frame S l s P) (m : P ∈ placements S x s) :
    shiftField s P (x-y) ∈ placements T y s := by
  have read (v) (hv : v ∈ Concrete.ball (4*s+1)) :
      shiftField s P (x-y) v = P v-x+y := by
    rw [shiftField,ite_eq_left hv]; abel
  refine ⟨by rw [read _ (zero_mem _),m.1,sub_self,zero_add],?_,?_,
    fun v hv => ite_eq_right hv⟩
  · intro v hv w hw eq
    rw [read _ hv,read _ hw] at eq
    exact m.2.1 hv hw (sub_left_inj.mp (add_right_cancel eq))
  intro v hv
  rw [read _ hv]
  apply (h _ (by linarith only [shift_near hl hs p m.1 hv,hl])).mp
  rw [sub_add_cancel]
  exact p.mem _ hv

lemma factor_congr (hl : 0 < l) (hs : 1 ≤ s)
    (h : nearView S T x y (10*s*l)) (p : Frame S l s P) (e : P 0 = x)
    (eq : ∀ v ∈ Concrete.ball (4*s+1), W v = P v-(x-y)) :
    factor T l τ s W = factor S l τ s P := by
  refine Finset.prod_congr rfl fun v hv => ?_
  have mv := in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv))
  have f : (fun i => W (v+eu i)) = fun i => P (v+eu i)-(x-y) :=
    funext fun i => eq _ (step_mem hv i)
  rw [eq _ mv,f,← star_shift S (P v) (x-y) (fun i => P (v+eu i))]
  apply star_eq hl (by norm_num)
  intro z hz
  have d : ‖z-y‖ ≤ 10*s*l := by
    have a := norm_sub_le_norm_sub_add_norm_sub z (P v-(x-y)) y
    rw [show P v-(x-y)-y = P v-x by abel] at a
    linarith only [shift_near hl hs p e mv,hz,a]
  have u := (h _ d).symm
  rw [sub_add_cancel,show z-y+x = z+(x-y) by abel] at u
  exact u

end Orient.Swap.End
