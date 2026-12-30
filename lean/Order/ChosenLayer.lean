import Order.LocalWork
import Order.GraphRough
import Order.SliceIndividual
import Order.SliceLow
import Order.CutOrthogonal

/-! A collar test at any positive mass. The small-mass subtraction
is made in both marginal embeddings. It cancels from the sum of
tested drifts, including the deterministic centring tilt. -/
noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M a N d e : ℕ} {ζ : Lattice → ℝ} {t B c : ℝ}

lemma chosen_dual (hm : 16 ≤ M) (ht : 0 < t) (half : 2*a ≤ patchSize M)
    (one : ∀ v ∈ square (patchSize M), ζ v = 1) (unit : ∀ v, ζ v^2 ≤ 1)
    (f : Lattice → Fin N) (U : Law d (N*2)) (hb : 34*262144 ≤ B) (hc : 49152 ≤ B*c)
    (form : ∀ z w, let X := field f (evaluate U.A w)
      let D := enlarged (patchSize M) a
      c/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ U.K z w w)
    (j : ℕ) (hj : j < rootLevel M+1) (i : Fin ((enlarged (patchSize M) a).card*2)) :
    U.dual B (testSlice M a (√(2*t)) ζ f j i) := by
  intro z w
  rw [← evaluate_apply]
  refine (slice_point hm half one unit f (evaluate U.A w) (√(2*t)) j hj i).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (form z w) (by linarith only [hb]))
  rw [mul_add B,Real.sq_sqrt (by positivity),← mul_assoc B,← mul_assoc B]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [hc]) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hb]) (by positivity)) (sum_nonneg fun _ _ => sq_nonneg _))

lemma adjust_test {D : Finset Lattice} (pos : 0 < weightSum D ζ)
    (r m : ℝ) (f : Lattice → Fin N) (L : Read N) (X : Patch) :
    let T := testPatch D r m ζ X
    tested ζ T (fun i => L (testAxis D r m ζ f i)) =
      tested ζ T (fun i => L (coord D f i)) := by
  intro T
  by_cases h : 1 ≤ m*r
  · simp only [testAxis,ite_eq_left h]
  let v : Plane := WithLp.toLp 2 (fun j => L (cutAxis D ζ f j))
  simp only [T,testAxis,testPatch,ite_eq_right h,map_sub]
  exact test_cancel pos X (fun i => L (coord D f i)) v

set_option maxHeartbeats 800000 in
theorem chosen_layer (hm : 16 ≤ M) (ht : 0 < t) (half : 2*a ≤ patchSize M)
    (one : ∀ v ∈ square (patchSize M), ζ v = 1) (unit : ∀ v, ζ v^2 ≤ 1)
    (f : Lattice → Fin N) (U : Law d (N*2)) (V : Law e (N*2))
    {c' : ℝ} (hb : 34*262144 ≤ B) (hc : 49152 ≤ B*c) (hc' : 49152 ≤ B*c')
    (left : ∀ z w, let X := field f (evaluate U.A w)
      let D := enlarged (patchSize M) a
      c/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ U.K z w w)
    (right : ∀ z w, let X := field f (evaluate V.A w)
      let D := enlarged (patchSize M) a
      c'/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ V.K z w w)
    (j : ℕ) (S : Finset Lattice) (b : Read N)
    (walls : Majorants U V (B*M^2))
    (tail : Majorants U V (B*64^j*decay M (Cpl.factor M (√(2*t)))))
    {scale : ℝ} (hp : 0 < scale)
    (agree : ∀ z, let D := enlarged (patchSize M) a
      let m := √(2*t)
      let T := testPatch D M m ζ (field f (gap U V z))
      Nonempty (Match scale m (Cpl.weight M m) (4^j/(M:ℝ)^2)
        ((region S f).total U V M m z) (walls.val z) (tail.val z) (cutoff D ζ)
        (components D T) (fun i => netDrift U V b z (coord D f i)))) :
    Nonempty (Layer U V B M (√(2*t)) j (region S f) (region (enlarged (patchSize M) a) f)) := by
  let D := enlarged (patchSize M) a
  let m := √(2*t)
  let u := testAxis D M m ζ f
  have count : ((D.card*2:ℕ):ℝ) ≤ B*M^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by linarith only [hb]) (by exact_mod_cast collar_count hm half)
      (Nat.cast_nonneg _) (by linarith only [hb])
  have bounds := chosen_details hm half one unit f U V m hb
  refine ⟨⟨D.card*2,count,u,fun i => b (u i),cutoff D ζ,fun _ => unit _,
    rootLevel M+1,testSlice M a m ζ f,expand_slices m ζ f,?_,
    (fun z l hl => (bounds z l (mem_range.mp hl)).1),
    (fun z l hl => (bounds z l (mem_range.mp hl)).2),walls,tail,scale,hp,?_⟩⟩
  · exact fun l hl i => ⟨chosen_dual hm ht half one unit f U hb hc left l (mem_range.mp hl) i,
      chosen_dual hm ht half one unit f V hb hc' right l (mem_range.mp hl) i⟩
  intro z
  obtain ⟨h⟩ := agree z
  change Nonempty (Match scale m _ _ _ _ _ _ (fun i => W U V (testAxis D M m ζ f i) z)
    (fun i => netDrift U V b z (testAxis D M m ζ f i)))
  rw [common_read]
  exact transfer_match h (adjust_test (weights_ok half one).1 M m f (netDrift U V b z)
    (field f (gap U V z)))

end Orient.Vib.Block
