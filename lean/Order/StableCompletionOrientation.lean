import Order.StableCompletionTransport
import Order.OldOrientation

/-! The old contour remains close to its original fit. For the filled
square, the boundary area is the sum of two positive turns per cell. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Stable
open Concrete

private lemma square_area {n : ℕ} (hn : 0 < n) (W : Patch)
    (face : ∀ v, rad v ≤ n → ∀ i : Fin 6,
      0 < Local.cross (W (v+eu i)-W v) (W (v+eu (i+1))-W v)) :
    0 < ∑ v ∈ Concrete.boundary n, Local.cross (W v) (W (Concrete.next v)) := by
  let f := fun v w => Local.cross (W v) (W w)
  have flip (v) (_ : v ∈ Concrete.boundary n) : f v (Concrete.next v) = -f (Concrete.next v) v := by
    simp only [f,Local.cross]
    ring
  rw [stokes hn f flip]
  have nonempty : (cells n).Nonempty := ⟨(0,0),by
    simp only [cells,axis,Finset.mem_product,Finset.mem_Ico]
    omega⟩
  refine Finset.sum_pos (fun v hv => ?_) nonempty
  have low : rad v ≤ n := by
    simp only [cells,axis,Finset.mem_product,Finset.mem_Ico] at hv
    unfold rad
    omega
  have high : rad (v+(1,1)) ≤ n := by
    simp only [cells,axis,Finset.mem_product,Finset.mem_Ico] at hv
    simp only [rad,Prod.fst_add,Prod.snd_add]
    omega
  have a := face v low 0
  have b := face _ high 3
  rw [show eu 0 = (1,0) from rfl,show eu (0+1) = (0,1) from rfl] at a
  rw [add_assoc,add_assoc,show (1,1)+eu 3 = (0,1) by decide,
    show (1,1)+eu (3+1) = (1,0) by decide] at b
  refine (add_pos a b).trans_eq ?_
  simp only [curl,f,Local.cross,PiLp.sub_apply]
  ring

namespace Shift
variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
  {A : Cloud} {o : Bool} {F : Patch} {u : Map}

private lemma old_area (h : Shift a l j p ν A true F u) :
    let W := carried a j p true u F
    0 < ∑ v ∈ Concrete.boundary (5*a.R j), Local.cross (W v) (W (Concrete.next v)) := by
  intro W
  have hl := h.size.pos
  have hr := h.rp
  have kp := zero_lt_one.trans_le (K_large a)
  have long : 48*K₀ a*a.R j ≤ p.L := by
    linarith only [h.long,mul_pos kp (Nat.cast_pos.mpr hr : 0 < (a.R j:ℝ))]
  have src : Source a j l p ν A F := ⟨h.size,long,h.eta,h.good,h.on'⟩
  let T := fitted a j l p ν
  let θ := angle (a.R j) p ν
  let z := centre (a.R j) p ν
  refine Rec.old_orientation (c := z) (θ := θ) (by omega) hl ?_ ?_
  · intro v hv
    have mem : v ∈ patch (a.R j) true := band_patch true (boundary_band hv)
    have size := src.close mem
    have lp := mul_le_mul_of_nonneg_left h.one hl.le
    rw [sub_sub,Nat.cast_mul,Nat.cast_ofNat]
    change ‖W v-T v‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F v) _).trans
      (by linarith only [h.close (in_extended mem),size,src.tiny,lp,hl])
  intro v hv
  have eq := boundary_iff.mp hv
  obtain ⟨i,ei⟩ := next_spoke v
  have mem : v ∈ patch (a.R j) true := band_patch true (boundary_band hv)
  have old : ‖(F (v+eu i)-F v)-(T (v+eu i)-T v)‖ ≤ l j*a.τ/4000 := by
    rw [sub_sub_sub_comm]
    exact src.old_edge (by omega) (by omega) i
  have step : T (v+eu i)-T v = rotP θ (triPoint (l j) (v+eu i-v)) := by
    simp only [T,fitted,motion,θ,add_sub_add_left_eq_sub,← map_sub,triPoint_sub]
  rw [ei,← step]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F (v+eu i)-F v) _).trans
    (by linarith only [h.step_close mem i,old,mul_le_of_le_one_right hl.le h.size.τ.τ.2,hl])

lemma orientation (h : Shift a l j p ν A o F u) :
    let W := carried a j p o u F
    0 < ∑ v ∈ Concrete.boundary (5*a.R j), Local.cross (W v) (W (Concrete.next v)) := by
  cases o
  · have := h.rp
    exact square_area (by omega) _ fun v hv => h.new_cross (refill_patch.mpr (by omega))
  exact old_area h

end Shift
end Orient.Swap.Jet.Stable
