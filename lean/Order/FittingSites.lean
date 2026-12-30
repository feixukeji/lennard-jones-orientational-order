import Order.TrimSector

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def fitSite (n : ℕ) (v : Lattice) := (21*n/4 : ℕ) • v
def fitBox (n : ℕ) (v : Lattice) := (Concrete.box (n/16)).image fun u => u+fitSite n v
def fitDirs : Finset Lattice := {(1,0),(-1,0),(0,1),(0,-1)}

theorem fit_inside {a : Params} {i : ℕ} (hr : 64 ≤ a.R i) {v : Lattice} (hv : v ∈ fitDirs)
    {w : Lattice} (hw : w ∈ fitBox (a.R i) v) : w ∈ Concrete.band a i := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  rw [Concrete.box,mem_product,mem_Icc,mem_Icc] at hu
  simp only [fitDirs,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [Concrete.band,rad,fitSite] <;> omega

private lemma fit_box_sum (n : ℕ) (l : ℝ) :
    ∑ u ∈ Concrete.box n, triPoint l u = 0 := by
  refine sum_involution (fun u _ => -u) ?_ ?_ ?_ (fun u _ => neg_neg u)
  · intro u _
    rw [← triPoint_add,add_neg_cancel,triPoint_zero]
  · intro u _ ne e
    have h : u = 0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero] at e ⊢
      omega
    exact ne (h ▸ triPoint_zero l)
  intro u hu
  simp only [Concrete.box,mem_product,mem_Icc,Prod.fst_neg,Prod.snd_neg] at hu ⊢
  omega

-- The fitting block shares its name with the level filter in Orient.Rec.
local notation "block" => Concrete.block

theorem block_error {a : Params} {i : ℕ} {p : Period} {z t : Plane} {θ l : ℝ} {W : Patch}
    (hr : 64 ≤ a.R i) {v : Lattice} (hv : v ∈ fitDirs)
    (close : ∀ u ∈ Concrete.band a i, ‖W u-z‖ ≤ p.L/4) :
    let T := fun u => t + rotP θ (triPoint l u)
    block (a.R i) p (trial a i p W z) v - T (fitSite (a.R i) v) =
      mean (fitBox (a.R i) v) (W-T) := by
  intro T
  let D := Concrete.box (a.R i/16)
  let s := fitSite (a.R i) v
  have inj : Set.InjOn (fun u => u+s) (↑D : Set Lattice) :=
    fun _ _ _ _ e => add_right_cancel e
  have read : (∑ u ∈ D, liftAt p z (outsideLabels a i p W (u+s))) =
      ∑ u ∈ D, W (u+s) := by
    refine sum_congr rfl fun u hu => ?_
    have m := fit_inside hr hv (w := u+s) (mem_image_of_mem (fun w => w+s) hu)
    rw [outsideLabels,ite_eq_left m,Fibre.lift_wrap]
    exact Code.liftAt_eq ((Code.gauge_bound p _).trans_lt (by linarith only [close _ m,p.pos]))
  have affine (u : Lattice) : T (u+s) = rotP θ (triPoint l u) + T s := by
    simp only [T,triPoint_add,map_add,add_left_comm t]
  have ne : D.Nonempty := ⟨0,by simp [D,Concrete.box]; omega⟩
  have nz : (D.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ne)).ne'
  have avg : (D.card:ℝ)⁻¹ • (∑ u ∈ D, T (u+s)) = T s := by
    simp_rw [affine]
    rw [sum_add_distrib,← map_sum,fit_box_sum,map_zero,zero_add,sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ nz]
  change mean D (fun u => liftAt p z (outsideLabels a i p W (u+s))) - T s =
    mean (D.image (fun u => u+s)) (W-T)
  rw [mean,mean,read,card_image_of_injOn inj,sum_image inj]
  simp only [Pi.sub_apply,sum_sub_distrib,smul_sub,avg]

end Orient.Rec
