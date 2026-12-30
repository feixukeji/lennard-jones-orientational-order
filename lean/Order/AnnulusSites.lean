import Order.AnnulusMotion
import Order.HardLog

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem common_sites (r : Run) (j : ℕ) (p : Period) (ν : Channel) (x : Patch) :
    End.commonSites r j p ν (common (r.a.R j) x) =
      End.sites (physical r.a j (r.spacing j) p ν x) (Ring (r.a.R j)) := by
  have labels (R : ℕ) : (End.inner R ∪ End.body R) ∪ End.outer R = Ring R := by
    ext v
    simp only [mem_union,End.inner,End.body,End.outer,End.band_mem]
    constructor
    · intro m
      apply annulus_mem.mpr
      omega
    intro m
    have box := (mem_filter.mp m).1
    have bounds := annulus_mem.mp m
    simp only [box,true_and]
    omega
  rw [End.commonSites,labels,common]
  exact End.sites_on_mask _ _ _ _ _ _ _ fun _ m => annulus_mem.mp m

theorem annulus_sites {a : Params} {l : ℝ} {S : Finset Lattice} {x : Patch}
    (j : ℕ) (p : Period) (ν : Channel) (m : Vib.Margin a l) (lo : 4*a.η < l)
    (near : ringClose a l S (restrict S x)) :
    let Y := physical a j l p ν x
    let X := End.sites Y S
    Set.InjOn Y ↑S ∧ separated none (2*a.η) X ∧ X.card = S.card ∧
      End.hardLog a.η none X = 0 := by
  intro Y X
  let F := motion (a.R j) l p ν
  have hp := Real.sqrt_pos.mpr m.beta
  have dist (i) (hi : i ∈ S) (k) (hk : k ∈ S) (ne : i ≠ k) :
      2*a.η < ‖Y i-Y k‖ := by
    have err : ‖(Y i-Y k)-(F i-F k)‖ ≤ a.pairTol * ‖triPoint l (i-k)‖ := by
      unfold Y F
      rw [physical,physical,add_sub_add_comm,add_sub_cancel_left,← smul_sub,← map_sub,
        norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_le_iff₀ hp,mul_left_comm,← mul_assoc]
      exact near ⟨k,hk⟩ ⟨i,hi⟩
    have tri := norm_le_norm_sub_add (F i-F k) (Y i-Y k)
    rw [norm_sub_rev (F i-F k) (Y i-Y k),
      show ‖F i-F k‖ = ‖triPoint l (i-k)‖ from motion_dist ..] at tri
    have lower : ‖triPoint l (i-k)‖/2 ≤ ‖Y i-Y k‖ := by
      linarith only [tri,err,mul_le_mul_of_nonneg_right m.small (norm_nonneg (triPoint l (i-k))),
        norm_nonneg (triPoint l (i-k))]
    linarith only [lo,lower,Vib.Mod.tri_le (sub_ne_zero.mpr ne) l]
  have inj : Set.InjOn Y ↑S := by
    intro i hi k hk eq
    by_contra ne
    have d := dist i hi k hk ne
    rw [eq,sub_self,norm_zero] at d
    linarith only [d,m.eta]
  have sep : separated none (2*a.η) X := by
    intro y hy w hw ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    exact dist i hi k hk (by rintro rfl; contradiction)
  refine ⟨inj,sep,card_image_of_injOn (fun _ hi _ hk eq => inj hi hk (congrArg Prod.fst eq)),?_⟩
  rw [End.hardLog,div_eq_zero_iff]
  left
  refine sum_eq_zero fun y hy => sum_eq_zero fun w hw => ?_
  obtain ⟨ne,mem⟩ := mem_erase.mp hw
  have d := sep y hy w mem ne.symm
  rw [End.pairLog,step_one,Real.log_one]
  exact (one_le_div m.eta).mpr (by linarith only [d])

end Orient.Swap.Str
