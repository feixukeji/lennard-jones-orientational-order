import SunHu.DefStatic
import SunHu.StaticSupport

/-! Ground-state and compressed excesses in a periodic lift. -/
open LJ LJ.Low MeasureTheory Real Filter Finset Topology
open scoped Classical
noncomputable section
namespace SunHu.Defect.Kernel
variable {p : Powers} {ι : Type} [Fintype ι] {M r t : ℝ} {x : ι → Plane}

theorem raw_ground (A : Thermal.Pairs p) (mp : 0 < M) (rp : 0 < r)
    (sp : Separated (lift M x) r) :
    p.e*Fintype.card ι ≤ energy p M p.a x := by
  have e : p.ell 1 = p.a := by simp [Powers.ell]
  have v := period_limit p zero_lt_one mp sp rp
  rw [e] at v
  apply ge_of_tendsto v
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let y := fun a : ι × ↥(block n) => p.a • lift M x (a.1,a.2.val)
  have inj : Function.Injective y := by
    intro i j h
    have b := smul_right_injective Plane p.a_pos.ne' h
    by_contra f
    have d := sp (i.1,i.2.val) (j.1,j.2.val)
      (by intro m; apply f; simp only [Prod.mk.injEq] at m; exact Prod.ext m.1 (Subtype.ext m.2))
    rw [b,dist_self] at d
    exact rp.not_ge d.le
  have a := (A.cfg (im y)).nonneg
  have c : (block n).card = n^2 := by simp [block,pow_two]
  rw [EF_im' _ _ inj,card_im inj,Fintype.card_prod,Fintype.card_coe,c] at a
  have u : blockEnergy p 1 M x n = HF p.m p.n y := by
    unfold blockEnergy pair field HF
    simp only [e,one_mul,y,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos p.a_pos]
    rw [sum_comm]
    rfl
  push_cast at a
  rw [u,le_div_iff₀ (by positivity)]
  linarith

theorem Minor.excess_ge (u : Minor p) (A : Thermal.Pairs p)
    (mp : 0 < M) (rp : 0 < r) (sp : Separated (lift M x) r) (ht : 1 < t) :
    energy p M p.a x - p.e*Fintype.card ι ≤ excess p t M x := by
  have g := raw_ground A mp rp sp
  have j := u.deficit (x:=x) mp MeasurableSet.empty (by simp)
  rw [measureReal_empty,mul_zero,discrepancy] at j
  have k := u.power_bound mp sp rp
  have v := zero_lt_one.trans ht
  have w := p.pressure_coefficient v
  have a := mul_le_mul_of_nonneg_left (sub_nonneg.mpr g) (sub_nonneg.mpr ht.le)
  rw [excess,energy_split p mp sp rp v,Powers.chem,p.base_energy]
  linarith only [a,mul_le_mul_of_nonneg_left k (p.ct_pos ht).le,
    mul_le_mul_of_nonneg_left j (p.ct_pos ht).le,
    congrArg (fun q => q*(Fintype.card ι:ℝ)) w,congrArg (fun q => q*M^2) w]

end SunHu.Defect.Kernel
