import SunHu.Lift

/-! Agreement with the complete triangular torus energy and invariance
of the free-period integral. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable {R : ℝ} {k : ℕ}

theorem self_images (p : Powers) (h : 0 < R) (x y : Plane) :
    (∑' i : (⊤ : AddSubgroup Site), pot p.m p.n (x-(y+triPoint R i.val))) =
      p.potential ‖x-y‖ + imageV p R (x-y) := by
  let f := fun i : Site => p.potential ‖x-y-triPoint R i‖
  have s : Summable f := summable_V p.n_gt p.hm h (x-y)
  have d : (∑' i : (⊤ : AddSubgroup Site), pot p.m p.n (x-(y+triPoint R i.val))) =
      ∑' i : Site, f i := by
    apply Eq.trans _ (AddSubgroup.topEquiv.toEquiv.tsum_eq f)
    apply tsum_congr
    intro i
    simp only [pot,sub_add_eq_sub_sub]
    rfl
  rw [d,s.tsum_eq_add_tsum_ite 0,imageV]
  have eq : f 0 = p.potential ‖x-y‖ := by simp [f,triPoint_zero']
  erw [eq,tsum_subtype {i : Site | i ≠ 0} f]
  congr 1
  apply tsum_congr
  intro i
  by_cases u : i = 0 <;> simp [u]

def density (p : Powers) (R β μ : ℝ) {k : ℕ} (x : Fin k → Plane) :=
  ENNReal.ofReal (exp (-β*(torusEnergy p.m p.n R ⊤ x-μ*k)))

theorem density_meas (p : Powers) (h : 0 < R) (β μ : ℝ) (k : ℕ) :
    Measurable (fun x : Fin k → Plane => density p R β μ x) :=
  (measurable_const.mul ((measurable_torus p.n_gt p.hm h ⊤).sub_const _)).exp.ennreal_ofReal

theorem density_weight (p : Powers) (h : 0 < R) (β μ : ℝ)
    {x : Fin k → Plane} (i : Function.Injective x) (m : ∀ j, x j ∈ cell0 R) :
    density p R β μ x = weight p R β μ (rhombus h).W (blank.add x) := by
  let W := (rhombus h).W
  have a := (assembled W blank m).1
  have u := labels p W blank i m
  rw [blank_out] at a u
  have o : outerV p.m p.n x blank = 0 := by
    unfold outerV
    let : IsEmpty blank.1 := ⟨fun y => Set.notMem_empty _ y.2⟩
    simp
  rw [o,add_zero,←HF_energy p.n_gt p.hm] at u
  change density _ _ _ _ _ = weight _ _ _ _ W _
  rw [density,weight,factor,correction,u,a,card_im i,Fintype.card_fin,
    ←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
  unfold torusEnergy HF pairs im
  simp only [self_images p h,Finset.sum_add_distrib,Finset.sum_image i.injOn,Powers.potential]
  ring_nf

theorem density_translate (p : Powers) (h : 0 < R) (β μ : ℝ)
    (f : Config → ℝ≥0∞) (k : ℕ) (z : Plane) :
    (∫⁻ x in Unordered.region (cell0 R) k,
      density p R β μ x * f ((lift h x).shift z)) =
    ∫⁻ x in Unordered.region (cell0 R) k, density p R β μ x*f (lift h x) := by
  let F := fun x : Fin k → Plane => density p R β μ x * f (lift h x)
  have per (a : Fin k → Site) (x : Fin k → Plane) :
      F (fun i => x i + triPoint R (a i)) = F x := by
    have t := torus_shift (m:=p.m) (n:=p.n) (ℓ:=R) (⊤ : AddSubgroup Site)
      (fun i => ⟨a i,AddSubgroup.mem_top _⟩) x
    unfold F
    rw [lift_period,density,density]
    exact congrArg (fun u => ENNReal.ofReal (exp (-β*(u-μ*k))) * f (lift h x)) t
  apply Eq.trans _ (translated_integral h per z)
  apply lintegral_congr
  intro x
  have eq : torusEnergy p.m p.n R ⊤ (fun i => x i + z) = torusEnergy p.m p.n R ⊤ x := by
    unfold torusEnergy
    simp only [add_right_comm (x _) z,add_sub_add_right_eq_sub]
  unfold F density
  rw [eq,lift_shift]

end SunHu.Period

