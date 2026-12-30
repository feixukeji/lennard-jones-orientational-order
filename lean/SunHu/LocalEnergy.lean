import SunHu.Cancellation

/-! A local DLR estimate for close pairs. This route only needs a
stationary Gibbs law, without pointwise factorial densities. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory Real Filter Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Cutoff

variable {p : Powers} {β μ : ℝ} {P : Measure Config}

/-- Dimensionless conditional grand potential on the unit square. -/
def cost (p : Powers) (β μ : ℝ) (X : Config) :=
  β*(energy p (tile 1) X - μ*N X)

theorem one_sector :
    poissonInt (Local.square 0 1) (fun _ _ => 1) =
    Droplet.vacuum 1 * ENNReal.ofReal (exp 1) := by
  simp only [poissonInt,setLIntegral_one,volume_pi_pi,volume_square 0 zero_le_one,
    ENNReal.ofReal_one,one_pow,prod_const_one,mul_one,tsum_inv_fact,Droplet.vacuum,
    Nat.cast_one]

theorem cost_exp (g : GibbsState p.m p.n β μ P) :
    Integrable (fun X => exp (cost p β μ X)) P := by
  let := g.prob
  let F := fun X => ENNReal.ofReal (exp (cost p β μ X))
  have mf : Measurable F :=
    (measurable_const.mul ((energy_meas p (tile 1)).sub
      (measurable_const.mul meas_N))).exp.ennreal_ofReal
  have e : ∫⁻ X, F X ∂P ≤ ENNReal.ofReal (exp 1) := by
    rw [g.dlr 0 1 one_pos F mf]
    apply le_trans (b:=∫⁻ _ : Config, ENNReal.ofReal (exp 1) ∂P)
    · apply lintegral_mono
      intro S
      let Z := partOut p.m p.n β μ (Local.square 0 1) (S.out (Local.square 0 1))
      have l : Droplet.vacuum 1 ≤ Z := by
        simpa only [Droplet.vacuum,Nat.cast_one] using
          GB.partOut_ge p.m p.n β μ (Local.square 0 1) (S.out (Local.square 0 1))
      have z : Z ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le l).ne'
      apply le_trans (b:=Z⁻¹*poissonInt (Local.square 0 1) (fun _ _ => 1))
      · apply mul_le_mul_right
        unfold poissonInt
        apply mul_le_mul_right
        apply ENNReal.tsum_le_tsum
        intro k
        apply mul_le_mul_right
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' (MeasurableSet.univ_pi (fun _ => measurableSet_square 0 1))]
        filter_upwards [Local.ae_injective k] with x hx h
        have b : ∀ i, x i ∈ (tile 1).carrier := fun i => h i (Set.mem_univ i)
        have cn : N ((S.out (tile 1).carrier).add x) = k := by
          rw [N,(assembled (tile 1) S b).1,card_im hx,Fintype.card_fin]
        change LowStatement.boltz p.m p.n β μ (S.out (tile 1).carrier) x *
          ENNReal.ofReal (exp (cost p β μ ((S.out (tile 1).carrier).add x))) ≤ 1
        rw [cost,labels p (tile 1) S hx b,cn,LowStatement.boltz,neg_mul]
        rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,neg_add_cancel,exp_zero,ENNReal.ofReal_one]
      · rw [one_sector]
        by_cases t : Z = ⊤
        · simp [t]
        exact (mul_le_mul_right (mul_le_mul_left l _) _).trans
          (ENNReal.inv_mul_cancel_left z t).le
    · simp
  have i := integrable_toReal_of_lintegral_ne_top mf.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e)
  simpa only [F,ENNReal.toReal_ofReal (exp_pos _).le] using i

theorem cost_meas (p : Powers) (β μ : ℝ) : Measurable (cost p β μ) :=
  measurable_const.mul ((energy_meas p (tile 1)).sub (measurable_const.mul meas_N))

theorem cost_int (g : GibbsState p.m p.n β μ P) :
    Integrable (fun X => max (cost p β μ X) 0) P := by
  apply (cost_exp g).mono' ((cost_meas _ _ _).max measurable_const).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [add_one_le_exp (cost p β μ X)]) (exp_pos _).le

theorem root_decay (g : GibbsState p.m p.n β μ P) (st : Stationary P) (hb : 0 < β) :
    ∀ᵐ X ∂P, Decays p X := by
  have i : Integrable (dcy p.n) := integrable_one_add_norm (by simpa [Plane] using p.n_gt)
  have m := (GB.measurable_dcy p.n).ennreal_ofReal
  have f := intensity_lintegral st (GB.density_ne_top p.n_gt p.hm g st hb) m
  have a := i.lintegral_lt_top

  have b := ENNReal.mul_ne_top (GB.density_ne_top p.n_gt p.hm g st hb) a.ne
  rw [←f] at b
  have l := Config.measurable_lintegral measurable_id
    (f:=fun _ : Config => fun z => ENNReal.ofReal (dcy p.n z)) (m.comp measurable_snd)
  filter_upwards [ae_lt_top l b] with X h
  rw [Config.lintegral_meas] at h
  simpa only [id_eq,Decays,ENNReal.toReal_ofReal (dcy_pos _ _).le] using ENNReal.summable_toReal h.ne

end SunHu.Cutoff

