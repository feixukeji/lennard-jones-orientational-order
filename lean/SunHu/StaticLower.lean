import SunHu.StaticPress

/-! Lower pressure uniformly over a whole interval. A single fixed
reference crystal suffices for the canonical lower estimate. -/
open LJ LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real
noncomputable section
namespace SunHu.Thermal
variable {p : Powers} {t T M β d : ℝ}

theorem ratio (p : Powers) (g : 0 < T) (h : 0 < t) :
    let d := stretch p t/stretch p T
    rho p t*d^2 = rho p T := rho_scale p g h

theorem pressure_test (A : Pairs p) (bp : 0 < β) (dp : 0 < d) (tp : 0 < t) (r : 0 < T)
    {B : ℝ} (h : ∀ᶠ k : ℕ in atTop,
      B*k ≤ LZ (squareBox (d*√((k:ℝ)/rho p T))) (N:=k)
        (Gen.energy p.m p.n) (k*p.lat t) β)
    (e : rho p t*d^2 = rho p T) (μ : ℝ) :
    rho p t*(β*(μ-p.lat t)+B) ≤ β*pressure p.m p.n β μ := by
  have a := rho_pos p r
  have u := rho_pos p tp
  have side : Tendsto (fun k : ℕ => d*√((k:ℝ)/rho p T)) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const a)).const_mul_atTop dp
  apply ge_of_tendsto (((Ref.pressure_tendsto p.n_gt p.hm bp A.ground_bound μ).comp side).const_mul β)
  filter_upwards [h,eventually_ge_atTop 1] with k v b
  have kp : (0:ℝ) < k := by exact_mod_cast b
  let L := d*√((k:ℝ)/rho p T)
  have lp : 0 < L := by unfold L; positivity
  have m := fun j => sq_ens p.n_gt p.hm lp j 0
  have z := (m k).partition_pos bp.le
  have a₁ := (Ref.grand_eq p.n_gt p.hm bp A.ground_bound μ m).1.le_tsum k
    (fun j _ => mul_nonneg (exp_pos _).le ((m j).partition_pos bp.le).le)
  have b₁ := log_le_log (mul_pos (exp_pos _) z) a₁
  rw [log_mul (exp_pos _).ne' z.ne',log_exp] at b₁
  change B*k ≤ LZ (squareBox L) (N:=k) _ _ _ at v
  unfold LZ at v
  have lower : (β*(μ-p.lat t)+B)*k ≤ log (grandPartition p.m p.n β μ (squareBox L)) :=
    by unfold grandPartition; linarith
  change _ ≤ β*(log (grandPartition p.m p.n β μ (squareBox L))/(β*L^2))
  rw [←mul_div_assoc, mul_div_mul_left _ _ bp.ne',le_div_iff₀ (sq_pos_of_pos lp)]
  have w : rho p t*L^2 = k := by
    unfold L
    rw [mul_pow,sq_sqrt (by positivity),←mul_assoc,e,mul_div_cancel₀ _ a.ne']
  rw [mul_right_comm,w,mul_comm]
  exact lower

theorem coeff_bounds (p : Powers) (b : 1 < T) (k : T ≤ t) (h : t ≤ M) :
    1 ≤ coeff p t T ∧ coeff p t T ≤ coeff p M T := by
  have f := zero_lt_one.trans b
  have u := amp_pos p b
  have s := amp_pos p (b.trans_le k)
  unfold coeff
  exact ⟨(one_le_div (mul_pos f u)).mpr (mul_le_mul k (amp_mono p f k) u.le
    (f.trans_le k).le),div_le_div_of_nonneg_right (mul_le_mul h
    (amp_mono p (f.trans_le k) h) s.le ((f.trans_le k).trans_le h).le) (mul_pos f u).le⟩

theorem lower (A : Pairs p) (b : 1 < T) (m : T ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ β : ℝ in atTop, ∀ t ∈ Set.Icc T M, ∀ μ : ℝ,
      rho p t*(β*(μ-p.lat t)-log β-C) ≤ β*pressure p.m p.n β μ := by
  have r := zero_lt_one.trans b
  have u := rho_pos p r
  have v := p.ell_pos r
  have a : √3/2*p.ell T^2 ≤ 1/rho p T := by
    rw [rho,density,one_div,inv_inv]
  obtain ⟨B,bp,h⟩ := le_hard_LZ p.n_gt p.hm v (A.compressed T b)
    u (by positivity : 0 < 4/√(rho p T)) a (η:=1) one_pos
  let d₀ := stretch p M/stretch p T
  let c := log (coeff p M T)
  let w := thL p.m p.n (p.ell T)
  let C := 1+|c|+|w|+2*|log d₀|
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (B^60),eventually_gt_atTop 0] with β g hp t ht μ
  obtain ⟨kt,hM⟩ := ht
  have vp := r.trans_le kt
  obtain ⟨f,l⟩ := coeff_bounds p b kt hM
  have y := cp p (b.trans_le kt) b
  obtain ⟨x,k,e,j⟩ := exists_b60 bp (g.trans (le_mul_of_one_le_right hp.le f))
  let d := stretch p t/stretch p T
  have dp : 0 < d := div_pos (sp p vp) (sp p r)
  rw [sub_sub,sub_eq_add_neg]
  apply pressure_test A hp dp vp r _ (ratio p r vp)
  filter_upwards [h x k,eventually_ge_atTop 1] with N h₀ hN
  have i := h₀ _ (hardBox_square u hN)
  rw [p.lat_eq r,e,j,log_mul hp.ne' y.ne'] at i
  have np : (0:ℝ) < N := by exact_mod_cast hN
  have z := scale_LZ A b kt hp (Real.sqrt_pos.mpr (by positivity : 0 < (N:ℝ)/rho p T)) N
  have x₁ : log (coeff p t T) ≤ |c| := (log_le_log y l).trans (le_abs_self _)
  have v₀ : 0 < d₀ := div_pos (sp p (r.trans_le m)) (sp p r)
  have x₂ : -|log d₀| ≤ log d := (neg_abs_le _).trans (log_le_log v₀
    (div_le_div_of_nonneg_right (stretch_le p vp hM) (sp p r).le))
  change _ ≤ -2*N*log d + LZ (squareBox (d*_)) (N:=N) _ _ _ at z
  unfold C w
  linarith [mul_le_mul_of_nonneg_left x₁ np.le,mul_le_mul_of_nonneg_left x₂ np.le,
    mul_le_mul_of_nonneg_left (le_abs_self (thL p.m p.n (p.ell T))) np.le]

end SunHu.Thermal
