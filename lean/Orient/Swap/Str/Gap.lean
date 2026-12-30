import Orient.Rigid.Star
import Orient.Swap.Mass

/-! The extra-particle factor of the trigger uses the larger radius 1.34.
For this test we need goodness of the neighbours as well as the centre. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete Orient.Rigid
open scoped RealInnerProductSpace
namespace Orient.Swap.Str

variable {l q : ℝ} {x y : Plane} {S : Set Plane}

lemma near_scale (hl : 0 < l) :
    near 1 (l⁻¹ • x) (l⁻¹ • y) ↔ near l x y := by
  rw [near,near,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,
    inv_mul_le_iff₀ hl,mul_one,mul_comm l,ne_eq,ne_eq,smul_right_inj (inv_ne_zero hl.ne')]

lemma scale_err (hl : 0 < l) (v : Plane) :
    err 1 (l⁻¹ • v) = err l v := by
  rw [err,err,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,mul_pow,inv_pow,
    one_pow,div_one,div_eq_inv_mul]

lemma good_scale (hl : 0 < l) (hx : Good l q S x) :
    Good 1 q ((l⁻¹ • ·) '' S) (l⁻¹ • x) := by
  obtain ⟨h,v,inj,mem,all,t⟩ := hx
  refine ⟨mem_image_of_mem _ h,fun i => l⁻¹ • v i,
    fun i k e => inj ((smul_right_inj (inv_ne_zero hl.ne')).mp e),
    fun i => ⟨mem_image_of_mem _ (mem i).1,(near_scale hl).mpr (mem i).2⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ hz'
    obtain ⟨i,rfl⟩ := all z hz ((near_scale hl).mp hz')
    exact ⟨i,rfl⟩
  intro i
  simp only [← smul_sub,scale_err hl]
  refine ⟨(t i).1,(t i).2.1,?_⟩
  convert! mul_pos (sq_pos_of_pos (inv_pos.mpr hl)) (t i).2.2 using 1
  simp only [Local.cross,PiLp.smul_apply,smul_eq_mul]
  ring

private lemma spoke_close (w : Plane) (lo : 1.3 ≤ ‖w‖) (hi : ‖w‖ ≤ 1.34) :
    ∃ k, dist w (T (eu k)) ≤ 0.9 := by
  by_contra! h
  have dot (k : Fin 6) : ⟪w,T (eu k)⟫ ≤ 1 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9) (h k).le 2
    rw [dist_eq_norm,norm_sub_sq_real,unit_norm] at hs
    nlinarith
  have a := dot 0
  have b := dot 1
  have c := dot 2
  have d := dot 3
  have e := dot 4
  have f := dot 5
  norm_num [inner_coord,eu,T,triPoint] at a b c d e f
  have h₁ : |w 0| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |Real.sqrt 3 * w 1| ≤ 2-|w 0| := by
    rcases le_total 0 (w 0) with l|l
    · rw [abs_of_nonneg l,abs_le]; constructor <;> linarith
    rw [abs_of_nonpos l,abs_le]; constructor <;> linarith
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (w 0))
  rw [← pow_two,sq_abs] at h₄
  nlinarith only [h₃,h₄,sq_abs (w 0),norm_sq_coord w,lo]

lemma no_extra (hl : 0 < l) (hq : q ∈ Icc (0:ℝ) (1/100))
    (hx : Good l q S x) (hn : ∀ z ∈ S, near l x z → Good l q S z)
    (hy : y ∈ S) (h : 1.3*l < ‖y-x‖) : 1.34 ≤ ‖y-x‖/l := by
  by_contra! small
  obtain ⟨a,fit⟩ := some_fit hq.1 hq.2 (good_scale hl hx)
  let w := rotP a (l⁻¹ • y - l⁻¹ • x)
  have we : ‖w‖ = ‖y-x‖/l := by
    rw [LinearIsometryEquiv.norm_map,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hl).le,div_eq_inv_mul]
  obtain ⟨k,hk⟩ := spoke_close w (((le_div_iff₀ hl).mpr h.le).trans we.ge)
    (we.le.trans small.le)
  obtain ⟨_,⟨z,hz,rfl⟩,n,b⟩ := fit.from_unit k
  have ne : y ≠ z := by
    rintro rfl
    linarith [((near_scale hl).mp n).2]
  have sep := site_sep hq.2 (good_scale hl (hn z hz ((near_scale hl).mp n)))
    (mem_image_of_mem (l⁻¹ • ·) hy) (fun e => ne ((smul_right_inj (inv_ne_zero hl.ne')).mp e))
  have c := dist_triangle_right w (rotP a (l⁻¹ • z-l⁻¹ • x)) (T (eu k))
  unfold w at c
  rw [(rotP a).isometry.dist_eq,dist_sub_right] at c
  unfold w at hk
  linarith [hq.2]

lemma err_sq (hl : 0 < l) {v : Plane} (e : err l v ≤ q) :
    |‖v‖^2-l^2| ≤ q*l^2 := by
  rw [← div_le_iff₀ (by positivity : 0 < l^2)]
  have t : |(‖v‖^2-l^2)/l^2| ≤ q := by
    rw [sub_div,div_self (sq_pos_of_pos hl).ne']
    exact e
  rwa [abs_div,abs_of_pos (sq_pos_of_pos hl)] at t

lemma turn_large (hl : 0 < l) {u v : Plane} (hu : err l u ≤ 1/100)
    (hv : err l v ≤ 1/100) (h : err l (v-u) ≤ 1/100) (hc : 0 < Local.cross u v) :
    3/4 ≤ Local.cross u v/l^2 := by
  obtain ⟨a,b⟩ := abs_le.mp (err_sq hl hu)
  obtain ⟨c,d⟩ := abs_le.mp (err_sq hl hv)
  obtain ⟨e,f⟩ := abs_le.mp (err_sq hl h)
  rw [norm_sub_sq_real,real_inner_comm] at e f
  have t := sq_pos_of_pos hl
  have i : |⟪u,v⟫| ≤ 0.52*l^2 := by rw [abs_le]; constructor <;> linarith
  have m := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs] at m
  have p := mul_le_mul (show 0.99*l^2 ≤ ‖u‖^2 by linarith)
    (show 0.99*l^2 ≤ ‖v‖^2 by linarith) (by positivity) (by positivity)
  rw [le_div_iff₀ t]
  apply le_of_sq_le_sq _ hc.le
  rw [cross_sq]
  linarith only [p,m,sq_nonneg (l^2)]

end Orient.Swap.Str
