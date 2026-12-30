import Orient.Rigid.Charts
import Orient.Vib.Gra.Lift

/-! Transfer chart coverage, adjacency and orientation to physical
coordinates with a root chosen in the lift. -/
noncomputable section
open LJ LJ.Local Metric Set
namespace Orient.Vib

def units (l : ℝ) (z x : Plane) := l⁻¹ • (x-z)

variable {l q : ℝ} {S : Config} {z x y : Plane}

lemma units_sub (l : ℝ) (z x y : Plane) :
    units l z y-units l z x = l⁻¹ • (y-x) := by
  rw [units,units,← smul_sub,sub_sub_sub_cancel_right]

lemma unit_dist (hl : 0 < l) (z x y : Plane) :
    ‖units l z y-units l z x‖ = ‖y-x‖/l := by
  rw [units_sub,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

lemma unit_norm (hl : 0 < l) (z x : Plane) :
    ‖units l z x‖ = ‖x-z‖/l := by
  rw [units,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

lemma unit_inj (hl : 0 < l) (z : Plane) : Function.Injective (units l z) :=
  fun _ _ e => sub_left_injective (smul_right_injective _ (inv_ne_zero hl.ne') e)

def normalized (S : Config) (z : Plane) (hl : 0 < l) : Config :=
  ⟨units l z '' S.val,by
    intro r
    apply ((S.2 (r*l+‖z‖)).image (units l z)).subset
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    rw [mem_closedBall_zero_iff,unit_norm hl,div_le_iff₀ hl] at h
    exact ⟨x,⟨hx,mem_closedBall_zero_iff.mpr
      ((norm_le_norm_sub_add _ _).trans (add_le_add_left h _))⟩,rfl⟩⟩

lemma near_units (hl : 0 < l) (z : Plane) :
    near 1 (units l z x) (units l z y) ↔ near l x y := by
  rw [near,near,unit_dist hl,mul_one,div_le_iff₀ hl,(unit_inj hl z).ne_iff]

lemma err_units (hl : 0 < l) (z x y : Plane) :
    err 1 (units l z y-units l z x) = err l (y-x) := by
  rw [err,err,unit_dist hl,div_pow,one_pow,div_one]

lemma cross_units (l : ℝ) (z x y w : Plane) :
    Local.cross (units l z y-units l z x) (units l z w-units l z x) =
      Local.cross (y-x) (w-x)/l^2 := by
  simp only [units_sub,Local.cross,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem good_units (hl : 0 < l) (z : Plane) (h : Good l q S.val x) :
    Good 1 q (normalized S z hl).val (units l z x) := by
  obtain ⟨hx,v,inj,mem,all,e⟩ := h
  refine ⟨mem_image_of_mem _ hx,units l z ∘ v,(unit_inj hl z).comp inj,
    fun i => ⟨mem_image_of_mem _ (mem i).1,(near_units hl z).mpr (mem i).2⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩ hn
    obtain ⟨i,hi⟩ := all y hy ((near_units hl z).mp hn)
    exact ⟨i,congrArg _ hi⟩
  intro i
  simp only [Function.comp_apply,err_units hl,cross_units]
  exact ⟨(e i).1,(e i).2.1,div_pos (e i).2.2 (by positivity)⟩

def disc (S : Config) (z : Plane) (l u : ℝ) := S.val ∩ closedBall z (u*l)

structure DiscChart (S : Config) (z : Plane) (l u : ℝ) where
  index : Plane → Lattice
  angle : ℝ
  root : index z = 0
  inj : InjOn index (disc S z l u)
  close : ∀ x ∈ disc S z l u, ‖triPoint 1 (index x) - rotP angle (units l z x)‖ ≤ u/10
  fill : ∀ i, ‖triPoint 1 i‖ ≤ 9/10*u → i ∈ index '' disc S z l u
  edges : ∀ x ∈ disc S z l u, ∀ y ∈ disc S z l u, near l x y ↔ hex (index y-index x) = 1
  ccw : ∀ x ∈ disc S z l u, ∀ y ∈ disc S z l u, ∀ w ∈ disc S z l u,
    near l x y → near l x w → near l y w → 0 < Local.cross (y-x) (w-x) →
    0 < Local.cross (triPoint 1 (index y-index x)) (triPoint 1 (index w-index x))

def DiscCoverage (q : ℝ) :=
  ∀ (S : Config) (z : Plane) (l u : ℝ), 0 < l → 10 ≤ u → z ∈ S.val →
    (∀ x ∈ disc S z l (4*u), Good l q S.val x) → Nonempty (DiscChart S z l u)

lemma disc_iff (hl : 0 < l) (u : ℝ) (hx : x ∈ S.val) :
    units l z x ∈ disc (normalized S z hl) 0 1 u ↔ x ∈ disc S z l u := by
  simp only [disc,mem_inter_iff,mul_one,unit_norm hl,
    div_le_iff₀ hl,mem_closedBall,dist_eq_norm,sub_zero]
  exact and_congr (iff_of_true (mem_image_of_mem _ hx) hx) Iff.rfl

def CoverageAt (ε q : ℝ) :=
  ∀ (S : Config) (z : Plane) (l u : ℝ), 0 < l → 10 ≤ u → z ∈ S.val →
    (∀ x ∈ disc S z l (4*u), Good l q S.val x) →
    ∃ c : DiscChart S z l u, ∀ x ∈ disc S z l u,
      ‖triPoint 1 (c.index x) - rotP c.angle (units l z x)‖ ≤ u/ε

abbrev TightCoverage := CoverageAt 1000

lemma precise_coverage (charts : Charts) {ε : ℝ} (ge : 10 ≤ ε) :
    ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ q, 0 < q → q ≤ q₁ → CoverageAt ε q := by
  obtain ⟨q₀,C,hq,hC,chart⟩ := charts
  have ep : 0 < ε := by linarith
  refine ⟨min q₀ ((1/(2*ε*C))^2),by positivity,?_⟩
  intro q hq' small S z l u hl hu hz good
  have p : 0 < u := by linarith
  have qC : C*Real.sqrt q ≤ 1/(2*ε) := by
    have a := (Real.sqrt_le_iff.mpr
      ⟨by positivity,(le_min_iff.mp small).2⟩ : Real.sqrt q ≤ 1/(2*ε*C))
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*ε*C)).mp a]
  let T := normalized S z hl
  let D := T.val ∩ closedBall 0 u
  have loc {w : ℝ} (x : Plane) (hx : x ∈ S.val) :
      units l z x ∈ T.val ∩ closedBall 0 w ↔ x ∈ disc S z l w := by
    simpa only [disc,mul_one] using disc_iff (z := z) hl w hx
  have hg : ∀ a ∈ T.val ∩ closedBall 0 (4*u), Good 1 q T.val a := by
    rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
    exact good_units hl z (good x ((loc x hx).mp ⟨mem_image_of_mem _ hx,ha⟩))
  have ez : units l z z = 0 := by simp [units]
  have zD : units l z z ∈ D := (loc z hz).mpr ⟨hz,mem_closedBall_self (by positivity)⟩
  obtain ⟨v,b,θ,inj,fit,fill,edges,sign⟩ :=
    chart q hq' (le_min_iff.mp small).1 T 0 u hu hg ⟨_,zD⟩
  let f := fun x => v (units l z x)-v (units l z z)
  have mem (x) (hx : x ∈ disc S z l u) : units l z x ∈ D := (loc x hx.1).mpr hx
  have diff (x y) : f y-f x = v (units l z y)-v (units l z x) :=
    sub_sub_sub_cancel_right _ _ _
  have root : ‖triPoint 1 (v (units l z z))-b‖ ≤ C*Real.sqrt q*u := by
    simpa only [ez,sub_zero,map_zero,add_zero] using fit _ zD
  have cap := mul_le_mul_of_nonneg_right qC p.le
  have cap' : C*Real.sqrt q*u ≤ (u/ε)/2 := cap.trans_eq (by ring)
  have sml : u/ε ≤ u/10 := div_le_div_of_nonneg_left p.le (by norm_num) ge
  have precise (x) (hx : x ∈ disc S z l u) :
      ‖triPoint 1 (f x) - rotP θ (units l z x)‖ ≤ u/ε := by
    have a := fit _ (mem x hx)
    rw [sub_zero] at a
    unfold f
    rw [← triPoint_sub,show ∀ x y z : Plane, x-y-z = (x-(b+z))-(y-b) by intros; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨⟨f,θ,sub_self _,fun x hx y hy e => unit_inj hl z
    (inj (mem x hx) (mem y hy) (sub_left_injective e)),
    fun x hx => (precise x hx).trans (by linarith),?_,?_,?_⟩,precise⟩
  · intro i hi
    have g : ‖triPoint 1 (i+v (units l z z))-b‖ ≤ (1-C*Real.sqrt q)*u := by
      rw [triPoint_add,add_sub_assoc]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨_,⟨⟨x,hx,rfl⟩,hd⟩,e⟩ := fill _ g
    exact ⟨x,(loc _ hx).mp ⟨mem_image_of_mem _ hx,hd⟩,by unfold f; rw [e,add_sub_cancel_right]⟩
  · intro x hx y hy
    rw [diff,← near_units hl z]
    exact edges _ (mem _ hx) _ (mem _ hy)
  intro x hx y hy w hw xy xw yw orient
  rw [diff,diff]
  exact sign _ (mem _ hx) _ (mem _ hy) _ (mem _ hw) ((near_units hl z).mpr xy)
    ((near_units hl z).mpr xw) ((near_units hl z).mpr yw)
    (by rw [cross_units]; exact div_pos orient (by positivity))

lemma tight_coverage (charts : Charts) :
    ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ q, 0 < q → q ≤ q₁ → TightCoverage q :=
  precise_coverage charts (by norm_num)

lemma disc_coverage (charts : Charts) :
    ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ q, 0 < q → q ≤ q₁ → DiscCoverage q := by
  obtain ⟨q₁,hq,h⟩ := tight_coverage charts
  refine ⟨q₁,hq,?_⟩
  intro q p l S z x u hx hu hz good
  obtain ⟨c,_⟩ := h q p l S z x u hx hu hz good
  exact ⟨c⟩

end Orient.Vib
