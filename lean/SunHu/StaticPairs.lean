import SunHu.StaticBalance
import SunHu.MarkAverage

/-! The diagonal term and the angular chords in the strain observable.
Only ordered pairs of distinct mobile particles are charged. -/
open LJ LJ.Low LJ.Local LJ.LowStatement Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Thermal

variable {p : Powers} {k : ℕ} {t l q : ℝ} (A : Pairs p)

def cost (t : ℝ) (x : Fin k → Plane) (i j : Fin k) :=
  if i = j then 0 else A.ground.w (dilate (stretch p t)⁻¹ x i - dilate (stretch p t)⁻¹ x j)

theorem cost_nn (h : 0 < t) {x : Fin k → Plane} (u : Function.Injective x) (i j : Fin k) :
    0 ≤ cost A t x i j := by
  unfold cost
  split
  · exact le_rfl
  · next ne => exact A.ground.w_nonneg (sub_ne_zero.mpr
      ((dilate_inj (inv_pos.mpr (sp p h)) u).ne ne))

theorem cost_total (t : ℝ) (x : Fin k → Plane) :
    (∑ i, ∑ j, cost A t x i j) ≤ 2*U p t x := by
  let P := A.ground
  let y := dilate (stretch p t)⁻¹ x
  have z : P.cst = 0 := by rw [SPair.cst,A.zero,mul_zero]
  have v := P.siteSum_eq p.n_gt p.hm p.a_pos
  have g : siteSum p.m p.n p.a / 2 = p.e := by
    unfold siteSum Powers.e Gen.e Powers.a; ring
  rw [z] at v
  have a : -P.K.F 0 = 2*p.e := by linarith
  have e (i j : Fin k) : Gen.V p.m p.n ‖y i-y j‖ =
      P.K.F (y i-y j) + (cost A t x i j + if i = j then 2*p.e else 0) := by
    rw [P.V_eq_add]
    by_cases b : i = j
    · simp only [cost,b,ite_true,sub_self,P.w_zero p.n_gt p.hm,zero_add,a]
    · rw [cost,ite_eq_right b,ite_eq_right b,add_zero]
  have q₁ := P.K.quad_nonneg P.kpos (fun _ => 1) y
  simp only [one_mul] at q₁
  have f : 2 * Gen.energy p.m p.n y = ∑ i, ∑ j, Gen.V p.m p.n ‖y i-y j‖ := by
    rw [←HF_energy p.n_gt p.hm,HF]
    ring
  simp_rw [e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at f
  change _ ≤ 2*(Gen.energy p.m p.n y-p.e*k)
  linarith

def strength (p : Powers) (A : Pairs p) := A.ground.quad.choose
theorem strength_pos : 0 < strength p A := A.ground.quad.choose_spec.1

theorem scaled_length (p : Powers) (h : 0 < t) (v : Plane) :
    ‖(stretch p t)⁻¹ • v‖^2/p.a^2 = ‖v‖^2/(p.ell t)^2 := by
  have y := sp p h
  have r := p.a_pos
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr y)]
  change _ = ‖v‖^2/(p.a*stretch p t)^2
  field_simp

theorem cost_bound (h : 0 < t) {x : Fin k → Plane} (i j : Fin k)
    (b : lengthOK (p.ell t) (1/50) (x i-x j)) :
    strength p A*|‖x i-x j‖^2/(p.ell t)^2-1|^2 ≤ cost A t x i j := by
  have r : i ≠ j := by intro e; subst j; norm_num [lengthOK] at b
  rw [cost,ite_eq_right r,dilate,dilate,←smul_sub,sq_abs,←scaled_length p h]
  have d := A.ground.quad.choose_spec.2 ((stretch p t)⁻¹ • (x i-x j))
  rw [scaled_length p h] at d
  have g := d b
  rw [←scaled_length p h] at g
  exact g

def margin (l : ℝ) := 1.3*l+1
def side (l : ℝ) (s : ℕ) := (s:ℝ)+2*margin l
def interior (l : ℝ) (Y : Config) := Y.shift (-Local.dg (margin l))

def sample (l : ℝ) (s : ℕ) (S : Config) (x : Fin k → Plane) :=
  interior l ((S.out (Local.square 0 (side l s))).add x)

theorem valid_index (lp : 0 < l) {s : ℕ} {S : Config} {x : Fin k → Plane} {y v : Plane}
    (m : y ∈ (tile s).points (sample l s S x))
    (b : v ∈ insert 0 (spokes l (sample l s S x) y)) :
    ∃ i, x i = y+v+Local.dg (margin l) ∧ dist y (x i-Local.dg (margin l)) ≤ 1.3*l := by
  have u : y+v ∈ (sample l s S x).1 ∧ ‖v‖ ≤ 1.3*l := by
    rcases mem_insert.mp b with e|a
    · rw [e,add_zero,norm_zero]
      exact ⟨((Window.mem_points _ _ _).mp m).1,by linarith⟩
    · exact ⟨((Rigid.spoke_iff _ _ _ _).mp a).1,((Rigid.spoke_iff _ _ _ _).mp a).2.2⟩
  have a : y+v+Local.dg (margin l) ∈ ((S.out (Local.square 0 (side l s))).add x).1 := by
    rw [← Config.mem_shift (z:= -Local.dg (margin l)),add_neg_cancel_right]
    exact u.1
  have h : y+v+Local.dg (margin l) ∈ Local.square 0 (side l s) := by
    intro i
    have b := (PiLp.norm_apply_le v i).trans u.2
    rw [Real.norm_eq_abs] at b
    have e : 0 ≤ y i ∧ y i < 0+s := ((Window.mem_points _ _ _).mp m).2 i
    simp only [PiLp.add_apply,Local.dg_apply,PiLp.zero_apply,side,margin]
    constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,e.1,e.2]
  obtain ⟨i,e⟩ := a.resolve_right (fun g => g.2 h)
  exact ⟨i,e,by rw [e,add_sub_cancel_right,dist_eq_norm,show y-(y+v) = -v by abel,norm_neg]
                exact u.2⟩

end SunHu.Thermal
