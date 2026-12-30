import SunHu.StaticBox

/-! Recover the exact chemical potential from the free-square support
inequality. Test it on dilated lattice patches before differentiating. -/
open LJ LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Thermal
variable {p : Powers} {l u t : ℝ} (P : SPair p.m p.n l)

theorem touch (hl : 0 < l) (hu : 0 < u) :
    (Gen.latEnergy p.m p.n l + P.cst/2 - Gen.latEnergy p.m p.n u)*density u ≤
      P.cst/2*density l := by
  let A := Gen.latEnergy p.m p.n l + P.cst/2 - Gen.latEnergy p.m p.n u
  let B := P.cst/2*density l
  have nn : 0 ≤ B := mul_nonneg (div_nonneg P.cst_nonneg zero_le_two) (density_pos hl).le
  change A*density u ≤ B
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨C,hc,g⟩ := HF_crystal_le p.n_gt p.hm hu
  have vf : Tendsto (fun L : ℝ => L+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have s := vf.eventually (support P hl (show 0 < ε/8 by positivity))
  obtain ⟨L,⟨h,r⟩,w⟩ :=
    (((eventually_ge_atTop 4).and (eventually_ge_atTop (16*B/ε))).and
      (s.and (cover p hu hc (abs_nonneg A) (show 0 < ε/8 by positivity)))).exists
  obtain ⟨k,S,x,e⟩ := w
  let v : S → Plane := fun i => Local.dg 1 + triPoint u i.val
  have a : Function.Injective v := fun _ _ b =>
    Subtype.ext (triPoint_injective hu (add_left_cancel b))
  have m (i : S) : v i ∈ squareBox (L+2) := by
    obtain ⟨y,b,d⟩ := (x i.val).mp i.property
    intro j
    have z := (PiLp.norm_apply_le _ j).trans d
    rw [Real.norm_eq_abs,PiLp.sub_apply] at z
    have t := abs_le.mp z
    rw [Set.mem_Icc]
    simp only [v,PiLp.add_apply,Local.dg_apply]
    constructor <;> linarith [(b j).1,(b j).2]
  have q := k a m
  rw [Fintype.card_coe] at q
  have q₁ := g S (Local.dg 1) u (by linarith)
  have f : A*((S.card:ℝ)-density u*L^2) ≥ -( |A| * |(S.card:ℝ)-density u*L^2|) := by
    rw [←abs_mul]
    exact neg_abs_le _
  have j : A*density u*L^2 ≤ (B+ε/8)*(L+2)^2 + ε/8*L^2 := by
    unfold v at q
    unfold A at e f ⊢
    unfold B
    linarith only [e,f,q₁,q]
  have n : 0 < L := by linarith
  have y : 16*B ≤ L*ε := (div_le_iff₀ ep).mp r
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos n)
  linarith [mul_le_mul_of_nonneg_right y n.le,mul_le_mul_of_nonneg_left h nn,
    mul_le_mul_of_nonneg_left (show 4*L+4 ≤ 2*L^2 by nlinarith) ep.le]

theorem ell_derivative (p : Powers) (h : 0 < t) :
    HasDerivAt p.ell (-(p.ell t)/(p.n*t)) t := by
  have v := (hasDerivAt_rpow_const (x:=t) (p:= -p.n⁻¹) (.inl h.ne')).const_mul p.a
  rw [rpow_sub_one h.ne'] at v
  convert v using 1 <;> unfold Powers.ell <;> have := p.n_pos <;> field_simp

theorem cst (h : 0 < t) (S : SPair p.m p.n (p.ell t)) :
    S.cst/2 = p.g t := by
  let A := S.cst/2
  let f := fun y => p.lat y + A*(p.ell y)^2/(p.ell t)^2
  have lp := p.ell_pos h
  have m : IsLocalMin f t := by
    filter_upwards [lt_mem_nhds h] with y hy
    have k := touch S lp (p.ell_pos hy)
    rw [p.lat_eq h,p.lat_eq hy] at k
    have s : 0 < √3 := by positivity
    have u := p.ell_pos hy
    change p.lat t + A*(p.ell t)^2/(p.ell t)^2 ≤ p.lat y + A*(p.ell y)^2/(p.ell t)^2
    unfold density at k
    unfold A
    field_simp at k ⊢
    linarith
  have a := (p.lat_deriv h).add (((ell_derivative p h).pow 2).const_mul A
    |>.div_const ((p.ell t)^2))
  have b := m.hasDerivAt_eq_zero a
  norm_num [A] at b
  have := p.n_pos
  unfold Powers.g
  field_simp at b
  linarith

end SunHu.Thermal
