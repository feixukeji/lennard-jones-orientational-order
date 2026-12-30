import Orient.Swap.Loc.Unique
import Orient.Swap.Loc.Area

/-! Comparing two positive stars in the same periodic support. Their
spacings can differ. The smaller star has a spoke in the larger one. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {l m lo hi : ℝ} {p : Period} {X : Cloud}
  {x y : Plane} {u v : Fin 6 → Plane} {S : Set Plane}

def wider (a : Params) : Params := {a with τ := 2*a.τ}

lemma wider_scale (w : Window) : ∀ᶠ a in table w, SpokeScale (wider a) := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have pos : 0 < η := hη
  intro L _ Ct _ ct _
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 7 < 26) 100,
    knobs_large (by decide : 7 < 26) (6*K/η)] with h t k
  have hp : 0 < h 7 := by linarith
  have h' := (div_lt_iff₀ pos).mp k
  refine .of_forall fun _ _ _ => ⟨show 2*(h 7)⁻¹ ≤ 1/50 from ?_,
    show 3*(2*(h 7)⁻¹)*K ≤ η from ?_⟩ <;> field_simp <;> linarith

lemma support_shift (hx : x ∈ support p X) (b : Lattice) : x+p.shift b ∈ support p X := by
  obtain ⟨y,hy,d,rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨y,hy,d+b,by dsimp only; rw [shift_add]; abel⟩

lemma support_distance {η : ℝ} (hs : separated p η X) (hL : η ≤ p.L)
    (hx : x ∈ support p X) (hy : y ∈ support p X) (ne : x ≠ y) : η ≤ ‖x-y‖ := by
  obtain ⟨b,hb,v,rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨d,hd,w,rfl⟩ := mem_iUnion₂.mp hy
  obtain ⟨x,mx,rfl⟩ := hb.1
  obtain ⟨y,my,rfl⟩ := hd.1
  dsimp only at ne ⊢
  by_cases e : x = y
  · subst y
    rw [add_sub_add_right_eq_sub,← shift_sub]
    exact hL.trans (shift_large p (sub_ne_zero.mpr fun h => ne (by rw [h])))
  rw [add_comm (p.shift v),add_comm (p.shift w)]
  exact (lift_sep hs mx my e v w).le

lemma star_exhaust (hl : 0 < l) (pos : Concrete.star S l lo hi 1.3 x u ≠ 0)
    (hy : y ∈ S) (hne : y ≠ x) (near : ‖y-x‖ ≤ 1.3*l) : ∃ i, u i = y := by
  by_contra no
  apply right_ne_zero_of_mul pos
  apply tprod_of_exists_eq_zero
  refine ⟨⟨y,hy⟩,?_⟩
  rw [ite_eq_right (show ¬(y = x ∨ y ∈ range u) from not_or.mpr ⟨hne,no⟩)]
  exact step_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hl).mpr near)) (by norm_num))

lemma star_radii (hl : 0 < l) (h : lo < hi) (small : hi ≤ 1/50)
    (pos : Concrete.star S l lo hi 1.3 x u ≠ 0) (i) :
    u i ≠ x ∧ ‖u i-x‖ ≤ 1.3*l := by
  have on := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul pos) i (Finset.mem_univ _)
  have e := fall_lt h (left_ne_zero_of_mul (left_ne_zero_of_mul on))
  rw [err,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < l^2)] at e
  have b := abs_lt.mp ((div_lt_iff₀ (by positivity : 0 < l^2)).mp e)
  have t := mul_le_mul_of_nonneg_right small (sq_nonneg l)
  constructor
  · intro eq
    rw [eq,sub_self,norm_zero] at b
    nlinarith
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

lemma star_step (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a)) (h : lo < hi) (small : hi ≤ 2*a.τ)
    (pos : Concrete.star S l lo hi 1.3 x u ≠ 0) (i) :
    ‖u (i+1)-x-rot6 (u i-x)‖ ≤ 6/5*(2*a.τ)*K₀ a := by
  have hp := hl.1
  have on (k) := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul pos) k (Finset.mem_univ _)
  have good (w) (g : fall lo hi (err l w) ≠ 0) : |‖w‖^2-l^2| ≤ 2*a.τ*l^2 := by
    have e := (fall_lt h g).le.trans small
    rw [err,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < l^2)] at e
    exact (div_le_iff₀ (by positivity)).mp e
  have spoke (k) := good _ (left_ne_zero_of_mul (left_ne_zero_of_mul (on k)))
  refine le_trans (hex_step hp (by positivity : 0 ≤ 2*a.τ) sc.1 (spoke i) (spoke (i+1)) ?_ ?_)
    (mul_le_mul_of_nonneg_left hl.2 (by positivity))
  · rw [sub_sub_sub_cancel_right]
    exact good _ (right_ne_zero_of_mul (left_ne_zero_of_mul (on i)))
  by_contra! bad
  apply right_ne_zero_of_mul (on i)
  have e := div_nonpos_of_nonpos_of_nonneg bad (sq_nonneg l)
  exact step_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma common_spoke (sc : SpokeScale (wider a)) (ht : 0 < a.τ) (hl : 0 < l) (hm : 0 < m)
    (hu : ∀ i, u i ∈ support p X) (hv : ∀ i, v i ∈ support p X)
    (pu : Concrete.star (support p X) l (a.τ/10) (a.τ/8) 1.3 x u ≠ 0)
    (pv : Concrete.star (support p X) m a.τ (2*a.τ) 1.3 y v ≠ 0)
    (d : Lattice) (hd : x+p.shift d = y) :
    ∃ i j, u i+p.shift d = v j := by
  have τ : 2*a.τ ≤ 1/50 := sc.1
  rcases le_total l m with le|le
  · obtain ⟨ne,r⟩ := star_radii hl (by linarith) (by linarith) pu 0
    have a := star_exhaust hm pv (support_shift (hu 0) d)
      (by rw [← hd]; exact fun e => ne (add_right_cancel e))
      (by rw [← hd,add_sub_add_right_eq_sub]; linarith)
    exact ⟨0,a.choose,a.choose_spec.symm⟩
  obtain ⟨ne,r⟩ := star_radii hm (by linarith) τ pv 0
  have e : y+p.shift (-d) = x := by rw [← hd,shift_neg]; abel
  have b := star_exhaust hl pu (support_shift (hv 0) (-d))
    (by rw [← e]; exact fun h => ne (add_right_cancel h))
    (by rw [← e,add_sub_add_right_eq_sub]; linarith)
  exact ⟨b.choose,0,by rw [b.choose_spec,shift_neg]; abel⟩

end Orient.Swap
