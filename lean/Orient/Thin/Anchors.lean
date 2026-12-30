import Orient.Thin.Image

/-! A rejected particle must be close to a retained particle. Among all
such particles we select one which can be removed at the smallest scale. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {η : ℝ} {p : Period} {X Y : Sites}
abbrev d (p : Period) := sepDist (some p)

lemma d_le (p : Period) (x y : Plane) (v) : d p x y ≤ ‖x-y+p.shift v‖ :=
  ciInf_le (f := fun v => ‖x-y+p.shift v‖)
    ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ v

lemma d_symm (p : Period) (x y : Plane) : d p x y = d p y x := by
  simp only [d,sepDist]
  rw [← (Equiv.neg (ℤ × ℤ)).iInf_comp]
  refine iInf_congr fun v => ?_
  change ‖x-y+p.shift (-v)‖ = _
  rw [p.shift_neg,show x-y + -p.shift v = -(y-x+p.shift v) by abel,norm_neg]

lemma d_pos {x y : Plane} (hx : x ∈ p.domain) (hy : y ∈ p.domain) (hne : x ≠ y) :
    0 < d p x y := by
  let f := fun v => ‖x-y+p.shift v‖
  have hfin : {v | f v ≤ f 0}.Finite := by
    have h := finite_lattice p.pos (A := Metric.closedBall 0 (f 0)) Metric.isBounded_closedBall
      ((rotP p.angle).symm (x-y))
    refine h.subset fun v hv => ?_
    change triPoint p.L v + _ ∈ Metric.closedBall 0 (f 0)
    rw [mem_closedBall_zero_iff,← (rotP p.angle).norm_map,map_add,
      LinearIsometryEquiv.apply_symm_apply,add_comm]
    exact hv
  have hz : 0 ∈ hfin.toFinset := hfin.mem_toFinset.mpr (show f 0 ≤ f 0 from le_rfl)
  obtain ⟨v,_,hv⟩ := hfin.toFinset.exists_min_image f ⟨0,hz⟩
  have hpos : 0 < f v := norm_pos_iff.mpr (by
    intro h
    have e : x+p.shift v = y+p.shift 0 := by
      rw [p.shift_zero,add_zero,← sub_eq_zero,show x+p.shift v-y=x-y+p.shift v by abel,h]
    exact hne (p.unique hx hy e).1)
  refine hpos.trans_le (le_ciInf fun w => ?_)
  rcases le_total (f w) (f 0) with h|h
  · exact hv w (hfin.mem_toFinset.mpr h)
  · exact (hv 0 hz).trans h

lemma hard_sep (hη : 0 < η) (hh : hard η p X ≠ 0) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → η < d p x y := by
  intro x hx y hy hxy
  by_contra! h
  have e : edge η p x y = 0 := by
    have hl : ¬0 < (d p x y - η)/η := not_lt.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hη.le)
    unfold edge step01
    rw [stepFn,ite_eq_right hl,zero_div]
  have ha : accept η p (X.erase x) x = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩) e
  exact hh (by rw [hard,Finset.prod_eq_zero (f := fun x => accept η p (X.erase x) x) hx ha,
    Real.sqrt_zero])

lemma edge_far (hη : 0 < η) {x y : Plane} (h : 2*η ≤ d p x y) : edge η p x y = 1 := by
  let a := (d p x y - η)/η
  have ha : 1 ≤ a := by rw [le_div_iff₀ hη]; linarith
  have h0 : 0 < a := by linarith
  change stepFn a / (stepFn a + stepFn (1-a)) = 1
  simp [stepFn,h0,show ¬ 0 < 1-a by linarith, (Real.exp_pos _).ne']

def Anchored (η : ℝ) (p : Period) (X Y : Sites) :=
  ∀ y ∈ Y, ∃ x ∈ X, d p y x < 2*η

lemma reject_anchor (hη : 0 < η) (k : ℕ) (hk : X.card + Y.card = k)
    (h : reject η p k X Y ≠ 0) : Anchored η p X Y := by
  induction k generalizing X Y with
  | zero =>
    have : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [Anchored,this]
  | succ k ih =>
    intro y hy
    by_contra! hfar
    have he : accept η p X y = 1 := Finset.prod_eq_one fun x hx => edge_far hη (hfar x hx)
    apply h
    rw [reject,Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero,zero_div]
    · intro z hz
      by_cases hzy : z = y
      · rw [hzy,he,sub_self,zero_mul]
      suffices e : reject η p k X (Y.erase z) = 0 by rw [e,mul_zero]
      by_contra he'
      have hc : X.card + (Y.erase z).card = k := by
        rw [Finset.card_erase_of_mem hz]; have := Finset.card_pos.mpr ⟨_,hz⟩; omega
      obtain ⟨x,hx,hd⟩ := ih hc he' y (Finset.mem_erase.mpr ⟨Ne.symm hzy,hy⟩)
      exact hd.not_ge (hfar x hx)
    · intro z hz
      by_contra he'
      have hc : (X.erase z).card + Y.card = k := by
        rw [Finset.card_erase_of_mem hz]; have := Finset.card_pos.mpr ⟨_,hz⟩; omega
      obtain ⟨x,hx,hd⟩ := ih hc he' y hy
      exact hd.not_ge (hfar x (Finset.mem_erase.mp hx).2)

lemma closest (hη : 0 < η) (hh : hard η p X ≠ 0) (ha : Anchored η p X Y)
    (hd : Disjoint X Y) (hY : Y.Nonempty) (hm : ∀ x ∈ X ∪ Y, x ∈ p.domain) :
    ∃ y ∈ Y, ∃ z ∈ X ∪ Y, y ≠ z ∧ ∃ t : ℝ, 0 < t ∧ t ≤ η ∧ d p y z < 2*t ∧
      ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a ≠ b → t ≤ d p a b := by
  let P := (Y ×ˢ (X ∪ Y)).filter fun a => a.1 ≠ a.2
  obtain ⟨y₀,hy₀⟩ := hY
  obtain ⟨x₀,hx₀,h₀⟩ := ha y₀ hy₀
  have hm₀ : (y₀,x₀) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hy₀,Finset.mem_union_left _ hx₀⟩,
      fun e => Finset.disjoint_left.mp hd hx₀ ((show y₀ = x₀ from e) ▸ hy₀)⟩
  obtain ⟨⟨y,z⟩,hyz,hl⟩ := P.exists_min_image (fun q => d p q.1 q.2) ⟨_,hm₀⟩
  obtain ⟨hmem,hne⟩ := Finset.mem_filter.mp hyz
  obtain ⟨hy,hz⟩ := Finset.mem_product.mp hmem
  have hpos := d_pos (hm y (Finset.mem_union_right _ hy)) (hm z hz) hne
  refine ⟨y,hy,z,hz,hne,min η (d p y z),lt_min hη hpos,min_le_left _ _,?_,?_⟩
  · have hle : d p y z ≤ d p y₀ x₀ := hl (y₀,x₀) hm₀
    rcases le_total η (d p y z) with h|h
    · rw [min_eq_left h]; exact hle.trans_lt h₀
    · rw [min_eq_right h]; linarith
  intro a hA b hB hab
  have h1 (u v : Plane) (hu : u ∈ Y) (hv : v ∈ X ∪ Y) (hne : u ≠ v) :
      min η (d p y z) ≤ d p u v := (min_le_right _ _).trans
    (hl (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hne⟩))
  rcases Finset.mem_union.mp hA with h|h
  · rcases Finset.mem_union.mp hB with h'|h'
    · exact (min_le_left _ _).trans (hard_sep hη hh a h b h' hab).le
    · rw [d_symm p a b]; exact h1 b a h' hA hab.symm
  · exact h1 a b h hB hab

end Orient.Thin
