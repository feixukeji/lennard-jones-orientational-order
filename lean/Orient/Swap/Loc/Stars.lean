import Orient.Swap.Loc.Bounds

/-! Exact locality of a star, including the sum over trigger witnesses. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

def Close (p : Period) (z : Plane) (d : ℝ) (x : Plane) :=
  ∃ v, ‖x+p.shift v-z‖ ≤ d

def Agree (p : Period) (z : Plane) (d : ℝ) (X Y : Cloud) :=
  ∀ x : Plane × Bits, Close p z d x.1 → (x ∈ X ↔ x ∈ Y)

variable {p : Period} {z x : Plane} {d l lo hi gap : ℝ} {X Y : Cloud}
  {S T : Set Plane} {a : Params} {i : ℕ}

lemma close_lift (h : ‖liftAt p z x-z‖ ≤ d) : Close p z d x := by
  obtain ⟨v,e⟩ : ∃ v, liftAt p z x = x-p.shift v := ⟨_,rfl⟩
  exact ⟨-v,by rw [shift_neg,← sub_eq_add_neg,← e]; exact h⟩

lemma Agree.symm (h : Agree p z d X Y) : Agree p z d Y X := fun x hx => (h x hx).symm

lemma Agree.keep (h : Agree p z d X Y) (k : ℕ) :
    Agree p z d (keepBits k X) (keepBits k Y) := by
  intro x hx
  simp only [keepBits,Finset.mem_image]
  refine exists_congr fun y => and_congr_left fun e => h y ?_
  rwa [← show x.1 = y.1 from (congrArg Prod.fst e).symm]

lemma Agree.support_iff (h : Agree p z d X Y) (hx : Close p z d x) :
    x ∈ support p X ↔ x ∈ support p Y := by
  obtain ⟨v,hv⟩ := hx
  simp only [support,Period.lift,Period.central,points,mem_iUnion,mem_inter_iff,mem_image,
    Finset.mem_coe,mem_range,exists_prop]
  refine exists_congr fun y => and_congr_left fun ⟨w,e⟩ =>
    and_congr_left' (exists_congr fun u => and_congr_left fun eu => h u ⟨w+v,?_⟩)
  rw [eu,shift_add,← add_assoc,add_comm y, e]
  exact hv

lemma Agree.near (h : Agree p z d X Y) (hx : Close p z (d-2*l) x)
    (y : Plane) (hy : ‖y-x‖ ≤ 2*l) : y ∈ support p X ↔ y ∈ support p Y := by
  obtain ⟨v,hv⟩ := hx
  refine h.support_iff ⟨v,?_⟩
  have t := norm_sub_le_norm_sub_add_norm_sub (y+p.shift v) (x+p.shift v) z
  rw [add_sub_add_right_eq_sub] at t
  linarith

lemma star_eq (hl : 0 < l) (hgap : gap < 1.34)
    (h : ∀ y, ‖y-x‖ ≤ 2*l → (y ∈ S ↔ y ∈ T)) (y : Fin 6 → Plane) :
    Concrete.star S l lo hi gap x y = Concrete.star T l lo hi gap x y := by
  let g := fun u : Plane => if u = x ∨ u ∈ range y then (1:ℝ) else
    rise gap 1.34 (‖u-x‖/l)
  unfold Concrete.star
  apply congrArg (_ * ·)
  change (∏' u : S, g u) = ∏' u : T, g u
  rw [tprod_subtype,tprod_subtype]
  refine tprod_congr fun u => ?_
  by_cases near : ‖u-x‖ ≤ 2*l
  · simp only [Set.mulIndicator,h u near]
  have off : g u = 1 := by
    unfold g
    split
    · rfl
    have e : 2 ≤ ‖u-x‖/l := (le_div_iff₀ hl).mpr (not_le.mp near).le
    exact step_one ((one_le_div (by linarith : 0 < 1.34-gap)).mpr (by linarith))
  simp [Set.mulIndicator,off]

lemma fall_lt {r b t : ℝ} (h : r < b) (g : fall r b t ≠ 0) : t < b := by
  by_contra! e
  exact g (step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr h.le)))

lemma spoke_near (hl : 0 < l) (hlh : lo < hi) (hi' : hi ≤ 1)
    {y : Fin 6 → Plane} (g : Concrete.star S l lo hi gap x y ≠ 0) (k : Fin 6) :
    ‖y k-x‖ ≤ 2*l := by
  have t := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul g) k (Finset.mem_univ _)
  have e := (abs_lt.mp (fall_lt hlh (left_ne_zero_of_mul (left_ne_zero_of_mul t)))).2
  have le := (div_lt_iff₀ (show 0 < l^2 by positivity)).mp
    (by linarith : ‖y k-x‖^2/l^2 < 2)
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

lemma trigger_eq (hl : 0 < l) (hτ : 0 < a.τ) (ht : a.τ ≤ 1)
    (h : ∀ y, ‖y-x‖ ≤ 2*l → (y ∈ S ↔ y ∈ T)) (σ : Bits) :
    trigger a l i S (x,σ) = trigger a l i T (x,σ) := by
  let lo := a.tol i
  let hi := (a.tol i+a.tol (i+1))/2
  have tol : lo < hi ∧ hi ≤ 1 := by
    have b : 1/((i:ℝ)+1+1) < 1/((i:ℝ)+1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have e : a.tol i < a.tol (i+1) := by
      unfold Params.tol
      push_cast
      gcongr
    have u : a.tol (i+1) ≤ 1 := by
      unfold Params.tol
      have s : 0 ≤ a.τ/8*(1/(((i+1:ℕ):ℝ)+1)) := by positivity
      linarith
    unfold lo hi
    constructor <;> linarith
  let W := fun B : Set Plane => {y : Fin 6 → Plane | Function.Injective y ∧
    ∀ k, y k ∈ B ∧ y k ≠ x}
  let g := fun y => Concrete.star S l lo hi 1.31 x y
  have eq : (∑' y : W S, g y) = ∑' y : W T, Concrete.star T l lo hi 1.31 x y := by
    simp_rw [← star_eq (lo := lo) (hi := hi) hl (by norm_num : (1.31:ℝ) < 1.34) h]
    change (∑' y : W S, g y) = ∑' y : W T, g y
    rw [tsum_subtype,tsum_subtype]
    refine tsum_congr fun y => ?_
    by_cases off : g y = 0
    · simp [indicator,off]
    have ew : y ∈ W S ↔ y ∈ W T := and_congr_right' (forall_congr' fun k =>
      and_congr_left' (h _ (spoke_near hl tol.1 tol.2 off k)))
    by_cases k : y ∈ W T <;> simp [indicator,ew,k]
  unfold trigger
  split
  · rfl
  exact congrArg (fun t : ℝ => 1-t/6) eq

end Orient.Swap
