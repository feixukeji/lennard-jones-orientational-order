import Orient.Swap.Loc.Range

/-! In a separated cloud a single oriented edge determines a positive
refill star. Continue along the horizontal and vertical lattice edges. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {l : ℝ} {R : ℕ} {F G : Patch} {T S : Set Plane}

def SpokeScale (a : Params) := a.τ ≤ 1/50 ∧ 3*a.τ*K₀ a ≤ a.η

lemma spoke_scale (w : Window) : ∀ᶠ a in table w, SpokeScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η e
  have pos : 0 < η := e
  intro L _ Ct _ ct _
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 7 < 26) 50,
    knobs_large (by decide : 7 < 26) (3*K/η)] with x b t
  have k : 0 < x 7 := by linarith
  refine .of_forall fun _ _ _ => ⟨show (x 7)⁻¹ ≤ 1/50 by rw [one_div]; gcongr,
    show 3*(x 7)⁻¹*K ≤ η from ?_⟩
  have u := (div_lt_iff₀ pos).mp t
  field_simp
  linarith

def FacesGood (a : Params) (l : ℝ) (V : Finset Lattice) (F : Patch) :=
  ∀ v ∈ V, ∀ k : Fin 6, ‖F (v+eu (k+1))-F v - rot6 (F (v+eu k)-F v)‖ ≤ 6/5*a.τ*l

lemma faces_good (t : SpokeScale a) (τ : 0 < a.τ) (hl : 0 < l) {V : Finset Lattice}
    (pos : (∏ v ∈ V, Concrete.star S l (a.τ/10) (a.τ/8) 1.3 (F v)
      (fun k => F (v+eu k))) ≠ 0) : FacesGood a l V F := by
  intro v hv k
  let d := fun k => F (v+eu k)-F v
  have g := left_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp pos v hv)
  have on (j : Fin 6) := Finset.prod_ne_zero_iff.mp g j (Finset.mem_univ _)
  have err' (x) (h : fall (a.τ/10) (a.τ/8) (err l x) ≠ 0) :
      |‖x‖^2-l^2| ≤ a.τ*l^2 := by
    have u := fall_lt (by linarith) h
    rw [err,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < l^2)] at u
    exact (div_le_iff₀ (by positivity : 0 < l^2)).mp (by linarith)
  have spoke (j : Fin 6) : |‖d j‖^2-l^2| ≤ a.τ*l^2 :=
    err' _ (left_ne_zero_of_mul (left_ne_zero_of_mul (on j)))
  refine hex_step hl τ.le t.1 (spoke k) (spoke (k+1)) ?_ ?_
  · rw [show d (k+1)-d k = F (v+eu (k+1))-F (v+eu k) by unfold d; abel]
    exact err' _ (right_ne_zero_of_mul (left_ne_zero_of_mul (on k)))
  by_contra! h
  apply right_ne_zero_of_mul (on k)
  have e := div_nonpos_of_nonpos_of_nonneg h (sq_nonneg l)
  exact step_zero (div_nonpos_of_nonpos_of_nonneg
    (by change Local.cross (d k) (d (k+1))/l^2 - 1/2 ≤ 0; linarith) (by norm_num))

lemma spoke_mem {V : Finset Lattice} {v : Lattice} (h : v ∈ V) (k : Fin 6) :
    v+eu k ∈ extend V :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(v,k),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩)

lemma spokes_eq {V : Finset Lattice} (t : SpokeScale a) (τ : 0 < a.τ)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a)) (p : FacesGood a l V F) (q : FacesGood a l V G)
    (sep : ∀ u ∈ extend V, F u ≠ G u → a.η ≤ ‖F u-G u‖)
    {v : Lattice} (hv : v ∈ V) (base : F v = G v)
    {j : Fin 6} (edge : F (v+eu j) = G (v+eu j)) :
    ∀ k, F (v+eu k) = G (v+eu k) := by
  let P := fun k : Fin 6 => F (v+eu k) = G (v+eu k)
  have step (k) (e : P k) : P (k+1) := by
    by_contra ne
    have m := sep _ (spoke_mem hv (k+1)) ne
    have u := p v hv k
    unfold P at e
    rw [base,e] at u
    have r := (norm_sub_le_norm_sub_add_norm_sub (F (v+eu (k+1))-G v)
      (rot6 (G (v+eu k)-G v)) (G (v+eu (k+1))-G v))
    rw [sub_sub_sub_cancel_right,norm_sub_rev (rot6 _)] at r
    linarith [q v hv k,t.2,mul_le_mul_of_nonneg_left hl.2 τ.le,mul_pos τ hl.1]
  have all (m : Fin 6) : P (j+m) := by
    have b : P (j+0) := by simpa [P] using edge
    have c : P (j+1) := step j edge
    have d : P (j+2) := by rw [show (2 : Fin 6) = 1+1 from rfl,← add_assoc]; exact step _ c
    have e : P (j+3) := by rw [show (3 : Fin 6) = 2+1 from rfl,← add_assoc]; exact step _ d
    have f : P (j+4) := by rw [show (4 : Fin 6) = 3+1 from rfl,← add_assoc]; exact step _ e
    have g : P (j+5) := by rw [show (5 : Fin 6) = 4+1 from rfl,← add_assoc]; exact step _ f
    fin_cases m <;> first | exact b | exact c | exact d | exact e | exact f | exact g
  intro k
  simpa [P] using all (k-j)

lemma refill_patch {v : Lattice} :
    v ∈ patch R false ↔ rad v ≤ 5*R+R/2 := by
  simp only [patch,Concrete.box,Finset.mem_filter,Finset.mem_product,
    Finset.mem_Icc,Bool.false_eq_true,↓reduceIte,rad]
  omega

def anchor (R : ℕ) : Lattice := ((5*R:ℕ),0)

lemma anchor_band (a : Params) (j : ℕ) (hr : 0 < a.R j) :
    anchor (a.R j) ∈ band a j ∧ anchor (a.R j)+eu 1 ∈ band a j := by
  simp [anchor,band,rad,eu]
  omega

private lemma along {x y b : ℤ} (P : ℤ → Prop) (base : P x) (hx : x.natAbs ≤ b)
    (hy : y.natAbs ≤ b) (step : ∀ u w : ℤ, u.natAbs ≤ b → w.natAbs ≤ b →
      (w-u).natAbs = 1 → P u → P w) : P y := by
  rcases le_total x y with h|h
  · induction y, h using Int.leInduction with
    | base => exact base
    | succ y h ih => exact step y _ (by omega) hy (by omega) (ih (by omega))
  induction y, h using Int.leInductionDown with
  | base => exact base
  | pred y h ih => exact step y _ (by omega) hy (by omega) (ih (by omega))

lemma patch_connected (P : Lattice → Prop) (base : P (anchor R))
    (step : ∀ v ∈ patch R false, ∀ k, v+eu k ∈ patch R false → P v → P (v+eu k)) :
    ∀ v ∈ patch R false, P v := by
  rintro ⟨x,y⟩ h
  simp only [refill_patch,rad] at h
  let b : ℤ := ↑(5*R+R/2)
  have row : P (x,0) := by
    refine along (b := b) (x := ↑(5*R:ℕ)) (fun u => P (u,0)) base (by unfold b; omega)
      (by unfold b; omega) ?_
    intro u w hu hw e p
    unfold b at hu hw
    have a : (u,0) ∈ patch R false := refill_patch.mpr (by unfold rad; simp; omega)
    rcases (show w = u+1 ∨ w = u-1 by omega) with rfl|rfl
    · exact step _ a 0 (refill_patch.mpr (by simp [eu,rad]; omega)) p
    · exact step _ a 3 (refill_patch.mpr (by simp [eu,rad]; omega)) p
  refine along (b := b) (x := 0) (fun u => P (x,u)) row (by unfold b; omega)
    (by unfold b; omega) ?_
  intro u w hu hw e p
  unfold b at hu hw
  have a : (x,u) ∈ patch R false := refill_patch.mpr (by unfold rad; omega)
  rcases (show w = u+1 ∨ w = u-1 by omega) with rfl|rfl
  · simpa [eu] using step _ a 1 (refill_patch.mpr (by simp [eu,rad]; omega)) p
  · simpa [eu,sub_eq_add_neg] using step _ a 4 (refill_patch.mpr (by simp [eu,rad]; omega)) p

end Orient.Swap
