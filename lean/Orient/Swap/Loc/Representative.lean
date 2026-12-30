import Orient.Swap.Loc.Core

/-! Place a whole open perturbation disc inside the fundamental domain,
including when the requested lift projects exactly to a corner. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
namespace Orient.Swap

variable {p : Period} {x y : Plane} {d : ℝ}

def fromCoords (p : Period) (r s : ℝ) := rotP p.angle !₂[r+s/2,Real.sqrt 3/2*s]

lemma coords_left (p : Period) (x : Plane) :
    fromCoords p (projection p.angle true x) (projection p.angle false x) = x := by
  have e : 0 < Real.sqrt 3 := by positivity
  apply (rotP p.angle).symm.injective
  rw [fromCoords,LinearIsometryEquiv.symm_apply_apply]
  ext i
  fin_cases i <;> simp [projection]
  field_simp
  ring

lemma coords_right (p : Period) (a b : ℝ) (i : Bool) :
    projection p.angle i (fromCoords p a b) = if i then a else b := by
  have e : 0 < Real.sqrt 3 := by positivity
  cases i <;> simp [projection,fromCoords] <;> field_simp
  ring

lemma coords_shift (p : Period) (i : Bool) (v : Lattice) :
    projection p.angle i (p.shift v) = p.L*latticeCoord i v := by
  have e : 0 < Real.sqrt 3 := by positivity
  cases i <;> simp [projection,Period.shift,latticeCoord,triPoint] <;> field_simp
  ring

lemma coords_mem (h : ∀ i, projection p.angle i x ∈ Ico (0:ℝ) p.L) : x ∈ p.domain := by
  have hp := p.pos
  let f := fun i => projection p.angle i x/p.L
  have e (i) : f i ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (h i).1 hp.le,(div_lt_one hp).mpr (h i).2⟩
  refine ⟨_,e true,_,e false,?_⟩
  have g (i) : projection p.angle i x =
      projection p.angle i (f true • p.shift (1,0) + f false • p.shift (0,1)) := by
    cases i <;> simp [f,map_add,map_smul,coords_shift,latticeCoord] <;> field_simp
  exact (coords_left p x).symm.trans (by rw [g true,g false,coords_left])

lemma coords_small {d : ℝ} (h : 0 ≤ d)
    (b : ∀ i, |projection p.angle i x| ≤ d) : ‖x‖ ≤ 2*d := by
  let u := projection p.angle true x
  let v := projection p.angle false x
  have hu : u^2 ≤ d^2 := by simpa [u] using pow_le_pow_left₀ (abs_nonneg _) (b true) 2
  have hv : v^2 ≤ d^2 := by simpa [v] using pow_le_pow_left₀ (abs_nonneg _) (b false) 2
  have e : ‖x‖^2 = u^2+u*v+v^2 := by
    conv_lhs => rw [← coords_left p x,fromCoords,LinearIsometryEquiv.norm_map,norm_sq_coord]
    change (u+v/2)^2+(Real.sqrt 3/2*v)^2 = _
    linear_combination (v^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (u-v)]) (by positivity)

lemma inside_coords {t L d : ℝ} (hd : 0 < d) (hl : 6*d ≤ L) (ht : t ∈ Ico (0:ℝ) L) :
    ∃ r ∈ Icc (3*d) (L-3*d), |r-t| ≤ 3*d := by
  rcases lt_or_ge t (3*d) with h|h
  · exact ⟨3*d,⟨le_rfl,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith [ht.1]⟩⟩
  rcases lt_or_ge (L-3*d) t with h'|h'
  · exact ⟨L-3*d,⟨by linarith,le_rfl⟩,abs_le.mpr ⟨by linarith [ht.2],by linarith⟩⟩
  exact ⟨t,⟨h,h'⟩,by rw [sub_self,abs_zero]; positivity⟩

lemma representative (p : Period) (x : Plane) (hd : 0 < d) (hl : 6*d ≤ p.L) :
    ∃ c : Plane, ∃ v : Lattice, ∀ y ∈ Metric.ball c d,
      y ∈ p.domain ∧ ‖y+p.shift v-x‖ ≤ 7*d := by
  let t := fun i => projection p.angle i x
  let v : Lattice := (⌊t true/p.L⌋,⌊t false/p.L⌋)
  let u := x-p.shift v
  have hu (i) : projection p.angle i u ∈ Ico (0:ℝ) p.L := by
    have e : latticeCoord i v = ⌊t i/p.L⌋ := by cases i <;> rfl
    have a := (le_div_iff₀ p.pos).mp (Int.floor_le (t i/p.L))
    have b := (div_lt_iff₀ p.pos).mp (Int.lt_floor_add_one (t i/p.L))
    unfold u
    rw [map_sub,coords_shift,e]
    change t i-p.L*↑⌊t i/p.L⌋ ∈ Ico (0:ℝ) p.L
    constructor <;> linarith
  choose r hr b using fun i => inside_coords hd hl (hu i)
  let c := fromCoords p (r true) (r false)
  have e (i) : projection p.angle i c = r i := by cases i <;> rw [coords_right] <;> rfl
  have near : ‖c-u‖ ≤ 2*(3*d) := by
    apply coords_small (p := p) (by positivity)
    intro i
    rw [map_sub,e]
    exact b i
  refine ⟨c,v,fun y hy => ?_⟩
  have g : ‖y-c‖ < d := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  constructor
  · apply coords_mem
    intro i
    have w := projection_le p.angle i (y-c)
    rw [map_sub,e] at w
    constructor <;> linarith [abs_le.mp w,(hr i).1,(hr i).2]
  rw [← sub_sub_eq_add_sub]
  change ‖y-u‖ ≤ _
  linarith [norm_sub_le_norm_sub_add_norm_sub y c u]

end Orient.Swap
