import Orient.Swap.Str.Levels
import Orient.Swap.Str.Profile

/-! Orient the half-integer layer coordinate towards the region that
changes hands. The two-strip swap uses the minimum of the two ramps. -/
noncomputable section
open Set Filter LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def ramp (R k : ℕ) (both : Bool) (r : ℕ) :=
  let w := (width R k : ℝ)
  let x := (r:ℝ)+1/2
  let o := (strip R k true).2 - x
  let i := x - (strip R k false).1
  max 0 (min w (if both then min o i else o))

def coord (R k : ℕ) (both : Bool) (v : Lattice) :=
  ramp R k both (rad v) / width R k

variable {R k n : ℕ} {both : Bool} {v u : Lattice}

lemma ramp_near (R k : ℕ) (both : Bool) (i j : ℕ) (hi : i ≤ j+1) (hj : j ≤ i+1) :
    ramp R k both i ≤ ramp R k both j+1 := by
  have d : (i:ℝ) ≤ j+1 := by exact_mod_cast hi
  have e : (j:ℝ) ≤ i+1 := by exact_mod_cast hj
  have b {x y w : ℝ} (h : x ≤ y+1) :
      max 0 (min w x) ≤ max 0 (min w y)+1 := by
    rw [max_le_iff]
    constructor
    · linarith [le_max_left (0:ℝ) (min w y)]
    apply le_trans _ (add_le_add_left (le_max_right (0:ℝ) (min w y)) 1)
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans h)
  unfold ramp
  apply b
  cases both
  · simp; linarith
  simp only [↓reduceIte,← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

lemma coord_unit (hw : 0 < width R k) (v : Lattice) : coord R k both v ∈ Icc (0:ℝ) 1 := by
  unfold coord ramp
  exact ⟨div_nonneg (le_max_left _ _) (by positivity),
    (div_le_one (by positivity)).mpr (max_le (by positivity) (min_le_left _ _))⟩

lemma coord_adjacent (hw : 0 < width R k) {e : Lattice × Fin 6} :
    |coord R k both (tip e) - coord R k both e.1| ≤ 1/(width R k:ℝ) := by
  have a := spoke_rad e.1 e.2
  unfold coord
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (width R k:ℝ))]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
  have b := ramp_near R k both _ _ a.1 a.2
  have c := ramp_near R k both _ _ a.2 a.1
  unfold tip
  constructor <;> linarith

private lemma mid_less {b i : ℕ} (h : i < b) : (i:ℝ)+1/2 < b := by
  have : (i:ℝ)+1 ≤ b := by exact_mod_cast h
  linarith

private lemma mid_gt {a i : ℕ} (h : a ≤ i) : (a:ℝ) < i+1/2 := by
  linarith [Nat.cast_le (α := ℝ) |>.mpr h]

lemma ramp_on (m : v ∈ strips R (n+1) both) :
    coord R (n+1) both v ∈ Ioo (0:ℝ) 1 := by
  let i := strip R (n+1) false
  let o := strip R (n+1) true
  let w := width R (n+1)
  have e : (i.2:ℝ) = i.1+(w:ℝ) := Nat.cast_add _ _
  have f : (o.2:ℝ) = o.1+(w:ℝ) := Nat.cast_add _ _
  have k : i.2 ≤ o.1 := (bounds R n).2.2.2.2
  have ms : (both = true ∧ i.1 ≤ rad v ∧ rad v < i.2) ∨ (o.1 ≤ rad v ∧ rad v < o.2) := by
    cases both <;> simpa [strips,bandAt,mem_ann,i,o] using m
  have p : 0 < (w:ℝ) := Nat.cast_pos.mpr (by
    have : i.2 = i.1+w := rfl
    have : o.2 = o.1+w := rfl
    omega)
  have l := mid_gt (show i.1 ≤ rad v by
    have : i.2 = i.1+w := rfl
    omega)
  have t := mid_less (show rad v < o.2 by
    have : o.2 = o.1+w := rfl
    omega)
  let x : ℝ := (rad v:ℝ)+1/2
  let q := if both then min (o.2-x) (x-i.1) else o.2-x
  have pos : 0 < q := by
    unfold q x
    split
    · exact lt_min (sub_pos.mpr t) (sub_pos.mpr l)
    exact sub_pos.mpr t
  have small : q < w := by
    rcases ms with ⟨yes,_,u⟩|⟨u,_⟩
    · rw [show q = min (o.2-x) (x-i.1) by simp [q,yes]]
      exact (min_le_right _ _).trans_lt (by unfold x; linarith [mid_less u])
    have g : (o.2:ℝ)-x < w := by unfold x; linarith [mid_gt u]
    unfold q
    split
    · exact (min_le_left _ _).trans_lt g
    exact g
  change max 0 (min (w:ℝ) q) / (w:ℝ) ∈ Ioo (0:ℝ) 1
  rw [min_eq_right small.le,max_eq_right pos.le]
  exact ⟨div_pos pos p,(div_lt_one p).mpr small⟩

structure RegularProfile (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    |chi s-chi t| ≤ C*|s-t| ∧ |sigma s-sigma t| ≤ C*|s-t| ∧
    |theta s-theta t| ≤ C*|s-t|

variable {a : Params} {C : ℝ}

lemma slow_bound (p : RegularProfile C) (knob : 16*C ≤ a.Nstar) (hw : 0 < width R k)
    (f : ℝ → ℝ) (m : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |f s-f t| ≤ C*|s-t|)
    (e : Lattice × Fin 6) :
    16*mesh a R k*|f (coord R k both (tip e))-f (coord R k both e.1)| ≤ 1 := by
  have c := zero_lt_one.trans_le p.one
  have t := (m _ (coord_unit (both := both) hw (tip e)) _ (coord_unit (both := both) hw e.1)).trans
    (mul_le_mul_of_nonneg_left (coord_adjacent (both := both) (e := e) hw) c.le)
  have l : mesh a R k * a.Nstar ≤ width R k :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < (1+k)^2))).trans
      (Nat.div_mul_le_self ..)
  have k' : (mesh a R k:ℝ)*a.Nstar ≤ width R k := by exact_mod_cast l
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 16*(mesh a R k:ℝ))).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_left knob (Nat.cast_nonneg (α := ℝ) (mesh a R k))]

def profile (p : RegularProfile C) (knob : 16*C ≤ a.Nstar)
    (hm : 0 < mesh a R (n+1)) (both : Bool) :
    Profile (strips R (n+1) both) (mesh a R (n+1)) where
  σ := sigma ∘ coord R (n+1) both
  χ := chi ∘ coord R (n+1) both
  unit _ _ := sigma_unit _
  pos _ m := chi_pos (ramp_on m)
  slow e he := by
    have hw := hm.trans_le (mesh_le ..)
    have h : 1 ≤ (mesh a R (n+1):ℝ) := by exact_mod_cast hm
    obtain ⟨i,j⟩ := Finset.mem_filter.mp he
    exact slow_circle h (sigma_unit _) (sigma_unit _) (chi_pos (ramp_on j))
      (chi_pos (ramp_on (Finset.mem_product.mp i).1))
      (slow_bound p knob hw sigma (fun _ hs _ ht => (p.bound _ hs _ ht).2.1) e)
      (slow_bound p knob hw chi (fun _ hs _ ht => (p.bound _ hs _ ht).1) e)
  lip e _ := by
    have b := slow_bound (both := both) p knob (hm.trans_le (mesh_le ..)) chi
      (fun _ hs _ ht => (p.bound _ hs _ ht).1) e
    simp only [Function.comp_apply]
    linarith

end Orient.Swap.Str
