import Orient.Swap.Str.Transfer
import Orient.Swap.Loc.Separation

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {R n s : ℕ} {both : Bool} {v u : Lattice}

private lemma strip_rad_shift (v : Lattice) (hu : hex u ≤ 4*s) :
    rad (v+u) ≤ rad v+4*s ∧ rad v ≤ rad (v+u)+4*s := by
  have d : rad u ≤ 4*s := (le_max_left _ _).trans hu
  simp only [rad,Prod.fst_add,Prod.snd_add] at d ⊢
  omega

private lemma ramp_shift (R k : ℕ) (both : Bool) {i j : ℕ}
    (hi : i ≤ j+4*s) (hj : j ≤ i+4*s) :
    ramp R k both i ≤ ramp R k both j+4*(s:ℝ) := by
  have d : (i:ℝ) ≤ j+4*(s:ℝ) := by exact_mod_cast hi
  have e : (j:ℝ) ≤ i+4*(s:ℝ) := by exact_mod_cast hj
  have clip {x y w : ℝ} (h : x ≤ y+4*s) :
      max 0 (min w x) ≤ max 0 (min w y)+4*s := by
    refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
    refine le_trans ?_ (add_le_add (le_max_right (0:ℝ) (min w y)) le_rfl)
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      ((min_le_right _ _).trans h)
  unfold ramp
  apply clip
  cases both
  · simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [e]
  simp only [↓reduceIte,← min_add_add_right]
  exact min_le_min (by linarith only [e]) (by linarith only [d])

lemma coord_shift (hw : 0 < width R (n+1)) (hu : hex u ≤ 4*s) :
    |coord R (n+1) both (v+u)-coord R (n+1) both v| ≤ 4*(s:ℝ)/width R (n+1) := by
  obtain ⟨a,b⟩ := strip_rad_shift v hu
  unfold coord
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (width R (n+1):ℝ))]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
  constructor <;> linarith only [ramp_shift R (n+1) both a b,ramp_shift R (n+1) both b a]

private lemma coord_off (hw : 0 < width R (n+1)) (out : v ∉ strips R (n+1) both) :
    coord R (n+1) both v = 0 ∨ coord R (n+1) both v = 1 := by
  let i := strip R (n+1) false
  let o := strip R (n+1) true
  by_cases edge : o.2 ≤ rad v ∨ (both = true ∧ rad v < i.1)
  · left
    rw [coord,ramp,max_eq_left,zero_div]
    refine min_le_of_right_le ?_
    rcases edge with hi|⟨yes,lo⟩
    · have t : ((strip R (n+1) true).2:ℝ) ≤ rad v := by exact_mod_cast hi
      split
      · exact min_le_of_left_le (by linarith only [t])
      linarith only [t]
    have t : (rad v:ℝ)+1 ≤ (strip R (n+1) false).1 := by exact_mod_cast lo
    rw [ite_eq_left yes]
    exact min_le_of_right_le (by linarith only [t])
  right
  have miss : ¬((both = true ∧ i.1 ≤ rad v ∧ rad v < i.2) ∨ (o.1 ≤ rad v ∧ rad v < o.2)) := by
    cases both <;> simpa [strips,bandAt,mem_ann,i,o] using out
  have bound : rad v < o.1 := by omega
  have top : (rad v:ℝ)+1 ≤ (strip R (n+1) true).1 := by exact_mod_cast bound
  have len (b) : ((strip R (n+1) b).2:ℝ) =
      (strip R (n+1) b).1+(width R (n+1):ℝ) := Nat.cast_add _ _
  rw [coord,div_eq_iff (by positivity),one_mul,ramp,min_eq_left,max_eq_right (by positivity)]
  split
  next yes =>
    have low : i.2 ≤ rad v := by
      have start : i.1 ≤ rad v := le_of_not_gt fun lt => edge (.inr ⟨yes,lt⟩)
      exact le_of_not_gt fun lt => miss (.inl ⟨yes,start,lt⟩)
    have bot : ((strip R (n+1) false).2:ℝ) ≤ rad v := by exact_mod_cast low
    exact le_min (by linarith only [top,len true]) (by linarith only [bot,len false])
  linarith only [top,len true]

lemma coord_inside (hw : 0 < width R (n+1)) (m : coord R (n+1) both v ∈ Ioo (0:ℝ) 1) :
    v ∈ strips R (n+1) both := by
  by_contra out
  exact (coord_off hw out).elim m.1.ne' m.2.ne

theorem change_location (hw : 0 < width R (n+1)) (small : 8*s ≤ width R (n+1))
    (hu : hex u ≤ 4*s) (diff : coord R (n+1) both (v+u) ≠ coord R (n+1) both v) :
    2*R ≤ rad v ∧ 4*rad v ≤ 19*R ∧
      ∀ y, hex y ≤ 4*s → v+y ∈ region R (n+1) := by
  have hit : v ∈ strips R (n+1) both ∨ v+u ∈ strips R (n+1) both := by
    by_contra! miss
    have gap : |coord R (n+1) both (v+u)-coord R (n+1) both v| ≤ 1/2 := by
      refine (coord_shift hw hu).trans ((div_le_iff₀ (by positivity)).mpr ?_)
      linarith only [show 8*(s:ℝ) ≤ width R (n+1) by exact_mod_cast small]
    rcases coord_off hw miss.1 with a|a <;> rcases coord_off hw miss.2 with b|b
    · exact diff (b.trans a.symm)
    · norm_num [a,b] at gap
    · norm_num [a,b] at gap
    exact diff (b.trans a.symm)
  let i := strip R (n+1) false
  let o := strip R (n+1) true
  have il : i.2 = i.1+width R (n+1) := rfl
  have ol : o.2 = o.1+width R (n+1) := rfl
  obtain ⟨_,inner,outer,_,order⟩ := bounds R n
  have span {x : Lattice} (m : x ∈ strips R (n+1) both) : i.1 ≤ rad x ∧ rad x < o.2 := by
    cases both <;> simp [strips,bandAt,mem_ann] at m <;> simp only [i,o] at il ol ⊢ <;> omega
  have range : i.1 ≤ rad v+4*s ∧ rad v < o.2+4*s := by
    have step := strip_rad_shift v hu
    rcases hit with m|m <;> have := span m <;> omega
  have d := depth_small R (n+1)
  rw [depth_succ] at d
  simp only [i,o] at il ol range
  refine ⟨by omega,by omega,fun y hy => ?_⟩
  have step := strip_rad_shift v hy
  rw [region,Finset.mem_filter,annulus_mem,depth_succ]
  omega

end Orient.Swap.Str
