import Orient.Swap.Loc.Separation

/-! The prescribed boundary cannot supply an extra neighbour of a middle
site. The exclusion follows by moving the winding-number query from the
site to the candidate point, without moving the polygon. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
  {F : Patch} {A : Cloud} {e : Seam} {v w : Lattice} {l : ℝ} {x : Plane}

lemma old_of_Zo (pos : 0 < (run a U).Zo j p ν) : ∃ A, 0 < (run a U).old j p ν A := by
  by_contra! off
  let r := run a U
  have zero (A) : r.old j p ν A = 0 :=
    le_antisymm (off A) (old_nonneg a r.spacing j p ν A)
  change 0 < r.Zo j p ν at pos
  simp [Run.Zo,Run.integralAt,integrate,zero] at pos

def boundaryMap (p : Period) (ν : Channel) := liftAt p ν.1 ∘ ν.2.2

lemma boundary_view (s : BandSize a j ((run a U).spacing j)) (n : Numeric a)
    (ts : TestScale a) (pos : 0 < (run a U).Zo j p ν) :
    let l := (run a U).spacing j
    ‖ν.1-centre (a.R j) p ν‖ ≤ 2*a.R j ∧
    ∀ w ∈ Concrete.boundary (5*a.R j),
      ‖boundaryMap p ν w-motion (a.R j) l p ν w‖ ≤ 2*smallDisp (a.R j) l := by
  intro l
  obtain ⟨A,hA⟩ := old_of_Zo pos
  obtain ⟨F,g,h⟩ := old_view (a := a) (j := j) (p := p) (ν := ν) (B := A)
    (l := (run a U).spacing) hA
  have hr : 1 ≤ (a.R j:ℝ) := by exact_mod_cast (by have := s.big; omega : 1 ≤ a.R j)
  have hl : l ∈ Ioc (0:ℝ) (K₀ a) := ⟨s.pos,by have u : 30*(1+l) ≤ K₀ a := s.upper; linarith [s.pos]⟩
  refine ⟨(term_range ts hr hl h).1,fun w hw => ?_⟩
  have eq := boundary_iff.mp hw
  have mem : w ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  have reg := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have ne := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul reg))) w (in_extended mem)
  have cp := ts.small.1
  have rp := zero_lt_one.trans_le hr
  have b : a.C₁*a.lam ≤ a.C := ts.small.2.trans n.big
  change ‖liftAt p ν.1 (ν.2.2 w)-_‖ ≤ _
  rw [← g.2.2.2.2.2.1 w ⟨eq.ge,by omega⟩]
  exact (cap_support (by positivity) ne).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right b (by unfold root8; positivity : 0 ≤ root8 (a.R j))).trans
      s.small) (by norm_num))

lemma deep_clear (s : BandSize a j l) (hv : 8*rad v ≤ 39*a.R j)
    (near : ‖x-motion (a.R j) l p ν v‖ ≤ smallDisp (a.R j) l)
    (band : ∀ w ∈ Concrete.boundary (5*a.R j),
      ‖F w-motion (a.R j) l p ν w‖ ≤ 2*smallDisp (a.R j) l)
    (w) (hw : w ∈ Concrete.boundary (5*a.R j)) :
    ‖F (Concrete.next w)-F w‖ + 1.4*l < ‖F w-x‖ := by
  let T := motion (a.R j) l p ν
  have hr := s.big
  have lp := s.pos
  obtain ⟨i,ei⟩ := next_spoke w
  have e : ‖T (Concrete.next w)-T w‖ = l := by
    rw [ei,motion_dist,add_sub_cancel_left]
    simpa only [basis,LinearIsometryEquiv.norm_map] using basis_norm lp 0 i
  have b : (a.R j:ℝ) ≤ 8*hex (w-v) := by
    have a₁ := boundary_iff.mp hw
    have u : a.R j ≤ 8*hex (w-v) := by simp [hex,rad] at a₁ hv ⊢; omega
    exact_mod_cast u
  have l₁ := hex_lower lp (w-v)
  rw [← motion_dist (a.R j) l p ν] at l₁
  have e₁ := band w hw
  have e₂ := band _ (next_step (by omega) hw).1
  have le := s.unit
  unfold smallDisp at le e₁ e₂ near
  unfold T at *
  have a₁ := abs_norm_sub_norm_le (F (Concrete.next w)-F w)
    (motion (a.R j) l p ν (Concrete.next w)-motion (a.R j) l p ν w)
  have a₂ := abs_norm_sub_norm_le (motion (a.R j) l p ν w-motion (a.R j) l p ν v) (F w-x)
  rw [sub_sub_sub_comm] at a₁
  rw [sub_sub_sub_comm,norm_sub_rev (motion _ _ _ _ w - F w)] at a₂
  have t := (abs_le.mp a₁).2.trans (norm_sub_le ..)
  have u := (abs_le.mp a₂).2.trans (norm_sub_le ..)
  rw [norm_sub_rev (motion _ _ _ _ v) x,norm_sub_rev (motion _ _ _ _ w) (F w)] at u
  linarith [mul_le_mul_of_nonneg_left b lp.le]

lemma exterior_far (s : BandSize a j ((run a U).spacing j)) (n : Numeric a)
    (ts : TestScale a) (sc : LocalScale a) (c : a.Cold) (hp : a.radius j ≤ p.L)
    (pos : 0 < (run a U).Zo j p ν)
    (he : e ∈ (run a U).seams j p ν) (hv : deep (a.R j) v)
    (hin : p.wrap (seamField (run a U) j p ν e v) ∈ polygon a j p ν)
    (out : x ∉ polygon a j p ν) (dom : x ∈ p.domain) (d : Lattice) :
    1.4*(run a U).spacing j ≤ ‖x+p.shift d-seamField (run a U) j p ν e v‖ := by
  let r := run a U
  let l := r.spacing j
  let Y := seamField r j p ν e
  have hr := s.big
  have h : 0 < a.R j := by omega
  obtain ⟨centre_near,band⟩ := boundary_view s n ts pos
  by_contra! bad
  change ‖x+p.shift d-Y v‖ < 1.4*l at bad
  have bound : ‖Y v-ν.1‖+1.4*l ≤ p.L/8 := by
    have long := (period_bounds n sc hp).2.2.2.1
    have len : 30*(1+l) ≤ K₀ a := s.upper
    have u : l ≤ smallDisp (a.R j) l := s.unit
    unfold smallDisp at u
    have e : ‖Y v-centre (a.R j) p ν‖ ≤ 9*(l*a.R j) := middle_range s c he hv
    rw [norm_sub_rev] at centre_near
    linarith [norm_sub_le_norm_sub_add_norm_sub (Y v) (centre (a.R j) p ν) ν.1,
      mul_le_mul_of_nonneg_right len (Nat.cast_nonneg (α := ℝ) (a.R j)),s.pos]
  have up : liftAt p ν.1 x = x+p.shift d := centered d (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (x+p.shift d) (Y v) ν.1])
  obtain ⟨u,eu⟩ := wrap_lift p (Y v)
  have eq : liftAt p ν.1 (p.wrap (Y v)) = Y v :=
    (centered u (by rw [← eu]; linarith [show 0 < l from s.pos])).trans eu.symm
  have inside' : inside (5*a.R j) (boundaryMap p ν) (Y v) := eq ▸ hin.2
  apply out
  refine ⟨dom,?_⟩
  rw [up]
  refine inside_move (by omega) inside' fun w hw => ?_
  rw [norm_sub_rev (Y v)]
  exact lt_trans (add_lt_add_right bad _) (deep_clear s hv.2
    (seam_near s c he (deep_mem hv h)) band w hw)

end Orient.Swap
