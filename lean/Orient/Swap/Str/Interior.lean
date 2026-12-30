import Orient.Swap.Annulus
import Orient.Rigid.Plane

/-! Coverage by the polygon. Each side stays in an open half-plane.
At a corner one changes the reference direction by a quarter turn. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical RealInnerProductSpace
namespace Orient.Swap.Str

private def axisVec (s : Fin 4) : Plane :=
  ![!₂[0,-1],!₂[1,0],!₂[0,1],!₂[-1,0]] s

private def corner (n : ℕ) (s : Fin 4) : Lattice :=
  ![(-(n:ℤ),-(n:ℤ)),((n:ℤ),-(n:ℤ)),((n:ℤ),(n:ℤ)),(-(n:ℤ),(n:ℤ))] s

private lemma phase_re (u v : Plane) : (phase u v).re = ⟪u,v⟫ := by
  rw [inner_coord]
  rfl

private lemma phase_rot (a : ℝ) (u v : Plane) :
    phase (rotP a u) (rotP a v) = phase u v := by
  apply Complex.ext
  · rw [phase_re,phase_re,LinearIsometryEquiv.inner_map_map]
  exact Rigid.rot_cross a u v

private lemma corner_change (s : Fin 4) {z : Plane}
    (a : 0 < ⟪axisVec s,z⟫) (b : 0 < ⟪axisVec (s+1),z⟫) :
    (phase (axisVec s) z).arg - (phase (axisVec (s+1)) z).arg = Real.pi/2 := by
  have h (v : Plane) (h : 0 < ⟪v,z⟫) : (phase z v).arg = -(phase v z).arg := by
    have g := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl ((phase_re v z).symm ▸ h) : 0 < (phase v z).re ∨ phase v z = 0))
    have e : phase z v = (starRingEnd ℂ) (phase v z) := by
      apply Complex.ext <;> simp [phase,Local.cross] <;> ring
    rw [e,Complex.arg_conj,ite_eq_right (by linarith [Real.pi_pos])]
  have t : phase (axisVec s) (axisVec (s+1)) = Complex.I := by
    fin_cases s <;> apply Complex.ext <;> norm_num [axisVec,phase,Local.cross]
  have p := phase_diff (w := z) (norm_pos_iff.mpr (by rintro rfl; simp at a))
    (show 0 < (phase z (axisVec s)).re by rw [phase_re,real_inner_comm]; exact a)
    (show 0 < (phase z (axisVec (s+1))).re by rw [phase_re,real_inner_comm]; exact b)
  rw [h _ a,h _ b,t,Complex.arg_I] at p
  linarith

variable {n : ℕ} {x : Plane} {Y Z : Patch} {θ l : ℝ}

private def Along (n : ℕ) (s : Fin 4) (v : Lattice) : Prop :=
  rad v ≤ n ∧ ![v.2 = -(n:ℤ),v.1 = n,v.2 = n,v.1 = -(n:ℤ)] s

private lemma edge_side (hn : 0 < n) (s : Fin 4) {i : ℤ} (hi : i ∈ axis n) :
    Along n s (side n s i) ∧ Along n s (Concrete.next (side n s i)) := by
  rw [side_next hn s hi]
  rw [axis,Finset.mem_Ico] at hi
  fin_cases s <;> simp [Along,side,rad] <;> omega

private lemma side_sum (hn : 0 < n) (s : Fin 4)
    (pos : ∀ v, Along n s v → 0 < ⟪axisVec s,Z v⟫) :
    ∑ i ∈ axis n, (phase (Z (side n s i)) (Z (Concrete.next (side n s i)))).arg =
      (phase (axisVec s) (Z (corner n (s+1)))).arg -
      (phase (axisVec s) (Z (corner n s))).arg := by
  let f (v) := (phase (axisVec s) (Z v)).arg
  have p (v) (hv : Along n s v) : 0 < (phase (axisVec s) (Z v)).re := by
    rw [phase_re]; exact pos v hv
  have nz : 0 < ‖axisVec s‖ := by
    apply norm_pos_iff.mpr
    intro h
    have := pos (corner n s) (by fin_cases s <;> simp [Along,corner,rad])
    simp [h] at this
  refine (Finset.sum_congr (g := fun i => f (Concrete.next (side n s i)) - f (side n s i))
    rfl fun i hi => phase_diff nz (p _ (edge_side hn s hi).1) (p _ (edge_side hn s hi).2)).trans ?_
  have e := Finset.sum_congr (s₁ := axis n) rfl fun i hi =>
    congrArg (fun v => f v - f (side n s i)) (side_next hn s hi)
  refine e.trans ?_
  change _ = f (corner n (s+1))-f (corner n s)
  fin_cases s <;> simp [side,corner]
  · simpa [axis,Finset.sum_sub_distrib] using
      congrArg Neg.neg (Finset.sum_Ico_int_sub n (fun i => f (i,-n)))
  · simpa [axis,Finset.sum_sub_distrib] using
      congrArg Neg.neg (Finset.sum_Ico_int_sub n (fun i => f (n,i)))
  · simpa [axis,Finset.sum_sub_distrib] using Finset.sum_Ico_int_sub n (fun i => f (i,n))
  simpa [axis,Finset.sum_sub_distrib] using Finset.sum_Ico_int_sub n (fun i => f (-n,i))

private lemma wind (hn : 0 < n)
    (pos : ∀ s v, Along n s v → 0 < ⟪axisVec s,Z v⟫) :
    (∑ v ∈ Concrete.boundary n, (phase (Z v) (Z (Concrete.next v))).arg) = 2*Real.pi := by
  let f := fun s => (phase (axisVec s) (Z (corner n s))).arg
  rw [sum_sides hn]
  refine (Finset.sum_congr (g := fun s => (Real.pi/2 + f (s+1))-f s) rfl ?_).trans ?_
  · intro s _
    rw [side_sum hn s (pos s)]
    have c := corner_change s (z := Z (corner n (s+1)))
      (pos s _ (by fin_cases s <;> simp [corner,Along,rad]))
      (pos (s+1) _ (by fin_cases s <;> simp [corner,Along,rad]))
    unfold f
    linarith
  have e : ∑ s : Fin 4, f (s+1) = ∑ s, f s := Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) f
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right]
  simp [Finset.sum_const]
  ring

private lemma coverage (hn : 0 < n) (e : ∀ v, Y v-x = rotP θ (Z v))
    (pos : ∀ s v, Along n s v → 0 < ⟪axisVec s,Z v⟫) : inside n Y x := by
  constructor
  · intro v hv
    obtain ⟨s,i,hi,rfl⟩ : ∃ s i, i ∈ axis n ∧ side n s i = v := by
      obtain ⟨i,j⟩ := v
      rw [boundary_iff,rad] at hv
      by_cases a : j = -(n:ℤ) ∧ i < n
      · exact ⟨0,i,by simp [axis]; omega,by simp [side]; omega⟩
      by_cases b : i = n ∧ j < n
      · exact ⟨1,j,by simp [axis]; omega,by simp [side]; omega⟩
      by_cases c : j = n ∧ -(n:ℤ) < i
      · exact ⟨2,i-1,by simp [axis]; omega,by simp [side]; omega⟩
      exact ⟨3,j-1,by simp [axis]; omega,by simp [side]; omega⟩
    have t v (h : Along n s v) : 0 < ⟪rotP θ (axisVec s),Y v-x⟫ := by
      rw [e,LinearIsometryEquiv.inner_map_map]
      exact pos s v h
    rintro ⟨a,b,ha,hb,hab,eq⟩
    have u := t _ (edge_side hn s hi).1
    have w := t _ (edge_side hn s hi).2
    rw [inner_sub_right] at u w
    have d := congrArg (fun z => ⟪rotP θ (axisVec s),z⟫) eq
    simp only [inner_add_right,real_inner_smul_right] at d
    rcases ha.eq_or_lt with g|g
    · rw [← g,zero_add] at hab
      rw [← g,hab] at d
      linarith
    nlinarith only [d,mul_pos g u,mul_nonneg hb w.le,
      congrArg (· * ⟪rotP θ (axisVec s),x⟫) hab]
  change Real.pi < ∑ v ∈ Concrete.boundary n, (phase (Y v-x) (Y (Concrete.next v)-x)).arg
  simp_rw [e,phase_rot]
  rw [wind hn pos]
  linarith [Real.pi_pos]

theorem central_inside (hn : 0 < n) (hl : 0 < l)
    (h : ∀ v ∈ Concrete.boundary n, ‖Y v-x-rotP θ (triPoint l v)‖ ≤ l*n/4) :
    inside n Y x := by
  let Z := fun v => (rotP θ).symm (Y v-x)
  refine coverage (Z := Z) (θ := θ) hn (fun v => by simp [Z]) ?_
  intro s v hv
  have he : v ∈ Concrete.boundary n := by
    rw [boundary_iff]
    fin_cases s <;> simp [Along,rad] at hv ⊢ <;> omega
  have b : ‖Z v-triPoint l v‖ ≤ l*n/4 := by
    rw [← (rotP θ).norm_map,map_sub,show rotP θ (Z v) = Y v-x by simp [Z]]
    exact h v he
  have c (i : Fin 2) : |Z v i-triPoint l v i| ≤ l*n/4 :=
    (PiLp.norm_apply_le (Z v-triPoint l v) i).trans b
  have m : 0 < l*(n:ℝ) := by positivity
  have k : l*n ≤ Real.sqrt 3*l*n := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left m.le (by norm_num)
  have u : |(v.2:ℝ)| ≤ n := by
    have : v.2.natAbs ≤ n := (le_max_right _ _).trans hv.1
    exact_mod_cast (show |v.2| ≤ (n:ℤ) by rw [abs_le]; omega)
  obtain ⟨u₁,u₂⟩ := abs_le.mp u
  have d := mul_le_mul_of_nonneg_left u₁ hl.le
  have d' := mul_le_mul_of_nonneg_left u₂ hl.le
  have c₀ := abs_le.mp (c 0)
  have c₁ := abs_le.mp (c 1)
  fin_cases s <;> simp [Along] at hv <;>
    simp [inner_coord,axisVec,triPoint,hv.2] at c₀ c₁ ⊢ <;> linarith

def squareSite (l : ℝ) (v : Lattice) : Plane := !₂[l*v.1,l*v.2]

theorem square_inside (hn : 0 < n) (hl : 0 < l) (θ : ℝ) {u : Lattice} (hu : rad u < n) :
    inside n (fun v => rotP θ (squareSite l v)) (rotP θ (squareSite l u)) := by
  apply coverage (Z := fun v => squareSite l v-squareSite l u) (θ := θ) hn
    (fun _ => (map_sub ..).symm)
  intro s v hv
  have h (i : ℤ) (hi : i.natAbs < n) :
      l*-(n:ℝ) < l*i ∧ l*i < l*n := by
    exact ⟨mul_lt_mul_of_pos_left (by exact_mod_cast (show -(n:ℤ) < i by omega)) hl,
      mul_lt_mul_of_pos_left (by exact_mod_cast (show i < (n:ℤ) by omega)) hl⟩
  have a := h u.1 ((le_max_left _ _).trans_lt hu)
  have b := h u.2 ((le_max_right _ _).trans_lt hu)
  fin_cases s <;> simp [Along] at hv <;>
    simp [axisVec,inner_coord,squareSite,hv.2] <;> linarith

end Orient.Swap.Str
