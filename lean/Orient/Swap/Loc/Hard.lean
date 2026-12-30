import Orient.Swap.Loc.Roots

/-! The refill stars exclude all lifts in the transition range of h₀. -/
noncomputable section
open LJ Set Filter Topology Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}
  {F : Patch} {x y : Plane × Bits}

lemma spacing_gap (w : Window) : ∀ᶠ a in table w, ∀ t ∈ Icc a.tlo a.thi,
    4*a.η ≤ LJ.Exp.ell a.w.m a.w.n t := by
  obtain ⟨K,h⟩ := interval w
  let L := max 1 K
  have lp : 0 < L := lt_max_of_lt_left one_pos
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [(ge_mem_nhds (by positivity : (0:ℝ) < 1/(4*L))).filter_mono
    nhdsWithin_le_nhds] with η hη
  have le := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (show η ≤ 1/(4*L) from hη)
  intro _ _ _ _ _ _
  refine .of_forall fun x => .of_forall fun β t _ u hu => ?_
  change 4*η ≤ LJ.Exp.ell w.m w.n u
  apply le_of_mul_le_mul_left _ lp
  linarith [(h L (le_max_right _ _)).pos u hu]

lemma star_gap {l : ℝ} {x : Plane} {y : Fin 6 → Plane} {S : Set Plane}
    (hl : 0 < l) (ht : a.τ ∈ Ioc (0:ℝ) 1)
    (g : Concrete.star S l (a.τ/10) (a.τ/8) 1.3 x y ≠ 0)
    {u : Plane} (h : u ∈ S) (ne : u ≠ x) : l/2 ≤ ‖u-x‖ := by
  by_contra! e
  obtain ⟨i,rfl⟩ := star_exhaust hl g h ne (by linarith)
  have on := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul g) i (Finset.mem_univ _)
  have t := fall_lt (by linarith [ht.1]) (left_ne_zero_of_mul (left_ne_zero_of_mul on))
  have r := (lt_div_iff₀ (by positivity : 0 < l^2)).mp
    (by linarith [(abs_lt.mp t).1,ht.2] : 1/2 < ‖y i-x‖^2/l^2)
  nlinarith [norm_nonneg (y i-x)]

lemma refill_gap (v : a.Valid) (s : TestScale a) {l : ℕ → ℝ} (hl : 4*a.η ≤ l j)
    (g : F ∈ completions a j p ν A false) (t : refillTerm a l j p ν A F ≠ 0)
    (hx : x ∈ A) (hy : y ∈ ν.2.1 ∪ A) (ne : x ≠ y) :
    2*a.η ≤ sepDist p x.1 y.1 := by
  obtain ⟨w,hw,_,e⟩ := interior_root v.2.2.1 g hx
  obtain ⟨d,hd⟩ : ∃ d, F w = x.1-p.shift d := ⟨_,e⟩
  have h := (refill_stars g t).2 _ hw
  have mem : y.1 ∈ support p (ν.2.1 ∪ A) := mem_iUnion₂.mpr
    ⟨y.1,⟨⟨y,hy,rfl⟩,completion_dom g _ hy⟩,0,by simp [shift_zero]⟩
  refine le_ciInf fun i => ?_
  have eq : y.1+p.shift (-d-i)-F w = -(x.1-y.1+p.shift i) := by
    rw [hd,shift_sub,shift_neg]; abel
  have n : y.1+p.shift (-d-i) ≠ F w := by
    intro bad
    have b := (g.1 x (Finset.mem_union_right _ hx) y hy ne).trans_le (sep_le p _ _ i)
    rw [bad,sub_self,eq_comm,neg_eq_zero] at eq
    rw [eq,norm_zero] at b
    exact v.2.2.1.not_ge b.le
  have b := star_gap (by linarith [v.2.2.1]) s.τ h (support_shift mem _) n
  rw [eq,norm_neg] at b
  linarith

lemma refill_hard (v : a.Valid) (s : TestScale a) (hl : 4*a.η ≤ (run a U).spacing j)
    (g : F ∈ completions a j p ν A false) (t : refillTerm a (run a U).spacing j p ν A F ≠ 0) :
    (run a U).crossFactor p ν.2.1 A = 1 := by
  have one (x) (hx : x ∈ A) (y) (hy : y ∈ ν.2.1 ∪ A) (ne : x ≠ y) :
      step01 ((sepDist p x.1 y.1-a.η)/a.η) = 1 :=
    step_one ((one_le_div v.2.2.1).mpr (by linarith [refill_gap v s hl g t hx hy ne]))
  have h : hardFactor a.η p A = 1 := by
    unfold hardFactor
    rw [Finset.prod_eq_one (fun x hx => Finset.prod_eq_one fun y hy =>
      one x hx y (Finset.mem_union_right _ (Finset.mem_of_mem_erase hy))
        (Finset.ne_of_mem_erase hy).symm),Real.sqrt_one]
  change hardFactor a.η p A * (∏ x ∈ A, ∏ y ∈ ν.2.1,
    step01 ((sepDist p x.1 y.1-a.η)/a.η)) = 1
  rw [h,one_mul]
  exact Finset.prod_eq_one fun x hx => Finset.prod_eq_one fun y hy =>
    one x hx y (Finset.mem_union_left _ hy) (fun e => Finset.disjoint_left.mp g.2.1 hy (e ▸ hx))

end Orient.Swap
