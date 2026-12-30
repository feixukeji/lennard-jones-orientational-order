import Order.JetArg

/-! Treat a specified star in the original lifted coordinates. Along
the perturbation arbitrary particles may be held fixed. -/
noncomputable section
open LJ LJ.Local Filter Set Real Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {X C Y : Cloud} {p : Period} {l lo hi gap R : ℝ} {x z : Plane} {y : Fin 6 → Plane}

private lemma inv_square {d : ℕ} (hr : 1 ≤ R) (hl : (R^d)⁻¹ ≤ l) : |(l^2)⁻¹| ≤ R^(d+d) := by
  rw [← inv_pow,abs_pow,pow_add,← pow_two]
  exact pow_le_pow_left₀ (abs_nonneg _) (Radial.inv_bound hr hl) _

private lemma scaled_square {d : ℕ} (hr : 512 ≤ R) (hl : (R^d)⁻¹ ≤ l)
    (p : Period) (C X : Cloud) (near : ‖z-x‖ ≤ R^(d+1)) :
    polynomialArg X R (d+1+1+(d+1+1)+1+(d+d)+1)
      (fun u => ‖shiftSite p C u z-shiftSite p C u x‖^2/l^2) :=
  (shiftSite_sq p C X hr near).div (inv_square (by linarith) hl) hr

private lemma edge_err_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ l lo hi : ℝ, (R^d)⁻¹ ≤ l → (R^d)⁻¹ ≤ lo → (R^d)⁻¹ ≤ hi-lo → hi ≤ 1 →
    ∀ p C X (x z : Plane), ‖z-x‖ ≤ R^(d+1) →
      TwoCuts X R D (fun u => fall lo hi (err l (shiftSite p C u z-shiftSite p C u x))) := by
  let m := d+1+1+(d+1+1)+1+(d+d)+1
  obtain ⟨D,b⟩ := radial_jets (m+1)
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (512:ℝ)] with R cut hr
  intro l lo hi hl hp hg hi' p C X x z hn
  have one : 1 ≤ R := by linarith
  have sm := inv_anti₀ (show 0 < R^d by positivity)
    (pow_le_pow_right₀ one (by unfold m; omega : d ≤ m+1))
  have e := (scaled_square hr hl p C X hn).sub
    (.const X (by rw [abs_one]; exact one_le_pow₀ one : |(1:ℝ)| ≤ R^m)) (by linarith)
  exact ((cut X _ e).2 lo hi (sm.trans hp) (sm.trans hg) (hi'.trans (one_le_pow₀ one))).2.2

private lemma angle_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ l : ℝ, (R^d)⁻¹ ≤ l → ∀ p C X (x y z : Plane), ‖y-x‖ ≤ R^(d+1) →
      ‖z-x‖ ≤ R^(d+1) →
      TwoCuts X R D (fun u =>
        rise (1/2) (3/4) (Local.cross (shiftSite p C u y-shiftSite p C u x)
          (shiftSite p C u z-shiftSite p C u x)/l^2)) := by
  let m := d+1+1+(d+1+1)+1+1+(d+d)+1
  obtain ⟨D,b⟩ := step_jets (m+1+1)
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (512:ℝ)] with R cut hr
  intro l hl p C X x y z ny nz
  have one : 1 ≤ R := by linarith
  have cr := (shiftSite_cross p C X hr ny nz).div (inv_square one hl) hr
  exact cut X _ (cr.sub_div (b := 1/2) (c := 3/4-1/2) (e := 1) hr
    (le_trans (by norm_num) (one_le_pow₀ one)) (by norm_num; linarith))

private lemma exclusion_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ l gap : ℝ, (R^d)⁻¹ ≤ l → gap ∈ Icc (1:ℝ) 1.32 →
    ∀ p C X (x z : Plane), ‖z-x‖ ≤ R^(d+1) →
      TwoCuts X R D (fun u => rise gap 1.34 (‖shiftSite p C u z-shiftSite p C u x‖/l)) := by
  let m := d+1+1+(d+1+1)+1+(d+d)+1
  obtain ⟨D,b⟩ := radial_jets m
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (512:ℝ)] with R cut hr
  intro l gap hl hg p C X x z hn
  have one : 1 ≤ R := by linarith
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have big : 512 ≤ R^m := hr.trans (le_self_pow₀ one (by unfold m; omega))
  have sm : (R^m)⁻¹ ≤ 1/50 :=
    (inv_anti₀ (by norm_num : (0:ℝ) < 512) big).trans (by norm_num)
  have e := ((cut X _ (scaled_square hr hl p C X hn)).2 gap 1.34
    (by linarith [hg.1]) (by linarith [hg.2]) (by linarith)).2.1
  simpa only [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq lp.le] using e

def starMotion (p : Period) (Y C : Cloud) (l lo hi gap : ℝ) (x : Plane)
    (y : Fin 6 → Plane) : Fun := fun u =>
  Concrete.star (support p (Run.move p (mobile C u) Y)) l lo hi gap
    (shiftSite p C u x) (shiftSite p C u ∘ y)

private lemma distant_spoke (hl : 0 < l) (lt : lo < hi) (h : hi ≤ 1) (p : Period) (C Y : Cloud)
    (gap : ℝ) (k : Fin 6) (far : 3*l < ‖y k-x‖) :
    ∀ᶠ u in 𝓝 (id : Map), starMotion p Y C l lo hi gap x y u = 0 := by
  have c := ((shiftSite_cont p C (y k)).sub (shiftSite_cont p C x)).norm
  have d : 2*l < ‖shiftSite p C id (y k)-shiftSite p C id x‖ := by
    rw [shiftSite_id,shiftSite_id]; linarith
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds d)] with u hu
  by_contra ne
  exact (not_le.mpr hu) (spoke_near hl lt h ne k)

theorem star_jets (w : Window) (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → ∀ j,
      let R := (a.R j:ℝ)
      ∀ p : Period, a.radius j ≤ p.L →
      ∀ Y, separated p a.η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
      ∀ l lo hi gap : ℝ, (R^d)⁻¹ ≤ l → l ≤ K₀ a → l ≤ R^d →
        (R^d)⁻¹ ≤ lo → (R^d)⁻¹ ≤ hi-lo → hi ≤ 1 → gap ∈ Icc (1:ℝ) 1.32 →
      ∀ x ∈ support p Y, ∀ y : Fin 6 → Plane, (∀ i, y i ∈ support p Y) →
      ∀ C X, TwoCuts X R D (starMotion p Y C l lo hi gap x y) := by
  obtain ⟨a₁,err⟩ := edge_err_jets d
  obtain ⟨a₂,ang⟩ := angle_jets d
  obtain ⟨a₃,excl⟩ := exclusion_jets d
  obtain ⟨a₄,edges⟩ := cuts_mul a₁ a₁
  obtain ⟨a₅,turn⟩ := cuts_mul a₄ a₂
  obtain ⟨a₆,spokes⟩ := both_jets a₅ 1
  obtain ⟨a₇,others⟩ := both_jets a₃ 1
  obtain ⟨D,all⟩ := cuts_mul a₆ a₇
  refine ⟨D,?_⟩
  filter_upwards [neighbours_bound w,large_radius w (err.and (ang.and (excl.and
    (edges.and (turn.and (spokes.and (others.and (all.and (eventually_ge_atTop (6:ℝ))))))))))]
    with a card cond
  intro num v j R p hp Y sep dom l lo hi gap hl hk ub lp lh hi' hg x hx y hy C X
  obtain ⟨e,g,f,pair,face,inner,outer,prod,hr⟩ := cond num j
  change 6 ≤ R at hr
  have one : 1 ≤ R := by linarith
  have lpos : 0 < l := lt_of_lt_of_le (by positivity) hl
  have lt : lo < hi := sub_pos.mp (lt_of_lt_of_le (by positivity) lh)
  by_cases good : ∀ i, ‖y i-x‖ ≤ 3*l
  case neg =>
    push Not at good
    obtain ⟨k,hk⟩ := good
    exact (fixed_cuts X one D (left_mem_Icc.mpr zero_le_one)).congr
      ((distant_spoke lpos lt hi' p C Y gap k hk).mono fun _ h => h.symm)
  have radius : 6*l ≤ R^(d+1) := by rw [pow_succ']; gcongr
  have bound (i) := (good i).trans ((by linarith : 3*l ≤ 6*l).trans radius)
  have step (i) : ‖y (i+1)-y i‖ ≤ R^(d+1) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    rw [norm_sub_rev x]
    exact (add_le_add (good _) (good _)).trans (by linarith)
  let T := fun u => shiftSite p C u
  let E := fun i u => fall lo hi (Orient.err l (T u (y i)-T u x)) *
    fall lo hi (Orient.err l (T u (y (i+1))-T u (y i))) *
      rise (1/2) (3/4) (Local.cross (T u (y i)-T u x) (T u (y (i+1))-T u x)/l^2)
  have core := inner Finset.univ X E
    (by rw [pow_one,Finset.card_univ,Fintype.card_fin]; norm_num; unfold R at hr; exact_mod_cast hr) fun i _ =>
    face X _ _ (pair X _ _ (e l lo hi hl lp lh hi' p C X _ _ (bound i))
      (e l lo hi hl lp lh hi' p C X _ _ (step i))) (g l hl p C X _ _ _ (bound i) (bound _))
  let I := otherSites p Y x y l
  have size : (I.card:ℝ) ≤ R^1 := by
    rw [pow_one]
    exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (card num v j p hp Y sep x l ⟨lpos,hk⟩))
  have ext := outer I X (fun z u => rise gap 1.34 (‖T u z-T u x‖/l)) size fun z hz =>
    f l gap hl hg p C X _ _ ((mem_neighbours.mp (Finset.mem_filter.mp hz).1).2.trans
      ((by linarith : 3*l ≤ 6*l).trans radius))
  exact (prod X _ _ core ext).congr ((moving_row v.2.2.1 sep dom C lpos
    (by linarith [hg.2] : gap < 1.34) hx hy).mono fun _ h => h.symm)

end Orient.Swap.Jet
