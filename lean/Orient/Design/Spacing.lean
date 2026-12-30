import Orient.Design.Basic

noncomputable section
open LJ LJ.Exp Real Filter Set Topology
namespace Orient.Concrete

-- (2.11) at the actual free energy read from the trajectory.
def equation (r : Run) (i : ℕ) (t : ℝ) :=
  r.a.β*(r.a.μ-Exp.muT r.a.w.m r.a.w.n t) - log r.a.β + r.response i t

variable {r : Run} {j : ℕ}

private lemma linear_est {F G x M S : ℝ} (hx : |x| ≤ S) (hf : |F| + |G| ≤ M) :
    |F - x*G/2| ≤ (2+S)*M := by
  have f := (le_add_of_nonneg_right (abs_nonneg G)).trans hf
  have g := (le_add_of_nonneg_left (abs_nonneg F)).trans hf
  have m := (abs_nonneg F).trans f
  have s := (abs_nonneg x).trans hx
  have q := mul_le_mul hx g (abs_nonneg _) s
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_nonneg s m]

lemma response_at (v : r.a.Valid) (a : Numeric r.a) (h : FreeEnergy r j) {i : ℕ}
    (hi : i ≤ j) {t : ℝ}
    (ht : t ∈ Icc r.a.tlo r.a.thi) :
    |r.response i t| ≤ r.a.C ∧
    (∀ u ∈ Icc r.a.tlo r.a.thi, |r.response i t-r.response i u| ≤
      r.a.C * |Exp.muT r.a.w.m r.a.w.n t-Exp.muT r.a.w.m r.a.w.n u|) ∧
    (i < j → |r.response (i+1) t-r.response i t| ≤
      r.a.C*(r.a.drift i + exp (-r.a.c*r.a.β*r.a.scale i))) :=
  by
  let l := ell r.a.w.m r.a.w.n
  let S := Gen.spacing r.a.w.m r.a.w.n
  let I := l '' Icc r.a.tlo r.a.thi
  have hn : 2 < r.a.w.n := by linarith [r.a.w.hn]
  have s : 0 < S := Gen.spacing_pos hn r.a.w.hm
  have hl : 1 < t := v.2.2.2.1.trans_le ht.1
  have x : l t ∈ I := mem_image_of_mem _ ht
  have hx : |l t| ≤ S := by
    rw [abs_of_pos (show 0 < l t from ell_pos hn r.a.w.hm (by linarith))]
    exact ell_le hn r.a.w.hm hl.le
  let K := r.a.Fbudget
  have cost : (2+S)*K = sqrt r.a.C := mul_div_cancel₀ _ (by linarith)
  have sq := sqrt_le_self_iff.mpr (Or.inr a.big)
  have H := h.1 i hi
  obtain ⟨_,f,g⟩ := H _ x
  constructor
  · exact (linear_est hx f).trans (cost.le.trans sq)
  constructor
  · intro u hu
    have y : l u ∈ I := mem_image_of_mem _ hu
    have hc : Convex ℝ I := by
      apply Real.convex_iff_isPreconnected.mpr
      refine isPreconnected_Icc.image l ?_
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
        Or.inl (show x ≠ 0 by linarith [hx.1,v.2.2.2.1]))
    have der : ∀ z ∈ I, ‖deriv (r.F i) z‖ ≤ K := fun z hz => by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (H z hz).2.1
    have e := hc.norm_image_sub_le_of_norm_deriv_le (fun z hz => (H z hz).1) der y x
    simp only [Real.norm_eq_abs] at e
    have q := mul_le_mul hx (g _ y) (abs_nonneg _) s.le
    have w := mul_le_mul_of_nonneg_left (der _ y) (abs_nonneg (l t-l u))
    rw [Real.norm_eq_abs] at w
    let F := r.F i
    have d : |l t*deriv F (l t)-l u*deriv F (l u)| ≤ (S+1)*(K*|l t-l u|) := by
      rw [show l t*deriv F (l t)-l u*deriv F (l u) =
        l t*(deriv F (l t)-deriv F (l u)) + (l t-l u)*deriv F (l u) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      change |l t| * |deriv F (l t)-deriv F (l u)| ≤ S*(K*|l t-l u|) at q
      linarith
    have bound : |r.response i t-r.response i u| ≤ (2+S)*K*|l t-l u| := by
      rw [show r.response i t-r.response i u = (F (l t)-F (l u)) -
        (l t*deriv F (l t)-l u*deriv F (l u))/2 by unfold Run.response; dsimp [l,F]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have m : 0 ≤ K*|l t-l u| := (abs_nonneg _).trans e
      linarith [mul_nonneg s.le m]
    rw [cost] at bound
    have w' := mul_le_mul_of_nonneg_left (a.lip' t ht u hu) (sqrt_nonneg r.a.C)
    rw [← mul_assoc (sqrt _) (sqrt _),mul_self_sqrt (zero_le_one.trans a.big)] at w'
    exact bound.trans ((show sqrt r.a.C*|l t-l u| ≤ sqrt r.a.C*(2*|l t-l u|) by
      gcongr; linarith [abs_nonneg (l t-l u)]).trans w')
  intro hij
  have w := linear_est hx (h.2.1 i hij _ x)
  rw [← mul_assoc,cost] at w
  rw [show r.response (i+1) t - r.response i t = (r.F (i+1) (l t) - r.F i (l t)) -
    l t * (deriv (r.F (i+1)) (l t) - deriv (r.F i) (l t))/2 by
      unfold Run.response; dsimp [l]; ring]
  exact w.trans (mul_le_mul_of_nonneg_right sq (by unfold Params.drift; positivity))

lemma qcont (v : r.a.Valid) (a : Numeric r.a) (h : FreeEnergy r j) {i} (hi : i ≤ j) :
    ContinuousOn (equation r i) (Icc r.a.tlo r.a.thi) := by
  have m : ContinuousOn (Exp.muT r.a.w.m r.a.w.n) (Icc r.a.tlo r.a.thi) :=
    fun t ht => (hasDerivAt_muT (by linarith [r.a.w.hn]) r.a.w.hm
      (by linarith [ht.1,v.2.2.2.1])).continuousAt.continuousWithinAt
  apply ContinuousOn.add ((continuousOn_const.mul (continuousOn_const.sub m)).sub continuousOn_const)
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have g := (tendsto_iff_dist_tendsto_zero.mp (m x hx)).const_mul r.a.C
  rw [mul_zero] at g
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ g
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Real.dist_eq] using (response_at v a h hi hy).2.1 x hx

lemma root_spec (v : r.a.Valid) (a : Numeric r.a) (h : FreeEnergy r j) {i} (hi : i ≤ j)
    (choice : r.tRef i = root r.a (r.F i)) :
    r.tRef i ∈ Icc r.a.tlo r.a.thi ∧ equation r i (r.tRef i) = 0 := by
  have le := (v.2.2.2.2.1.trans v.2.2.2.2.2.1).le
  have hl := (abs_le.mp (response_at v a h hi (left_mem_Icc.mpr le)).1).1
  have hu := (abs_le.mp (response_at v a h hi (right_mem_Icc.mpr le)).1).2
  have hb : 0 ≤ r.a.β := by linarith [a.cold,a.big]
  have e : (0:ℝ) ∈ Icc (equation r i r.a.thi) (equation r i r.a.tlo) := by
    unfold equation
    exact ⟨by linarith [mul_le_mul_of_nonneg_left a.hi hb,a.log],by linarith [a.lo]⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' le (qcont v a h hi) e
  rw [choice,root]
  split
  · rename_i g
    refine ⟨g.choose_spec.1,?_⟩
    unfold equation Run.response
    rw [← add_sub_assoc]
    exact g.choose_spec.2
  · rename_i g
    exfalso
    apply g
    refine ⟨t,ht,?_⟩
    unfold equation Run.response at eq
    rw [← add_sub_assoc] at eq
    exact eq

lemma close (v : r.a.Valid) (a : Numeric r.a) (h : FreeEnergy r j) {i} (hi : i ≤ j)
    (ht : r.tRef i ∈ Icc r.a.tlo r.a.thi) (e : equation r i (r.tRef i) = 0) :
    |r.spacing i-r.a.ℓ| ≤ r.a.C*log r.a.β / r.a.β := by
  have p := (response_at v a h hi ht).1
  have hb : 0 < r.a.β := by linarith [a.cold,a.big]
  have hc : 0 < r.a.C := by linarith [a.big]
  let d := Exp.muT r.a.w.m r.a.w.n (r.tRef i) - r.a.μ
  have u : r.a.β * |d| ≤ 2*log r.a.β := by
    rw [← abs_of_pos hb,← abs_mul,abs_le,abs_of_pos hb]
    unfold d
    unfold equation at e
    constructor <;> linarith [(abs_le.mp p).1,(abs_le.mp p).2,a.log,a.big]
  have q : 2*|r.spacing i-r.a.ℓ| ≤ r.a.C*|d| :=
    a.lip _ ht _ ⟨v.2.2.2.2.1.le,v.2.2.2.2.2.1.le⟩
  rw [le_div_iff₀ hb]
  linarith [mul_le_mul_of_nonneg_left q hb.le,mul_le_mul_of_nonneg_left u hc.le]

-- (drift) geometric summation in reverse order on [i,j].
lemma response_tail (v : r.a.Valid) (a : Numeric r.a) (c : r.a.Cold) (h : FreeEnergy r j)
    {t} (ht : t ∈ Icc r.a.tlo r.a.thi) (i) (hi : i ≤ j) :
    |r.response i t-r.response j t| ≤ 4*r.a.C*exp (-r.a.c*r.a.β)^(i+1) := by
  let E := exp (-r.a.c*r.a.β)
  have hc := c.2.1
  have hb := c.1
  have he : E ≤ 1/2 := c.2.2.2.2.2.1
  induction hi using Nat.decreasingInduction with
  | self => rw [sub_self,abs_zero]; positivity
  | of_succ i hi ih =>
    have g := (response_at v a h (le_of_lt hi) ht).2.2 hi
    have x : r.a.drift i + exp (-r.a.c*r.a.β*r.a.scale i) ≤ 2 * E^(i+1) := by
      unfold E Params.drift
      rw [← exp_nat_mul,two_mul]
      push_cast
      have u : (i:ℝ)+1 ≤ r.a.scale i := by exact_mod_cast a.step i
      refine add_le_add (exp_le_exp.mpr ?_) (exp_le_exp.mpr ?_)
      · linarith [mul_le_mul_of_nonneg_right a.slower
          (show 0 ≤ r.a.β*(i+1) by positivity)]
      · linarith [mul_le_mul_of_nonneg_left u (mul_pos c.2.2.1 hb).le]
    refine (abs_sub_le _ (r.response (i+1) t) _).trans ?_
    rw [abs_sub_comm (r.response i t)]
    have u := g.trans (mul_le_mul_of_nonneg_left x hc.le)
    change |_-_| ≤ 4*r.a.C*E^(i+1+1) at ih
    rw [pow_succ E (i+1)] at ih
    have ep : 0 < E := exp_pos _
    change _ ≤ 4*r.a.C*E^(i+1)
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ r.a.C*E^(i+1) by positivity)]

lemma difference (v : r.a.Valid) (a : Numeric r.a) (c : r.a.Cold) (h : FreeEnergy r j)
    (roots : ∀ i ≤ j, r.tRef i ∈ Icc r.a.tlo r.a.thi ∧ equation r i (r.tRef i) = 0)
    (i) (hi : i < j) :
    |r.spacing i-r.spacing j| ≤ 4*r.a.C^2*exp (-r.a.c*r.a.β)^(i+1) := by
  obtain ⟨x,ex⟩ := roots i hi.le
  obtain ⟨y,ey⟩ := roots j le_rfl
  have u := (response_at v a h hi.le x).2.1 _ y
  have g := (abs_sub_le (r.response i (r.tRef i)) (r.response i (r.tRef j))
    (r.response j (r.tRef j))).trans (add_le_add u (response_tail v a c h y i hi.le))
  let d := Exp.muT r.a.w.m r.a.w.n (r.tRef i) - Exp.muT r.a.w.m r.a.w.n (r.tRef j)
  have e : r.response i (r.tRef i)-r.response j (r.tRef j) = r.a.β*d := by
    unfold d
    unfold equation at ex ey
    linarith
  rw [e,abs_mul,abs_of_pos c.1] at g
  have b : |d| ≤ 4*r.a.C*exp (-r.a.c*r.a.β)^(i+1) := by
    have f := mul_le_mul_of_nonneg_right (show r.a.C + 1 ≤ r.a.β by linarith [a.big,a.cold])
      (abs_nonneg d)
    change r.a.β*|d| ≤ r.a.C*|d| + _ at g
    linarith
  have hl : 2*|r.spacing i-r.spacing j| ≤ r.a.C*|d| := a.lip _ x _ y
  linarith [abs_nonneg (r.spacing i-r.spacing j),mul_le_mul_of_nonneg_left b c.2.1.le]

lemma drift (a : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold)
    (y : r.tRef j ∈ Icc r.a.tlo r.a.thi) (i : ℕ)
    (b : |r.spacing i-r.spacing j| ≤ 4*r.a.C^2*exp (-r.a.c*r.a.β)^(i+1)) :
    |r.spacing i / r.spacing j - 1| ≤ r.a.c*(r.a.tol (i+1)-r.a.tol i) ∧
    r.a.R i * |r.spacing i-r.spacing j| ≤ r.a.lam := by
  have g := (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (r.a.R i))).trans (a.shift i)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp g
  refine ⟨?_,h₁⟩
  have cp := c.2.1
  have l : 1 ≤ r.a.C*r.spacing j := a.pos _ y
  have lp := pos_of_mul_pos_right (zero_lt_one.trans_le l) cp.le
  have e : r.a.tol (i+1)-r.a.tol i = r.a.τ/(8*((i:ℝ)+1)*(i+2)) := by
    unfold Params.tol
    push_cast
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    field_simp
    ring
  rw [e,show r.spacing i/r.spacing j - 1 = (r.spacing i-r.spacing j)/r.spacing j by
    rw [sub_div,div_self lp.ne'],abs_div,abs_of_pos lp]
  have q := (le_div_iff₀ (show 0 < 16*r.a.C by positivity)).mp h₂
  have ht := v.2.2.2.2.2.2.1
  have cc := c.2.2.1
  have z := mul_le_mul_of_nonneg_right (a.span i)
    (show 0 ≤ |r.spacing i-r.spacing j| * r.a.C by positivity)
  have m := mul_le_mul_of_nonneg_left l (show 0 ≤ |r.spacing i-r.spacing j| by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ lp (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show
    |r.spacing i-r.spacing j| * (8*((i:ℝ)+1)*(i+2))*r.a.C ≤ r.a.c*r.a.τ by linarith) lp.le,
    mul_le_mul_of_nonneg_right m (show 0 ≤ 8*((i:ℝ)+1)*(i+2) by positivity)]

end Orient.Concrete

namespace Orient
open Concrete
theorem spacing : Spacing D := by
  intro a ha hv hc U _ j _ h
  let r := D.run a U
  have hn : Numeric r.a := ha
  have roots := fun i hi => root_spec (r := r) hv hn h (i := i) hi rfl
  refine ⟨fun i hi => ?_,fun i hi => drift hn hv hc (roots j le_rfl).1 i
    (difference hv hn hc h roots i hi)⟩
  obtain ⟨x,e⟩ := roots i hi
  refine ⟨x,close hv hn h hi x e,?_⟩
  unfold equation Run.response at e
  rw [← add_sub_assoc] at e
  exact e
end Orient
