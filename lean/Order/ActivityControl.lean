import Order.ColumnEstimate
import Order.RankLimit
import Order.Reserve
import Order.SwitchJets

/-! Uniform estimates on one rejected particle. Only coordinates touched
by the grid are removed from the external field. The telescoping term
at a touched coordinate is multiplied by the full untouched field before
the estimate at a close pair is applied. -/
noncomputable section
open LJ Filter Finset
open scoped Classical
namespace Orient.Thin.Cluster

private lemma absorb_columns {A B C β M t : ℝ} {r : ℕ} (ha : 1 ≤ A)
    (hb : 0 < B) (hc : 1 ≤ C) (ht : 0 ≤ t) (hβ : 8 ≤ β) (hr : r ≤ 7) :
    (r:ℝ) * (A * Real.exp (-(M+7*B)*β)) * ((64*(C*Real.exp (B*β)))^r*t) +
      Real.exp (-(M+7*B)*β) * ((64*(C*Real.exp (B*β)))^r*t) ≤
      (8*A*(64*C)^7) * Real.exp (-M*β) * t := by
  have ar : (r:ℝ) ≤ 7 := by exact_mod_cast hr
  have c : 1 ≤ 64*C := by linarith
  have a : 0 < A := by linarith
  have d : 0 < C := by linarith
  rw [← mul_assoc (64:ℝ),mul_pow,← Real.exp_nat_mul]
  have p : Real.exp (-(M+7*B)*β) * Real.exp (r*(B*β)) ≤ Real.exp (-M*β) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ar (show 0 ≤ B*β from mul_nonneg hb.le (by linarith))]
  calc
    _ = (r*A+1)*(64*C)^r * (Real.exp (-(M+7*B)*β)*Real.exp (r*(B*β))) * t := by ring
    _ ≤ _ := by
      have h₁ : (r:ℝ)*A+1 ≤ 8*A := by nlinarith
      have h₂ := pow_le_pow_right₀ c hr
      gcongr

set_option maxHeartbeats 2000000 in
theorem activity_control (w : Window) {M : ℝ} (hM : 0 < M) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ {p : Period}, 4 < p.L → ∀ {β : ℝ}, 8 ≤ β →
      ∀ {k : ℕ} {x : Args k} {L : Grid k}, Room η p x L → L.length ≤ 7 →
      ∀ {ι α : Type} [Fintype ι] [LinearOrder α] (y : ι → Plane),
        (∀ i, y i ∈ p.domain) → ∀ (a : ι) (A : Finset (Fin k)),
        Control (support (1/2) p x y a) (fun i => reach p y (x i)) x A L
          (fun t z U => activity (α := α) w β η p z U y a t) (C * Real.exp (-M*β)) := by
  obtain ⟨B,hB,jets⟩ := switch_bounds w
  let T := M+7*B
  obtain ⟨η₁,h₁,res⟩ := reserve_near w (show 0 < T by unfold T; positivity)
  obtain ⟨η₂,h₂,_,sf⟩ := strong_field w T
  refine ⟨min η₁ (min η₂ (1/4)),by positivity,fun η he hη => ?_⟩
  obtain ⟨u,v⟩ := le_min_iff.mp hη
  obtain ⟨v,d⟩ := le_min_iff.mp v
  obtain ⟨A,hA,near⟩ := res η he u
  obtain ⟨C,hC,jets⟩ := jets η he d
  have ap := one_pos.trans_le hA
  have cp := one_pos.trans_le hC
  refine ⟨8*A*(64*C)^7,by positivity,?_⟩
  intro p hp β hβ k x L room m ι α _ _ y hy a U
  let : Nonempty ι := ⟨a⟩
  let f := fun z => pair w.m w.n β p (z-y a)
  let R := C * Real.exp (B*β)
  have rp : 0 < R := by unfold R; positivity
  let H := fun i => reach p y (x i)
  have hH (i) : H i ∈ Set.Ioc (0:ℝ) 1 := ⟨reach_pos _ _ _,reach_le _ _ _⟩
  apply control_of_subgrids hH (fun z hz V =>
    activity_local w β he d y a z (hz.trans room.1.le) V)
  intro l sub z hz V t
  let I := touched (l.map Prod.fst)
  let W := V \ I
  let E := external w β p z W (y a)
  let b (i : Fin k) := decide (t (.inl i) < t (.inr a))
  let g := fun i => factorAt w β η p (y a) (b i)
  let F := fun i => columnValue l z V i f
  let G := fun i => columnValue l z V i (g i)
  let D := fun i => 64*R * H i
  have hs : l.length ≤ 7 := sub.length_le.trans m
  have hc : I.card ≤ 7 := (List.toFinset_card_le _).trans (by simpa using hs)
  have hE : 0 ≤ E := prod_nonneg fun _ _ => pair_nonneg _ _ _ _ _
  have hD (i) : 0 ≤ D i := mul_nonneg (by positivity) (hH i).1.le
  have reach' (i : Fin k) (u : Plane) (hu : ‖u-z i‖ ≤ radius l) :
      R * K6 p u (y a) ≤ D i := by
    have h := site_update (i := i) hz hu
    have r : ‖u-x i‖ ≤ 1/4 := by
      have e := (norm_le_pi_norm (Function.update z i u-x) i).trans (h.trans room.1.le)
      simpa using e
    have le : K6 p (x i) (y a) ≤ H i := by rw [K6_symm]; exact reach_ge _ _ _ _
    rw [show D i = R*(64*H i) by unfold D; ring]
    exact mul_le_mul_of_nonneg_left
      ((k6_close p r).trans (mul_le_mul_of_nonneg_left le (by norm_num))) rp.le
  have regular (i : Fin k) (hi : i ∈ I) (b : Bool) :
      |columnValue l z V i (factorAt w β η p (y a) b)| ≤ D i := by
    obtain ⟨h,_,e⟩ := jets p hp β hβ (y a) b
    refine column_bound i _ _ (column_same l i) (column_nonempty hi)
      ((show (column l i).Sublist l from List.filter_sublist).length_le.trans hs)
      h (hD i) 1 ((e _).1.trans (reach' i _ (by simpa using radius_nonneg l))) ?_
    intro u hu r hr mr
    exact ((e u).2.1 r hr mr).trans (reach' i _ (hu.trans (column_radius _ _)))
  have hF (i) (hi : i ∈ I) : |F i| ≤ D i := by
    have eq : factorAt w β η p (y a) false = f := by funext u; simp [factorAt,f]
    simpa only [eq] using regular i hi false
  have hG (i) (hi : i ∈ I) : |G i| ≤ D i := regular i hi (b i)
  have hgap (i) (hi : i ∈ I) :
      |E * (F i - G i)| ≤ (A * Real.exp (-T*β))*D i := by
    obtain ⟨_,h,e⟩ := jets p hp β hβ (y a) (b i)
    refine column_gap hi hs h E hE (mul_nonneg (by positivity) (hD i)) ?_
    intro u hu r hr
    refine (mul_le_mul_of_nonneg_left ((e u).2.2 r hr) hE).trans ?_
    split
    · next close =>
      have outside := near p hp β hβ (Function.update z i u) W i
        (fun hj => (mem_sdiff.mp hj).2 hi) (room.2 _ (site_update hz hu))
        (y a) (hy a) (by simpa using close)
      rw [Function.update_self,external_update w β p z u _
        (show i ∉ W from fun hj => (mem_sdiff.mp hj).2 hi)] at outside
      rw [mul_left_comm,mul_comm]
      exact mul_le_mul outside (reach' i _ hu)
        (mul_nonneg rp.le (K6_pos _ _ _).le) (by positivity)
    · rw [mul_zero,mul_zero]
      exact mul_nonneg (by positivity) (hD i)
  have e := telescope_activity I F G D E (A * Real.exp (-T*β))
    (by positivity) (fun i _ => hD i) hF hG hgap
  have hu := activity_bound (sf he v) he hp (by linarith : 0 ≤ β)
    (room.2 z (by linarith [radius_nonneg l])) W hy a t
  have hv : |∏ i ∈ I, G i| ≤ ∏ i ∈ I, D i := by
    rw [Finset.abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hG
  have hm := mul_le_mul hu hv (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_mul] at hm
  rw [factor_activity]
  dsimp only
  have hg (i : Fin k) : (fun u => f u *
      (if t (.inl i) < t (.inr a) then edge η p u (y a) else 1)) = g i := by
    funext u
    simp only [g,factorAt,f,b,decide_eq_true_eq]
  change |E * ((∏ i ∈ I, F i) - ∏ i ∈ I, columnValue l z V i (fun u => f u *
    (if t (.inl i) < t (.inr a) then edge η p u (y a) else 1))) +
    activity w β η p z W y a t * ∏ i ∈ I, columnValue l z V i (fun u => f u *
    (if t (.inl i) < t (.inr a) then edge η p u (y a) else 1))| ≤ _
  simp_rw [hg]
  refine (abs_add_le _ _).trans ((add_le_add e hm).trans ?_)
  have hz' : ∏ i ∈ I, D i = (64*R)^I.card * payment H l := by
    simp only [D,prod_mul_distrib,prod_const,payment,I,mul_pow]
  rw [hz']
  exact absorb_columns hA hB hC (prod_nonneg fun i _ => (hH i).1.le) hβ hc

end Orient.Thin.Cluster
