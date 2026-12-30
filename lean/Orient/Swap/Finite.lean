import Orient.Swap.Smoothing

/-! Finiteness in `Run.Four` without any lower bound on either mass.
The crude count of completions is used for finiteness only. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}

lemma star_range (S : Set Plane) (l lo hi gap : ℝ) (x : Plane) (y : Fin 6 → Plane) :
    Concrete.star S l lo hi gap x y ∈ Icc (0:ℝ) 1 := by
  refine mul_range (prod_range fun _ _ => mul_range (mul_range (step_range _) (step_range _))
    (step_range _)) ?_
  have h (z : S) : (if z.val = x ∨ z.val ∈ range y then (1:ℝ) else
      rise gap 1.34 (‖z.val-x‖/l)) ∈ Icc (0:ℝ) 1 := by
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact step_range _
  exact ⟨tprod_nonneg fun i => (h i).1,tprod_le_of_prod_le' le_rfl
    fun _ => (prod_range fun i _ => h i).2⟩

lemma completion_count {o : Bool} (S : Finset (completions a j p ν A o)) :
    S.card ≤ (ν.2.1 ∪ A).card ^ (extend (patch (a.R j) o)).card := by
  let I := extend (patch (a.R j) o)
  let Y := ν.2.1 ∪ A
  have candidate (u : S) (i : I) : ∃ y : Y, liftAt p ν.1 y.val.1 = u.val.val i := by
    obtain ⟨x,hx,h,_⟩ := u.val.property.2.2.2.2.2.2.1 i i.property
    exact ⟨⟨x,hx⟩,h⟩
  choose f hf using candidate
  have inj : Function.Injective f := by
    intro u v e
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    by_cases hi : i ∈ I
    · exact (hf u ⟨i,hi⟩).symm.trans (by rw [e]; exact hf v ⟨i,hi⟩)
    exact (u.val.property.2.2.2.2.2.2.2.2.1 _ hi).trans
      (v.val.property.2.2.2.2.2.2.2.2.1 _ hi).symm
  simpa only [Fintype.card_fun,Fintype.card_coe] using Fintype.card_le_of_injective f inj

lemma refill_bound (l : ℕ → ℝ) {N : ℕ} (hn : (ν.2.1 ∪ A).card ≤ N) :
    refill a l j p ν A ≤ (N:ℝ) ^ (extend (patch (a.R j) false)).card := by
  refine max_le (by positivity) (tsum_le_of_sum_le' (by positivity) fun S => ?_)
  have b : (S.card : ℝ) ≤ (N:ℝ) ^ (extend (patch (a.R j) false)).card := by
    exact_mod_cast (completion_count S).trans (Nat.pow_le_pow_left hn _)
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simpa)
  exact (mul_range (mul_range (prod_range fun _ _ => step_range _)
    (prod_range fun _ _ => star_range ..)) ⟨zero_le_one,le_rfl⟩).2

lemma exit_nonneg (hβ : 0 < a.β) (hκ : 0 < a.κ) (i : ℕ) (p : Period) (X : Cloud) :
    0 ≤ (run a U).exitRate i p X := by
  let r := run a U
  refine div_nonneg (integral_nonneg fun z => ?_) (sq_nonneg _)
  have h : 0 ≤ r.prelim i p z X := prelim_nonneg a r.spacing i p z X
  exact div_nonneg (mul_nonneg (mul_nonneg hκ.le hβ.le) h) (add_nonneg zero_le_one h)

lemma chem_bound (hβ : 0 < a.β) (hκ : 0 < a.κ) {N : ℕ} {Y : Cloud} (h : Y.card ≤ N) :
    (run a U).chem j p Y ≤ |a.β*a.μ| * N := by
  unfold Run.chem
  refine (sub_le_self _ (Finset.sum_nonneg fun i _ =>
    exit_nonneg (U := U) hβ hκ i p Y)).trans ?_
  exact mul_le_mul (le_abs_self _) (Nat.cast_le.mpr h) (by positivity) (abs_nonneg _)

lemma local_bound {V : ℕ → Correction} {K : ℝ} {N : ℕ} (hη : 0 < a.η)
    (hR : 0 < a.R j) (hk : 0 ≤ K)
    (h : ∀ X, separated none a.η X → X.card ≤ N → |planeH a (V j) X| ≤ K)
    (hs : separated p a.η (ν.2.1 ∪ A)) (hc : (ν.2.1 ∪ A).card ≤ N) :
    |localH a V j p ν A| ≤ K + K := by
  let f := fun x : Plane × Bits => (liftAt p ν.1 x.1,x.2)
  have s := up_sep hs ν.1
  rw [Finset.image_union] at s
  unfold localH
  refine average_bound (fun _ => step_range _) fun C hC =>
    convolve_bound hR hη hk h ν.1 ?_ ?_
  · have sub : C ∪ A.image f ⊆ ν.2.1.image f ∪ A.image f :=
      Finset.union_subset_union hC (Finset.Subset.refl _)
    exact fun x hx y hy => s _ (sub hx) _ (sub hy)
  have sub : C ∪ A.image f ⊆ (ν.2.1 ∪ A).image f := by
    rw [Finset.image_union]
    exact Finset.union_subset_union hC (Finset.Subset.refl _)
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans hc)

lemma supp_count {o : Bool} (hc : Nonempty (completions a j p ν A o)) {N : ℕ}
    (h : ∀ X, separated p a.η X → (∀ x ∈ X, x.1 ∈ p.domain) → X.card ≤ N) :
    separated p a.η (ν.2.1 ∪ A) ∧ (ν.2.1 ∪ A).card ≤ N := by
  obtain ⟨_,hs,_,_,ha,he,_⟩ := hc
  refine ⟨hs,h _ hs fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (he _ hx).1
  exact (ha _ hx).1

lemma integral_finite (hβ : 0 < a.β) (hκ : 0 < a.κ) (hη : 0 < a.η)
    (hR : 0 < a.R j) (hi : (run a U).Input j) {o : Bool} {u : Cloud → ℝ}
    (hs : ∀ A, 0 < u A → Nonempty (completions a j p ν A o))
    (hb : ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ A, Coloured (a.topBit j+1) A →
      (ν.2.1 ∪ A).card ≤ N → u A ≤ M) :
    (run a U).integralAt j p ν u ≠ ⊤ := by
  let r := run a U
  obtain ⟨N,hn⟩ := count_domain hη p
  obtain ⟨M,hm,h⟩ := hb N
  obtain ⟨K,hk,H⟩ := energy_bound (a := a) (hi.1 j le_rfl) hη N
  have hv : volume (r.polygon j p ν) ≠ ⊤ :=
    ((measure_mono (show r.polygon j p ν ⊆ _ from fun _ hx => domain_ball p hx.1)).trans_lt
      measure_closedBall_lt_top).ne
  let B := Real.exp (|a.β*a.μ| * N - r.chem j p ν.2.1)
  unfold Run.integralAt
  refine mass_bounded (c := M * B * Real.exp (K+K)) hv fun A ha => ENNReal.ofReal_le_ofReal ?_
  have g := gamma_range (a := a) (U := U) j p ν A
  by_cases pos : 0 < u A
  · obtain ⟨sep,card⟩ := supp_count (hs A pos) hn
    have bound : r.gamma j p ν A ≤ B := g.2.trans (Real.exp_le_exp.mpr
      (sub_le_sub (chem_bound (U := U) (j := j) (p := p) hβ hκ card) le_rfl))
    have sm : r.localH j p ν A ≤ K + K :=
      (le_abs_self _).trans (local_bound (V := r.U) hη hR hk H sep card)
    exact mul_le_mul (mul_le_mul (h A ha card) bound g.1 hm)
      (Real.exp_le_exp.mpr sm) (Real.exp_pos _).le (mul_nonneg hm (Real.exp_pos _).le)
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp pos) g.1)
    (Real.exp_pos _).le).trans (by unfold B; positivity)

theorem finite_both (n : Numeric a) (v : a.Valid) (c : a.Cold)
    (hi : (run a U).Input j) (h : (run a U).ChannelOK j p ν) :
    let r := run a U
    r.Zo j p ν ≠ ⊤ ∧ r.Zn j p ν ≠ ⊤ := by
  intro r
  have hr : 0 < a.R j := by
    have := n.span j
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at this
    exact (not_lt_of_ge this) (by positivity)
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · exact integral_finite (o := true) c.1 hκ v.2.2.1 hr hi
      (fun A => old_completion (l := r.spacing)) fun _ =>
        ⟨1,zero_le_one,fun A ha _ => old_le_one (l := r.spacing) (a := a) (j := j) (p := p)
          (ν := ν) (fun x hx => (h.2.2.1 _ hx).2) ha⟩
  exact integral_finite (o := false) c.1 hκ v.2.2.1 hr hi (fun A => completion (l := r.spacing))
    fun N => ⟨(N:ℝ) ^ (extend (patch (a.R j) false)).card,by positivity,
      fun _ _ hn => refill_bound r.spacing hn⟩

end Orient.Swap
