import Orient.Swap.Loc.Replace

/-! The normalized preliminary weight depends only on the lifted particles
in a fixed disc. Interior subsets and label assignments are extended by zero
before comparing sums. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {p : Period} {z : Plane} {X Y A : Cloud} {a : Params} {i : ℕ}
  {l : ℕ → ℝ} {f F : Patch}

def summand (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (z : Plane) (X A : Cloud) (f : Patch) :=
  (chosen a i p z X A f).indicator (centreTerm a l i p (X \ A) A f z z)

lemma total_eq (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (z : Plane) (X : Cloud) :
    total a l i p z X = ∑' A : Cloud, ∑' f : Patch, max 0 (∑' F, summand a l i p z X A f F) := by
  unfold total
  rw [sum_eq_tsum_indicator]
  refine tsum_congr fun A => ?_
  by_cases ha : A ⊆ X
  · rw [indicator_of_mem (show A ∈ (X.powerset : Set Cloud) from Finset.mem_powerset.mpr ha)]
    rw [tsum_subtype (labels a i (X \ A)) (fun f => weight a l i p (z,X \ A,f) A true)]
    refine tsum_congr fun f => ?_
    by_cases hf : f ∈ labels a i (X \ A)
    · rw [indicator_of_mem hf]
      change frozenWeight a l i p (X \ A) A f z z = _
      rw [frozenWeight,tsum_subtype _ (centreTerm a l i p (X \ A) A f z z)]
      simp only [summand,chosen,ha,true_and,ofPred_mem_eq]
    have off : chosen a i p z X A f = ∅ := eq_empty_of_forall_notMem fun _ h => hf h.2.2.2.1
    simp [hf,summand,off]
  simp [ha,summand,chosen]

lemma transfer_one (s : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (ag : Agree p z (reach a i) X Y) (sep : separated p a.η Y)
    (dom : ∀ x ∈ Y, x.1 ∈ p.domain)
    (h : summand a l i p z X A f F ≠ 0) :
    summand a l i p z X A f F = summand a l i p z Y A f F := by
  have good : F ∈ chosen a i p z X A f := by
    by_contra bad
    exact h (indicator_of_notMem bad _)
  rw [summand,indicator_of_mem good] at h
  obtain ⟨b,near⟩ := term_range s hr hl h
  have g := chosen_transfer hr hl ag sep dom near good
  have stars (v) (hv : v ∈ patch (a.R i) true) :
      Concrete.star (support p X) (l i) (a.τ/2) a.τ 1.3 (F v) (fun k => F (v+eu k)) =
      Concrete.star (support p Y) (l i) (a.τ/2) a.τ 1.3 (F v) (fun k => F (v+eu k)) :=
    star_eq hl.1 (by norm_num) (ag.near (close_zero (near _ (in_extended hv)))) _
  have t := clients s hr hl ag b
  rw [summand,summand,indicator_of_mem good,indicator_of_mem g]
  have e : centre (a.R i) p (z,Y \ A,f) = centre (a.R i) p (z,X \ A,f) := rfl
  simp only [centreTerm,Finset.sdiff_union_of_subset good.1,Finset.sdiff_union_of_subset g.1,e,
    t,Finset.prod_congr rfl stars]
  rfl

theorem total_local (s : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (ag : Agree p z (reach a i) X Y) (sx : separated p a.η X) (sy : separated p a.η Y)
    (dx : ∀ x ∈ X, x.1 ∈ p.domain) (dy : ∀ x ∈ Y, x.1 ∈ p.domain) :
    total a l i p z X = total a l i p z Y := by
  rw [total_eq,total_eq]
  refine tsum_congr fun A => tsum_congr fun f => congrArg (max (0:ℝ)) (tsum_congr fun F => ?_)
  by_cases h : summand a l i p z X A f F = 0
  · by_cases h' : summand a l i p z Y A f F = 0
    · exact h.trans h'.symm
    exact (transfer_one s hr hl ag.symm sx dx h').symm
  exact transfer_one s hr hl ag sy dy h

lemma keep_sep {η : ℝ} (sx : separated p η X) (k : ℕ) : separated p η (keepBits k X) := by
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  exact sx u hu w hw (fun e => ne (by rw [e]))

lemma keep_domain (dx : ∀ x ∈ X, x.1 ∈ p.domain) (k : ℕ) :
    ∀ x ∈ keepBits k X, x.1 ∈ p.domain := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  exact dx u hu

theorem prelim_local (s : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (ag : Agree p z (reach a i) X Y) (sx : separated p a.η X) (sy : separated p a.η Y)
    (dx : ∀ x ∈ X, x.1 ∈ p.domain) (dy : ∀ x ∈ Y, x.1 ∈ p.domain) :
    prelim a l i p z X = prelim a l i p z Y :=
  total_local s hr hl (ag.keep _) (keep_sep sx _) (keep_sep sy _) (keep_domain dx _) (keep_domain dy _)

end Orient.Swap
