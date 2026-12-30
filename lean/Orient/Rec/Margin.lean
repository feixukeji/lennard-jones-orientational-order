import Orient.Rec.Mean
import Orient.Rec.Decode
import Orient.Design.Calibration

noncomputable section
open Set LJ LJ.Exp Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X : Cloud} {b : Record}

lemma margins (w : Window) : ∀ᶠ a in table w, a.ε ≤ 1/4 ∧
    (∀ i, a.tol i ≤ 1/4) ∧ ∀ t ∈ Icc a.tlo a.thi, a.η < ell a.w.m a.w.n t / 4 := by
  obtain ⟨C,hC⟩ := interval w
  let K := max 1 C
  have hk : 0 < K := lt_max_of_lt_left one_pos
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/(4*K) by positivity)] with η he
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 5 < 26) 4,knobs_large (by decide : 7 < 26) 4]
    with h h5 h7
  refine .of_forall fun β t _ => ⟨?_,?_,?_⟩
  · change (h 5)⁻¹ ≤ 1/4
    rw [one_div]
    exact inv_anti₀ (by norm_num) h5.le
  · intro i
    have hτ := inv_anti₀ (by norm_num : (0:ℝ) < 4) h7.le
    have hp : 0 < h 7 := by linarith
    simp only [Params.tol,sample,settings]
    linarith [show 0 ≤ (h 7)⁻¹/8*(1/(i+1:ℝ)) by positivity]
  intro u hu
  have pos := (hC K (le_max_right _ _)).pos u hu
  exact he.2.trans_le ((div_le_iff₀ (by positivity)).mpr (by change 1 ≤ ell w.m w.n u/4*(4*K); linarith))

lemma good_gap {x y : Plane} {S : Set Plane} {ℓ q : ℝ}
    (hl : 0 < ℓ) (hq : q ≤ 1/4) (hg : Good ℓ q S x) (hy : y ∈ S) (ne : y ≠ x) :
    ℓ/2 ≤ ‖y-x‖ := by
  by_contra! t
  obtain ⟨v,_,_,all,err⟩ := hg.2
  obtain ⟨i,rfl⟩ := all y hy ⟨ne,by linarith⟩
  have e := (abs_le.mp (err i).1).1
  have u : 3/4 ≤ ‖v i-x‖^2/ℓ^2 := by linarith
  nlinarith [(le_div_iff₀ (by positivity)).mp u,norm_nonneg (v i-x)]

lemma free_good (hx : r.admissible j p X) (sel : Selections r j p X b)
    (hk : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hc : b.fixed+b.free = X.card) (hη : 0 < r.a.η)
    (hb : b.placed p b.lift = X.image (fun x => (x.1,∅))) :
    Apart p r.a.η Finset.univ (b.pos b.lift) ∧
    (∀ i : Fin b.free, Good (r.spacing j) (r.a.tol j) (support p X) (p.wrap (b.lift i))) ∧
    ∀ i : b.Label, ∀ v, p.wrap (b.pos b.lift i)+p.shift v ∈ support p X := by
  have hsep := hx.2.2.2.2
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [hb,hc]
    exact Finset.card_image_of_injOn fun a ha c hc e =>
      fst_inj hη hsep ha hc (Prod.mk.inj e).1
  have hi := Record.injective_of_card ct
  have mem (i : b.Label) : ∃ x ∈ X, x.1 = p.wrap (b.pos b.lift i) := by
    have mi : b.particle p b.lift i ∈ b.placed p b.lift := by
      rw [Record.placed_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hb] at mi
    obtain ⟨x,h,e⟩ := Finset.mem_image.mp mi
    exact ⟨x,h,congrArg Prod.fst e⟩
  refine ⟨Record.apart_of_card ct ?_,?_,?_⟩
  · rw [hb]
    intro a ha c hc ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
    exact hsep x hx y hy (fun e => ne (by rw [e]))
  · intro i
    obtain ⟨x,h,e⟩ := mem (.inr i)
    change x.1 = p.wrap (b.lift i) at e
    rw [← e]
    by_contra bad
    have bad' := sel.1 x h bad x h (by
      rw [p.sep_self]; exact mul_nonneg (by positivity) (spacing_pos hx).le)
    rw [hk,e] at bad'
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp bad'
    exact Sum.inl_ne_inr (hi (a₁ := .inl k) (a₂ := .inr i) (Prod.ext he rfl))
  intro i v
  obtain ⟨x,h,e⟩ := mem i
  apply mem_iUnion₂.mpr
  exact ⟨_,⟨⟨x,h,e⟩,(p.wrap_spec _).1⟩,v,add_comm _ _⟩

theorem mean_geometry (hx : r.admissible j p X) (sel : Selections r j p X b)
    (hk : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hc : b.fixed+b.free = X.card) (hb : b.placed p b.lift = X.image (fun x => (x.1,∅)))
    (hη : 0 < r.a.η) (small : r.a.η < r.spacing j / 4)
    (he : r.a.ε ≤ 1/4) (ht : r.a.tol j ≤ 1/4)
    {y : b.Space} (h : b.rel p r.a.ε b.lift y) :
    separated p r.a.η (b.placed p y) ∧ (b.placed p y).card = X.card ∧
      Apart p r.a.η Finset.univ y := by
  obtain ⟨ha,hg,hm⟩ := free_good hx sel hk hc hη hb
  have hl := spacing_pos hx
  have free (i : Fin b.free) (k : b.Label) (ne : Sum.inr i ≠ k) :
      r.a.η < sepDist p (b.pos y (.inr i)) (b.pos y k) := by
    have a := ha _ (Finset.mem_univ _) _ (Finset.mem_univ _) ne
    rw [← p.sep_wrap,p.sep_symm] at a
    have t : r.spacing j / 2 ≤ sepDist p (b.pos b.lift (.inr i)) (b.pos b.lift k) := by
      rw [← p.sep_wrap,p.sep_symm]
      apply le_ciInf
      intro v
      have gt := (hη.trans a).trans_le (p.sep_le _ _ v)
      rw [show ∀ w z : Plane, w-z+p.shift v = w+p.shift v-z from fun _ _ => by abel] at gt ⊢
      exact good_gap hl ht (hg i) (hm k v) (sub_ne_zero.mp (norm_pos_iff.mp gt))
    refine lt_of_lt_of_le ?_ (Record.rel_lower h (by linarith) (.inr i) k)
    nlinarith
  have hy : Apart p r.a.η Finset.univ (b.pos y) := by
    rintro (i|i) _ k _ ne
    · cases k with
      | inl k => exact ha (.inl i) (Finset.mem_univ _) (.inl k) (Finset.mem_univ _) ne
      | inr k => rw [p.sep_symm]; exact free k _ ne.symm
    exact free i _ ne
  obtain ⟨s,c⟩ := Record.placed_of_apart hη hy
  exact ⟨s,c.trans hc,Record.apart_free hy⟩

end Orient.Rec
