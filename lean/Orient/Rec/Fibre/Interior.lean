import Orient.Rec.Fibre.Slice

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def Interior (a : Params) :=
  100 < a.deepFactor ∧ a.ε ≤ 1/1000 ∧ a.τ ≤ 1/1000 ∧ a.c ≤ 1/100 ∧
  ∀ j (S : Config) x (s : ℕ), 1 ≤ s → ∀ ℓ l, Frozen ℓ l (a.tol j) a.τ →
    x ∈ S.val → (∀ y ∈ S.val, ‖y-x‖ ≤ 40*↑s*ℓ → Good ℓ (a.tol j) S.val y) →
      gateOn S.val l a.τ x s = 1

lemma interior (charts : Charts) (w : Window) : ∀ᶠ a in table w, Interior a := by
  obtain ⟨q₀,C,hq,hC,H⟩ := charts
  have constants : ∀ᶠ a in table w, 100 < a.deepFactor ∧ a.τ ≤ 1/1000 ∧ a.c ≤ 1/100 := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 6 < 26) 100,knobs_large (by decide : 7 < 26) 1000,
      knobs_large (by decide : 24 < 26) 100] with h hf ht hc
    exact .of_forall fun _ _ _ => ⟨hf,by rw [one_div]; exact inv_anti₀ (by norm_num) ht.le,
      by rw [one_div]; exact inv_anti₀ (by norm_num) hc.le⟩
  filter_upwards [constants,star_margin w,fine_enough w hq hC] with a m mar eps
  refine ⟨m.1,mar.1,m.2.1,m.2.2,?_⟩
  intro j S x s hs ℓ l d hx g
  have hl := d.pos
  let T := rescale S hl
  let f := fun y : Plane => ℓ⁻¹ • y
  let z := f x
  let u : ℝ := 10*s
  have hu : 10 ≤ u := by unfold u; exact_mod_cast (by omega : 10 ≤ 10*s)
  have eq (y) : dist (f y) z = ℓ⁻¹ * ‖y-x‖ := by
    unfold z f
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
  have good (y) (hy : y ∈ S.val) (e : dist (f y) z ≤ 4*u) : Good ℓ (a.tol j) S.val y := by
    rw [eq,inv_mul_le_iff₀ hl] at e
    exact g y hy (by unfold u at e; linarith)
  have ht : ∀ y ∈ T.val ∩ Metric.closedBall z (4*u), Good 1 (a.tol j) T.val y := by
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    exact rescale_good hl (good _ hy (Metric.mem_closedBall.mp h))
  let D := {y ∈ S.val | dist (f y) z ≤ u}
  have mem (y) (hy : y ∈ D) : f y ∈ T.val ∩ Metric.closedBall z u :=
    ⟨mem_image_of_mem _ hy.1,Metric.mem_closedBall.mpr hy.2⟩
  have mx : x ∈ D := ⟨hx,by change dist z z ≤ u; rw [dist_self]; linarith⟩
  obtain ⟨v,_,_,inj,_,_,edge,ori⟩ := H _ d.lo (eps.2.2.2 j).2.1 T z u hu ht ⟨_,mem _ mx⟩
  have slice : Slice S.val D ℓ (a.tol j) (v ∘ f) := by
    refine ⟨hl,(mar.2 j).2.1,fun y hy => good _ hy.1 (hy.2.trans (by linarith)),
      fun _ h _ k e => (smul_right_inj (inv_ne_zero hl.ne')).mp (inj (mem _ h) (mem _ k) e),
      fun _ h _ k => (rescale_near hl).symm.trans (edge _ (mem _ h) _ (mem _ k)),?_⟩
    intro y hy z hz w hw yz yw zw cr
    apply ori _ (mem _ hy) _ (mem _ hz) _ (mem _ hw) ((rescale_near hl).mpr yz)
      ((rescale_near hl).mpr yw) ((rescale_near hl).mpr zw)
    unfold f
    rw [← smul_sub,← smul_sub]
    exact rescale_cross hl cr
  apply (slice.gate (s := s) mx _ d).1
  intro y hy e
  refine ⟨hy,?_⟩
  rw [eq,inv_mul_le_iff₀ hl]
  have b : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold u
  linarith [mul_le_mul_of_nonneg_left b hl.le]

end Orient.Rec.Fibre
