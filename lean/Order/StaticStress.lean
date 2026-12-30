import Order.StaticRank
import Order.MeanGeometry
import Order.Coding

/-! Appendix C, the static part of the stress. This estimate also holds
with no free sites. It applies to every further conditioning in the same
record, without using entropy or the expected wall cost. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
namespace Orient.Vib
open Concrete

lemma analytic_range (w : Window) :
    ∀ᶠ a in table w, a.analytic ≤ 1/100 ∧ 2 ≤ a.buffer := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 2 < 26) 100,knobs_large (by decide : 1 < 26) 2]
    with h hq hb
  refine .of_forall fun _ _ _ => ?_
  change (h 2)⁻¹ ≤ 1/100 ∧ 2 ≤ ⌈h 1⌉₊
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le (by norm_num) hq.le,by exact_mod_cast hb.le.trans (Nat.le_ceil _)⟩

lemma site_blank (r : Run) (j : ℕ) :
    site r.a (r.zeroBit j) = site r.a (r.U j) := by
  funext l
  simp only [site,phi_blank]

def staticError (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  let l := r.spacing j
  let F := r.site (r.zeroBit j)
  let Y := b.placed p y
  let S := covered p l r.a.analytic Y b.K
  r.U j p Y - (b.free*F l + stress l S b.free F)

private lemma stress_table (w : Window) :
    ∀ᶠ a in table w, ∀ U j (p : Period) (b : Record) (y : b.Space) γ,
      let r := D.run a U
      let l := r.spacing j
      Numeric a → a.Valid → r.Input j → r.Spaced j → Margin a l → l ≤ 1 →
      8 ≤ p.L → a.η < p.L → 1 ≤ b.fixed → b.fixed = b.K.card →
      b.K = univ.image (fun i => p.wrap (b.pin i)) → separated p a.η (b.placed p y) →
      TightCoverage a.analytic → Root.DeepApproximation r (D.book a U) γ j p b y →
      (∀ i, Good l a.analytic (lifted b p y) (p.wrap (y i))) →
      ∀ f, Occupied b p y l a.analytic f → (∀ i, (f i).tolerance ≤ 1/100) →
      Fans.Labels (b := b) (p := p) (y := y) →
      |staticError r j p b y| ≤ a.C/3*(deviation p l a.analytic (b.placed p y)+b.fixed) := by
  have hb : 5 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  obtain ⟨A,hA,bound⟩ := static_rank (show 0 < η from he) hb
  intro _ _ _ _ _ _
  filter_upwards [knobs_large (by decide : 23 < 26) (3*A)] with g price
  refine .of_forall fun _ => ?_
  intro _ _ U j p b y γ r l num val inp sp mar hi hp span one count fixed sep tc deep good
    f occ small lab
  have e := bound (r := r) (j := j) (y := y) (p := p) (b := b) rfl rfl val num inp sp
    mar hi hp span one count fixed sep tc deep good f occ small lab
  have nn : 0 ≤ deviation p l r.a.analytic (b.placed p y) :=
    sum_nonneg fun _ _ => by split <;> positivity
  have pay : A ≤ r.a.C/3 := by change A ≤ g 23/3; linarith only [price]
  have eq : r.site (r.zeroBit j) = site r.a (r.U j) := site_blank r j
  unfold staticError
  rw [eq]
  exact e.trans (mul_le_mul_of_nonneg_right pay (add_nonneg nn (Nat.cast_nonneg _)))

theorem static_stress : Uniform D fun r B => ∀ j, r.Input j →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q →
      let y := ∫ x, x ∂Q
      |staticError r j p b y| ≤ r.a.C/3 *
        (deviation p (r.spacing j) r.a.analytic (b.placed p y)+b.fixed) := by
  intro w
  filter_upwards [stress_table w,analytic_range w,tight_range w,chart_range w,relative_range w,
    available w,FinVol.domains w,free_uniform w,lemma42 w]
    with a cost lim tc cover tol av dom free code
  intro num val cold U hu j inp γ lo hi p b Q piece onP y
  let r := D.run a U
  have s := (free num val cold U hu j inp).2
  have enc := code num val cold U hu j s
  have mem : r.spacing j ∈ spacings a := Set.mem_image_of_mem _ (s.1 j le_rfl).1
  have mar := dom.margin _ (dom.extend mem)
  have pos : 0 < r.spacing j := by linarith only [mar.eta,mar.gap]
  obtain ⟨one,count,fixed,hp,sep,good,f,occ,small⟩ :=
    mean_geometry enc lo hi piece onP pos lim.1 lim.2
  obtain ⟨upper,hL,span⟩ := period_size (r := r) num val s hp mar
  have prep := prepare val cold mar av inp s cover lim.2 tol enc lo hi piece onP occ
  exact cost U j p b y γ num val inp s mar upper hL span one count fixed sep tc prep.deep
    good f occ small prep.labels

end Orient.Vib
