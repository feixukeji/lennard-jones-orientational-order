import Order.PhysicalModel

/-! Lemma A.1 on the graphs of the encoded fibres. The comparison with
the unextended energy is simultaneous for every sample in the fibre. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

set_option maxHeartbeats 1300000 in
theorem convex_extension (w : Window) :
    ∃ R T c C : ℝ, 1 ≤ R ∧ 1 ≤ T ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := D.run a U
      let B := D.book a U
      ∀ j, r.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q →
      let y := ∫ x, x ∂Q
      ∃ (G : Net b p y (r.spacing j) a.analytic) (n : ℕ) (v : Copies b),
        8*2^n ≤ p.L ∧ p.L ≤ 16*2^n ∧ Root.LiftChoice p b y v (2^n) ∧
        (∀ phys, G.bounds phys c C (G.smoothEnergy phys a (r.U j) R T v n)) ∧
        (∀ x ∈ B.piece r γ j p b,
          |r.smooth j p (b.placed p x) + G.smoothEnergy true a (r.U j) R T v n
            (√a.β • (x-y)) - (r.smooth j p (b.placed p y) + G.linear a (r.U j) v n (x-y))| ≤
            a.C/6*b.fixed) := by
  obtain ⟨r₀,T,c,C,rp,tp,hc,hC,forms⟩ := mean_graph w
  let R := max r₀ (4*T/baseLength w)
  have hr : 1 ≤ R := rp.trans (le_max_left ..)
  refine ⟨R,T,c,C,hr,tp,hc,hC,?_⟩
  filter_upwards [forms R (le_max_left ..),price_range w R,analytic_range w,tight_range w,
    half_margin w,FinVol.domains w,free_uniform w,lemma42 w,chart_range w,relative_range w,
    available w] with a h price lim tc half dom free code cover tol av
  intro num val cold U hu r B j inp γ lo hi p b Q piece onP y
  have s := (free num val cold U hu j inp).2
  have enc : Encoding r j B := code num val cold U hu j s
  have mem : r.spacing j ∈ spacings a := Set.mem_image_of_mem _ (s.1 j le_rfl).1
  have m := dom.margin _ (dom.extend mem)
  have pos : 0 < r.spacing j := by linarith only [m.gap,m.eta]
  obtain ⟨one,count,fixed,hp,sep,good,f,occ,_⟩ := mean_geometry enc lo hi piece onP pos lim.1 lim.2
  obtain ⟨upper,hL,_⟩ := period_size (r := r) num val s hp m
  have prep := prepare val cold m av inp s cover lim.2 tol enc lo hi piece onP occ
  obtain ⟨G,bound⟩ := h num val cold U hu j inp γ lo hi p b Q piece onP
  obtain ⟨n,hrn,width⟩ := Root.last_scale p hL
  let t := (2:ℝ)^n
  have pt : 0 < t := by unfold t; positivity
  obtain ⟨v,choice⟩ : ∃ v, Root.LiftChoice p b y v t := by
    obtain ⟨v,z,hv⟩ := Root.choose_periods p y (show 0 < 2*t by positivity)
    exact ⟨v,z,hv⟩
  have span : p.L = (a.M j:ℝ)*r.spacing j := hp
  have big : 2*R*r.spacing j ≤ t := by
    unfold t
    linarith only [width,span,mul_le_mul_of_nonneg_right (price.2.2.2.2 j).1 pos.le]
  have low : baseLength w ≤ r.spacing j := by
    have e := dom.extend mem
    rw [price.1] at e
    exact (base_le e).trans (half_le_self pos.le)
  have large : a.β*baseLength a.w ≤ p.L := by
    rw [price.1,span]
    exact mul_le_mul (price.2.2.2.2 j).2 low (base_pos _).le (Nat.cast_nonneg _)
  have small : T ≤ R*r.spacing j/4 := by
    have k := (div_le_iff₀ (base_pos w)).mp (show 4*T/baseLength w ≤ R from le_max_right ..)
    linarith only [k,mul_le_mul_of_nonneg_left low (zero_le_one.trans hr)]
  have pin : b.K.Nonempty := card_pos.mp (count ▸ one)
  have stop : 2*t ≤ T*2^(n+1) := by
    rw [pow_succ',← show t = (2:ℝ)^n from rfl]
    exact le_mul_of_one_le_left (by positivity) tp
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ lo hi p).2 X hX
  rw [e] at info
  obtain ⟨_,_,_,_,_,size,_,_,_,mean⟩ := info
  have card : (b.placed p y).card = b.fixed+b.free := (mean Q onP).2.1.trans size.symm
  have buf : Buffered a p b y (r.spacing j) := (mean Q onP).2.2.2.1
  obtain ⟨valid,eq⟩ := G.partition_pairs pos upper lim.1 tc hr price.2.1 buf card fixed pin
    choice hrn width big tp small stop
  refine ⟨G,n,v,hrn,width,choice,fun phys =>
    (bound T le_rfl (n+1) _ (fun k _ => valid k) phys _ (G.far_cut R t)).2 (n+1),?_⟩
  intro x hx
  have mx := mean (Measure.dirac x) (Root.on_dirac hx)
  simp only [integral_dirac] at mx
  have cost : tailPrice r.a.w r.a.η + 2*Root.rankAllowance r.a.η (listRadius r.a) ≤ r.a.C/6 := by
    change tailPrice a.w a.η + 2*Root.rankAllowance a.η (listRadius a) ≤ a.C/6
    rw [price.1]
    exact price.2.2.2.1
  exact agreement G val num inp s (half.2.2 _ (dom.extend mem)) upper lim.1 tc one count
    fixed card sep prep.deep cost large hrn width choice eq x hx (prep.relative x hx) mx.1
    (mx.2.1.trans size.symm)

end Orient.Vib.Pinned
