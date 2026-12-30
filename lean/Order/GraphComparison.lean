import Order.MatchGraph

/-! All collar comparisons for an actual graph, including masses below
the inverse area of the comparison square. The scale threshold depends
only on the window and the constants in the box comparison depend on
the chosen deep-wall parameter. -/
noncomputable section
open LJ Real Finset Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

lemma margins (M j : ℕ) : Block.margin M j ≤ Block.margin M (j+1) := by
  unfold Block.margin
  exact Nat.sub_le_sub_left (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)) (by positivity)) _

def chartBudget (c e : ℝ) (F : ℝ → ℝ) (d : ℝ) :=
  max (F d) (max (max (traceFactor (c/2)) (traceFactor e))
    (max (34*262144) (max (49152/c) (49152/e))))

lemma chartBudget_spec {c e : ℝ} (hc : 0 < c) (he : 0 < e) (F : ℝ → ℝ) (d : ℝ) :
    let B := chartBudget c e F d
    F d ≤ B ∧ traceFactor (c/2) ≤ B ∧ traceFactor e ≤ B ∧
      34*262144 ≤ B ∧ 49152 ≤ B*c ∧ 49152 ≤ B*e := by
  intro B
  have q : chartBudget c e F d ≤ B := le_rfl
  simp only [chartBudget,max_le_iff,div_le_iff₀ hc,div_le_iff₀ he] at q
  exact ⟨q.1,q.2.1.1,q.2.1.2,q.2.2.1,q.2.2.2⟩

set_option maxHeartbeats 1800000 in
theorem graph_comparison (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ B : ℝ → ℝ, ∃ N : ℕ, 16 ≤ N ∧
      (∀ d, traceFactor (c/2) ≤ B d ∧ traceFactor e ≤ B d) ∧
      ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j, ∀ H, Regular a.η H (r.U j) →
      PlaneNorm a.η (r.U j) a.normBudget → 0 ≤ a.normBudget →
      r.spacing j ∈ interval a.w →
      ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y (r.spacing j) a.analytic} {k n : ℕ} {v : Copies b},
      G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
      ∀ path : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
        (testsAt r j p b y)), ∀ ht : 0 < t,
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun i => p.wrap (b.pin i)) →
      ∀ {M L : ℕ} {s : G.Sites} {C' : ℝ} (d : ℝ), 1 ≤ d → N ≤ M →
      (150+a.deepFactor)*M ≤ G.distance s → G.distance s ≤ d*M → G.openAt s M →
      ∀ ref : Mod.Valid a (r.U j) (r.spacing j) e C' L, M ≤ L → 8*2^(r.a.topBit j) ≤ L →
      R ≤ 2^n/(2*r.spacing j) → (M:ℝ) ≤ 2^n/(2*r.spacing j) → (M:ℝ) ≤ 2^n →
      ∃ (o : ℕ) (f : Lattice → Fin o) (E : Vec (o*2) →ₗᵢ[ℝ] InputVec b)
          (h : Fin o ↪ Vib.Sites L) (i : Vib.Sites L),
        G.Reads (Block.square (patchSize M)) s f E ∧
        Covers (Block.square (patchSize M)) f h i ∧
        CommonBox (path.chart ht E) (ref.chart (r.a.topBit j) k ht (Mod.embed h))
          (region (Block.square (patchSize M)) f) (B d) M (√(2*t)) := by
  obtain ⟨F,_,comparison⟩ := match_graph w hc he
  let B := chartBudget c e F
  have rad : 1 ≤ Mod.radius w := by
    have hx : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans hx)
    unfold Mod.radius
    linarith only [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  obtain ⟨N,cut⟩ := eventually_atTop.mp (select_cut rad)
  refine ⟨B,max 16 N,le_max_left ..,fun d => ?_,?_⟩
  · obtain ⟨_,a,b,_⟩ := chartBudget_spec hc he F d
    exact ⟨a,b⟩
  filter_upwards [comparison,trace_table w 0 0,analytic_range w,tight_range w,deep_range w]
    with a h par small tc ge
  intro r eq j H reg norm hn mem b p y C t R T G k n v bound hC path ht card pin fixed M L s
    C' d hd large deep upper openP ref le top big width span
  subst a
  have hl : 0 < r.spacing j := by linarith only [ref.margin.gap,ref.margin.eta]
  have base : 150*M ≤ G.distance s := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only [ge]) (Nat.cast_nonneg _)) deep
  obtain ⟨hm,num⟩ := max_le_iff.mp large
  obtain ⟨layers,many,len,zero,half,step⟩ := cut M num
  obtain ⟨price,_,_,floor,Hc,He⟩ := chartBudget_spec hc he F d
  refine graph_boxes bound hc hC path ht hm openP ref le (r.a.topBit j) k
    (by linarith only [floor] : 6 ≤ chartBudget c e F d) (by linarith only [Hc])
    (by linarith only [He]) many len zero half (fun i hi => (step i hi).1) ?_
  intro i hi o f E u baseSite read cov
  obtain ⟨_,x,px,fit,gap,ζ,unit,one,safe,lip⟩ := step i hi
  rw [← par.2.2.1] at fit gap safe
  have fit' : patchSize M+2*Block.margin M (i+1) ≤ M := by
    have := (scale_bounds hm).1
    have := half (i+1)
    omega
  let p₀ : Frame (collar M (i+1)) L := ⟨baseSite,enlarged_fits (fit'.trans le)⟩
  have hit : x ≤ M := by
    linarith only [fit,px,le_mul_of_one_le_left (zero_le_one.trans px) par.2.2.2]
  have all := depth_tests (r := r) (j := j) (G := G) hl pin (narrow_enlarged hm (half (i+1))) deep
    (by linarith only [ge]) hit (4*listRadius r.a*x)
  exact h d hd _ price floor Hc He _ H reg norm hn _ mem bound hC path ht card pin fixed
    (fun _ hi => G.wall_chart hl small.1 tc fixed pin ge hi) hm base upper openP ref le top
    big width span i _ _ (margins M i)
    (half (i+1)) p₀ read cov x px fit gap all ζ one unit safe lip

end Orient.Vib.Pinned.Net
